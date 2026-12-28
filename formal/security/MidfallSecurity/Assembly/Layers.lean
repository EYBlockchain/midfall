import MidfallSecurity.Statements
import MidfallSecurity.Abstract.Refinement
import MidfallSecurity.Assembly.T5
import MidfallSecurity.Completeness.Stages
import Midfall.Proofs.ZeroSafe.Bridges
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# Layer F: `Layers.ofLayers`, the record of the layers' definitions

## What this file is
The assembly layer's first task (DELEGATION O3.1): the record `Layers` of `Statements.lean`,
filled with the compiled definitions of the layers wherever they exist, and the links between
the headlines that hold for every record. Chapter: `docs/security/F-assembly.md`.

## What it is for
Until the record is filled, the headlines T1 to T4 and T7 say nothing about the real
definitions (`Statements.lean`, "How the layers plug in"). `Layers.ofLayers` is the record they
are to be proved for.

## Where it sits
Imports `Statements`, the files whose definitions fill the record (layer A: `Abstract/Refinement`,
`Abstract/Chain`, `Abstract/Accepts`; the T2 agent: `Completeness/Defs`, `Completeness/Stages`),
T5 (`Assembly/T5`), and the zero-safe bridges and schedule facts of the main package.
`Assembly/Ivc.lean` is its companion for T6.

## The main declarations
* The four fields layer A defines: `isPoint`, `slotOf`, `scheduleOf`, `absAccepts`.
* The four fields of T2 are the T2 agent's `Completeness.Honest`, `honestMsgs`, `IdentitiesHold`,
  `NoFailurePoint` (in the form of proposal C16); `chainError` is layer G's collision term
  (`chainErrorOf`).
* `Pending`: the seven fields whose definition does not exist yet, each named after the
  definition that is to fill it (chapter F §2 gives the intended statement of each).
* `Layers.ofLayers`: the record.
* `verifierComplete_ofLayers`: T2 for the record, from the T2 agent's `verifierComplete'`.
* `refinement_ofLayers_iff`: T1 for `ofLayers`, unfolded to layer A's own definitions.
* Links that hold for every record (`Statements.lean`'s headlines among themselves):
  `soundCoreReference_of_soundCore`, `contractSoundCore_of_soundCore`,
  `knowledgeSoundPlain_of_knowledgeSound`, `verifierComplete_of_refinement`,
  `knownSecretForgery_of_challengeFree`.
* `all_of_parts`: `Statements.All` from the six headlines that are not corollaries;
  `all_ofLayers`: the same for the record, without `HonestAccepted`.
* Links for `ofLayers`: `refinement_mp_ofLayers` (T1, left to right, from layer A's
  `verify_refines_abs`), `refinement_ofLayers_of` (T1 from its two named missing halves).

## How to read it
Each missing link is a `def … : Prop` named after what it says (`WideInputsRejected`,
`AbsRefinesVerify`, `HonestAccepted`), so that its statement is compiled and a worker can prove
it; a headline is then proved from it. None of them is assumed anywhere: they are hypotheses of
the link lemmas only.

## What it does not do
Fill the seven fields of `Pending` (chapter F §2 says why each cannot be filled today); prove any
headline outright (T2 for the record rests on the open stages of `Completeness/Stages.lean`).
-/

set_option autoImplicit false

-- The whole file is noncomputable: the honest messages of the T2 agent commit polynomials.
noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## 1. The fields layer A defines -/

/-- A wire slot as `Layers.slot` and `Layers.schedule` read it: `true` for a point, `false` for a
    scalar (T11 reads `true` as 48 bytes). -/
def isPoint : WireSlot → Bool
  | .g1 => true
  | .fr => false

/-- `isPoint` loses nothing: there are two slots and it tells them apart. Used by
    `map_slotOf_eq_iff`. -/
theorem isPoint_injective : Function.Injective isPoint := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

/-- **The field `slot`** (layer A, SPEC §7.1): the slot of a message, `Msg.slot`, as a Boolean. -/
def slotOf (m : Msg (Fr p) G₁) : Bool := isPoint (Msg.slot m)

/-- **The field `schedule`** (layer A): the read schedule of the key, `Reference.schedule vk F`,
    as Booleans. It does not depend on the public inputs, which the field's type allows. -/
def scheduleOf (vk : VerifyingKey (Fr p) G₁) (F : Features) (_inst : Array (Fr p)) : List Bool :=
  (schedule vk F).map isPoint

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- **The slot condition of T1 is layer A's.** In words: a message list has the Boolean slots of
    `scheduleOf` exactly when it has the slots of `Reference.schedule`. Hypotheses: none. Proof:
    `isPoint` is injective, so is `List.map isPoint`. Used by every link about T1. -/
theorem map_slotOf_eq_iff (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) :
    ms.map slotOf = scheduleOf vk F inst ↔ ms.map Msg.slot = schedule vk F := by
  have h : ms.map slotOf = (ms.map Msg.slot).map isPoint := by
    rw [List.map_map]; rfl
  rw [h, scheduleOf]
  exact (List.map_injective_iff.2 isPoint_injective).eq_iff

/-- **The field `AbsAccepts`** (layer A, `Abstract/Accepts.lean`): the public inputs are fewer
    than `2^31` and some values `V` of the run make layer A's `Abs.Accepts` hold on the parsed
    proof.

    * Why the size conjunct: the verifier's window of public inputs is computed in `i32`
      (`plonk/verifier.rs:370`, D9); layer A's `verify_refines_abs` assumes the bound, and T1 has no
      such hypothesis, so the abstract verifier carries it as one of the verifier's own failure
      points on its input (SPEC §7.1: "the verifier's own conditions … are conjuncts").
    * Rule V4 is **not** met by this field today: two fields of `Abs.Accepts` (`lagrange`,
      `identities`) call the Reference's `lagrangeTriple` and `partiallyEvaluateIdentities`
      (marked [stand-in] by layer A at 51397ee1). Layer A's wave-2 patch replaces both by its own
      formulas (decision S18(b)); this field follows layer A's definition, so it meets V4 once
      that patch is merged, with no change here.
    * T1's right-to-left direction is false with it: chapter F §3.1 (the fields `queries`,
      `grouped`, `fEval`, `finalCom` do not tie the run's claims to the parsed proof). -/
def absAccepts (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : Prop :=
  inst.size < 2 ^ 31 ∧
    ∃ V : Abstract.Abs.Values (Fr p) G₁,
      Abstract.Abs.Accepts E F vk τ ch inst (Abstract.Abs.parse vk F ms) V

/-! ## 2. The fields with no definition yet

Seven fields of `Layers` have no compiled definition of the right shape on 2026-12-27 (wave 2b).
They are collected here, with the types `Layers` gives them, so that `Layers.ofLayers` is a
family indexed by them rather than a record with invented values: any value chosen for one of
them could make a headline vacuous (an empty `Prover`, `ksExperiment := 0`, `BadChallenge :=
True`) or say nothing about the verifier. Each docstring names what is to fill the field; chapter
F §2 gives the intended statement. -/

/-- **The fields of `Layers` that wait for a definition** (2026-12-27, wave 2b). Not a
    placeholder: a parameter of `Layers.ofLayers`. T1 and T2 read none of these fields, so they
    say the same thing for every value (`refinement_ofLayers_iff`, `verifierComplete_ofLayers`). -/
structure Pending (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] where
  /-- To be the inductive `Assembly.BadChallenge` of chapter F §2.2, one constructor per row of
      SPEC §6.3, over the polynomials of `ρ` (B's `extractEnv`, merged) and the cut
      `E.field.numBits` (C14, applied). Missing: the Core → C adapter (F), D's row reading of
      `lookupPolys`, and E's `Grouped.ofRun`. -/
  BadChallenge : VerifierEnv p G₁ G₂ Gₜ → Circuit (Fr p) → Features → (τ : Fr p) → (N : ℕ) →
    Array (Fr p) → (ms : List (Msg (Fr p) G₁)) → Reps (P := P) τ N ms → Challenges (Fr p) → Prop
  /-- To be the run's residual of layer E, `Γ.residual …` with `Γ = Grouped.ofRun …` (chapter F
      §2.3). Missing: `Grouped.ofRun` (E, with C10). -/
  errPoly : VerifierEnv p G₁ G₂ Gₜ → Circuit (Fr p) → Features → VerifyingKey (Fr p) G₁ →
    Array (Fr p) → (N : ℕ) → (ms : List (Msg (Fr p) G₁)) → (ℕ → Polynomial (Fr p)) →
    Challenges (Fr p) → Polynomial (Fr p)
  /-- To be the algebraic strategies of layer G against the Reference instance of
      `Game.ChainProtocol` (chapter F §2.5; the instance is being written). -/
  Prover : Circuit (Fr p) → ℕ → ℕ → Type
  /-- To be layer G's win count divided by `|F|·2^(256 T)` (chapter F §2.5). -/
  ksExperiment : {C : Circuit (Fr p)} → {N Q : ℕ} → (Fr p → VerifyingKey (Fr p) G₁) →
    VerifierEnv p G₁ G₂ Gₜ → Features → Prover C N Q → ENNReal
  /-- To be the root-game count of layer G's `reduce` against the Reference instance for
      `vkOf E F` (C13, applied), divided likewise. -/
  rootAdvantage : {C : Circuit (Fr p)} → {N Q : ℕ} → (Fr p → VerifyingKey (Fr p) G₁) →
    VerifierEnv p G₁ G₂ Gₜ → Features → Prover C N Q → ENNReal
  /-- To be the number of squeezes of the Reference instance (`ChainProtocol.k`). -/
  rounds : Circuit (Fr p) → ℕ
  /-- To be `digestMult p · dmax / 2^256`, `dmax` the largest count of SPEC §6.3 (it waits for
      `BadChallenge`). -/
  roundError : Circuit (Fr p) → Features → ℕ → ENNReal

/-- **The field `chainError`** (layer G): `(Q + k)² / 2^256`, the collision term of
    `Game.ks_bound` (`card_coll_le`: `|F|·(Q + k)·(Q + k)·2^(256(T−1))` sequences out of
    `|F|·2^(256 T)`, with `T = Q + k ≥ 1`). -/
noncomputable def chainErrorOf (Q k : ℕ) : ENNReal :=
  ((Q + k : ℕ) : ENNReal) ^ 2 / 2 ^ 256

/-! ## 3. The record -/

/-- **`Layers.ofLayers`, the record of the layers' definitions** (DELEGATION O3.1).
    * The four fields of layer A are its compiled definitions: `challenges` is
      `Abs.challenges` (`Abstract/Chain.lean`, the closed form of the hash chain), `slot` and
      `schedule` are `Msg.slot` and `Reference.schedule` read as Booleans, `AbsAccepts` is
      `absAccepts` (layer A's `Abs.Accepts` with the `i32` bound).
    * The four fields of T2 are the T2 agent's (`Completeness/Defs.lean`), in the form of proposal
      C16: `IdentitiesHold` and `NoFailurePoint` read `E`, `F`, `vk` (and the inputs).
    * `chainError` is layer G's collision term `chainErrorOf`.
    * The seven others come from `pend`: chapter F §2 says what fills each, and why it cannot be
      filled today.
    * Checks of SPEC §8 on the filled fields (chapter F §1): `challenges`, `slot`, `schedule` meet
      V4 (no Reference call on proof data: the chain uses only the encoders and the hash);
      `AbsAccepts` does not meet V4 yet (two stand-in fields of layer A). V13 and V14 concern
      `errPoly` and the adversary-shaped data; both wait in `pend`. -/
def _root_.Midfall.Security.Layers.ofLayers (pend : Pending p G₁ G₂ Gₜ) : Layers p G₁ G₂ Gₜ where
  challenges := Abstract.Abs.challenges
  slot := slotOf
  schedule := scheduleOf
  AbsAccepts := absAccepts
  BadChallenge := pend.BadChallenge
  errPoly := pend.errPoly
  Honest := Completeness.Honest
  honestMsgs := fun h τ => Completeness.honestMsgs (P := P) h τ
  IdentitiesHold := fun E F vk h ch inst => Completeness.IdentitiesHold E F vk h ch inst
  NoFailurePoint := fun E F vk h ch inst => Completeness.NoFailurePoint E F vk h ch inst
  Prover := pend.Prover
  ksExperiment := pend.ksExperiment
  rootAdvantage := pend.rootAdvantage
  rounds := pend.rounds
  roundError := pend.roundError
  chainError := chainErrorOf

/-- **T1 for `ofLayers`, on layer A's own definitions.**
    * In words: T1 instantiated with the record says: under the hypotheses of T1, the Reference
      verifier accepts `π` exactly when `π` is the wire form of messages of the scheduled slots,
      the public inputs are fewer than `2^31`, and layer A's `Abs.Accepts` holds for some values of
      the run under the challenges `Abs.challenges`. No field of `pend` occurs.
    * Hypotheses: none.
    * Does not say: that this holds (chapter F §3.1: its right-to-left half is false today).
    * Proof: unfold; the slot conditions agree by `map_slotOf_eq_iff`. -/
theorem refinement_ofLayers_iff (pend : Pending p G₁ G₂ Gₜ) :
    Statements.Refinement (Layers.ofLayers pend) ↔
      ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
        (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
        (C : Circuit (Fr p)) (N : ℕ),
        EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
        ∀ (inst : Array (Fr p)) (π : Bytes),
          (verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
            ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
              absAccepts E F vk τ (Abstract.Abs.challenges H E F vk inst ms) inst ms) := by
  -- Strategy: both sides are the same statement once the slot condition is rewritten.
  simp only [Statements.Refinement, Layers.ofLayers, map_slotOf_eq_iff]

/-! ## 4. Links between the headlines, for every record

These hold for any `L : Layers`: they only move between the Reference verifier, the zero-safe
verifier, the contract verdict and the message lists. Each is one edge of the plan of chapter F
§3. -/

section Links

variable (L : Layers p G₁ G₂ Gₜ)

/-- **What the Reference verifier accepts on bytes, the zero-safe verifier accepts.**
    * In words: `verify … π = ok` implies `verifyVia zeroSafePartials … π = ok`.
    * Hypotheses: none (an accepted run did not panic, and then the two runs are one).
    * Does not say: the converse (false: the zero-safe verifier accepts where Rust panics, A1).
    * Proof: as `zeroSafe_accepts_of_accepts` (`Proofs/ZeroSafe/Bridges.lean`), one level down:
      `verifyVia_rust`, then `prepareVia_run_cases`; in the panic case the Rust run is not `ok`
      (`not_ok_of_rustPanics`). -/
theorem verifyVia_zeroSafe_of_verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (π : Bytes) (h : verify (Gₜ := Gₜ) E H F params vk inst π = .ok ()) :
    verifyVia (Gₜ := Gₜ) zeroSafePartials E H F params vk inst π = .ok () := by
  -- Strategy: as in the docstring.
  rw [← Midfall.Proofs.ZeroSafe.verifyVia_rust] at h
  rcases Midfall.Proofs.ZeroSafe.prepareVia_run_cases (Gₜ := Gₜ) E H F vk inst π with he | hp
  · unfold verifyVia at h ⊢
    rwa [← he]
  · unfold verifyVia at h
    obtain ⟨r, h1, -⟩ := Midfall.Proofs.bind_ok h
    exact absurd h1 (Midfall.Proofs.ZeroSafe.not_ok_of_rustPanics hp r)

/-- **T3 for `Reference.verify` follows from T3 for the zero-safe verifier**, for every record.
    * In words: `SoundCoreReference L` is `SoundCore L` read through
      `verifyVia_zeroSafe_of_verify`.
    * Hypotheses: `h3`, T3 for `L`.
    * Does not say: T3 itself.
    * Proof: one application of each. -/
theorem soundCoreReference_of_soundCore (h3 : Statements.SoundCore L) :
    Statements.SoundCoreReference L :=
  fun E H F params vk τ N C hE hD hS hK inst ms ρ hn hv =>
    h3 E H F params vk τ N C hE hD hS hK inst ms ρ hn
      (verifyVia_zeroSafe_of_verify E H F params vk inst (msgsWire E ms) hv)

/-- **T7 follows from T3**, for every record.
    * In words: if the contract's zero-safe verdict accepts a calldata, it carries public inputs
      and messages that the zero-safe verifier accepts, and then T3 applies to every choice of
      coefficients.
    * Hypotheses: `h3`, T3 for `L`.
    * Does not say: anything about the accumulator conjunct of the verdict, which T7 drops.
    * Proof: unpack `ZeroSafe.Accepts` (`AcceptsVia`): a proof `π` and inputs `inst` of size `ni`
      accepted by `verifyVia`, whose `repackVia` is the calldata; `repackVia = some _` gives the
      messages `ms` read from `π` (`readMsgsVia`), and `readMsgsVia_scheduled` (codec round trip,
      `EnvOk.dummy`, `KeyShape.pointSets`) gives `π = msgsWire E ms`; then `h3` with
      `inst.size = ni ≤ C.n`. -/
theorem contractSoundCore_of_soundCore (h3 : Statements.SoundCore L) :
    Statements.ContractSoundCore L := by
  -- Strategy: as in the docstring.
  intro E H F params vk ni acc cd τ N C hE hD hS hK hni hacc
  obtain ⟨π, inst, hn, hv, hr, -⟩ := hacc
  unfold repackVia at hr
  obtain ⟨ms, hread, -⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨-, hw⟩ := Midfall.Reference.Schedule.readMsgsVia_scheduled (Gₜ := Gₜ) hE.dummy
    hK.shape.pointSets hE.codec.compressedRoundtrip hread
  subst hw
  exact ⟨inst, ms, hn, hv, fun ρ =>
    h3 E H F params vk τ N C hE hD hS hK inst ms ρ (hn ▸ hni) hv⟩

/-- **T4′ follows from T4**, for every record.
    * In words: the plain NP form is T4 restricted to challenge-free circuits.
    * Hypotheses: `h4`, T4 for `L`.
    * Does not say: that the relation of a challenge-free circuit ignores the challenges (that is
      `Circuit.satisfied_iff_of_challengeFree`, Core): T4′ is meaningful through it, not through
      this lemma.
    * Proof: drop the hypothesis `C.ChallengeFree`. -/
theorem knowledgeSoundPlain_of_knowledgeSound (h4 : Statements.KnowledgeSound L) :
    Statements.KnowledgeSoundPlain L :=
  fun C _ N Q vkOf E F hE hD hK A => h4 C N Q vkOf E F hE hD hK A

/-- **The missing link of T2** (chapter F §3.2): honest messages have the scheduled slots and the
    abstract verifier accepts them under the challenges they derive, when the identities hold and
    no failure point is hit (hypotheses in the form of proposal C16). For `ofLayers` T2 no longer
    needs it: `verifierComplete_ofLayers` goes through the Reference run directly. -/
def HonestAccepted : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (C : Circuit (Fr p)) (inst : Array (Fr p))
    (h : L.Honest C N),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    inst.size < 2 ^ 31 →
    L.IdentitiesHold E F vk h (L.challenges H E F vk inst (L.honestMsgs h τ)) inst →
    L.NoFailurePoint E F vk h (L.challenges H E F vk inst (L.honestMsgs h τ)) inst →
      (L.honestMsgs h τ).map L.slot = L.schedule vk F inst ∧
        L.AbsAccepts E F vk τ (L.challenges H E F vk inst (L.honestMsgs h τ)) inst
          (L.honestMsgs h τ)

/-- **T2 follows from T1 and `HonestAccepted`**, for every record.
    * In words: T1's right-to-left half, applied to the honest messages, is T2.
    * Hypotheses: `h1`, T1 for `L`; `hh`, honest messages are accepted abstractly.
    * Does not say: either hypothesis.
    * Proof: `hh` gives the slots and `AbsAccepts`; T1 turns them into `verify … = ok` for the
      wire form `msgsWire E (honestMsgs h τ)`. -/
theorem verifierComplete_of_refinement (h1 : Statements.Refinement L) (hh : HonestAccepted L) :
    Statements.VerifierComplete L := by
  -- Strategy: as in the docstring.
  intro E H F params vk τ N C inst h hE hD hS hK hni hI hNF
  obtain ⟨hsl, hacc⟩ := hh E H F params vk τ N C inst h hE hD hS hK hni hI hNF
  exact (h1 E H F params vk τ C N hE hD hS hK inst _).2 ⟨_, rfl, hsl, hacc⟩

/-- **The forgery of T8 for every record, from one forged instance of a challenge-free circuit.**
    * In words: if some instance meets T3's hypotheses, its proof is accepted, and no assignment
      satisfies a challenge-free circuit at the empty challenge vector, then T8's forgery
      statement holds for every record: the challenges the record derives do not matter.
    * Hypotheses: `h`, the forged instance (layer I's `forgedLit`, once `KeyOf` is proved for its
      circuit and `instFalse` is shown unsatisfiable).
    * Does not say: that such an instance exists (layer I).
    * Proof: `Circuit.satisfied_iff_of_challengeFree` moves `Satisfied` from the derived
      challenges to `#[]`. -/
theorem knownSecretForgery_of_challengeFree
    (h : ∃ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
        (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
        (C : Circuit (Fr p)) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
        C.ChallengeFree ∧ EnvOk E F ∧ DeltaOf E C ∧ SrsOf (P := P) τ params ∧
        KeyOf (P := P) C F τ N vk ∧ verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok () ∧
        ∀ w : Assignment (Fr p), ¬ C.Satisfied #[] inst w) :
    Statements.KnownSecretForgery L := by
  -- Strategy: as in the docstring.
  obtain ⟨E, H, F, params, vk, τ, N, C, inst, ms, hcf, hE, hD, hS, hK, hv, hns⟩ := h
  exact ⟨E, H, F, params, vk, τ, N, C, inst, ms, hE, hD, hS, hK, hv, fun w hw =>
    hns w ((Circuit.satisfied_iff_of_challengeFree C hcf _ _ inst w).1 hw)⟩

/-- **All headlines from the six that are not corollaries**, for every record.
    * In words: T1, `HonestAccepted`, T3, T4 and the two parts of T8 give `Statements.All`: T2
      from T1 (`verifierComplete_of_refinement`), T3 for the Reference and T7 from T3, T4′ from
      T4, and T5 is proved (`Assembly.t5`).
    * Hypotheses: the six named.
    * Does not say: any of them.
    * Proof: one conjunct per lemma of this section. -/
theorem all_of_parts (h1 : Statements.Refinement L) (hh : HonestAccepted L)
    (h3 : Statements.SoundCore L) (h4 : Statements.KnowledgeSound L)
    (h8 : Statements.JointWitness (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ))
    (h8' : Statements.KnownSecretForgery L) : Statements.All L :=
  ⟨h1, verifierComplete_of_refinement L h1 hh, h3, soundCoreReference_of_soundCore L h3, h4,
    knowledgeSoundPlain_of_knowledgeSound L h4, t5, contractSoundCore_of_soundCore L h3, h8, h8'⟩

end Links

/-! ## 5. T2 and `All` for `ofLayers` -/

/-- **T2 for the record.**
    * In words: T2 instantiated with `ofLayers` is the T2 agent's `verifierComplete'`: honest
      polynomials whose identities hold at the derived challenges, off the failure points, give
      messages that `Reference.verify` accepts. No field of `pend` occurs.
    * Hypotheses: none; the proof rests on the stages of `Completeness/Stages.lean`, four of
      which are open there (`honestMsgs_schedule`, `firstHalf_ok`, `linearize_ok`, `opening_run`;
      the T2 agent).
    * Does not say: that honest data exist for a satisfied circuit (the prover, chapter
      T2-completeness §5).
    * Proof: the fields are the T2 agent's definitions, so T2 for the record is
      `verifierComplete'` with its arguments in T2's order. -/
theorem verifierComplete_ofLayers (pend : Pending p G₁ G₂ Gₜ) :
    Statements.VerifierComplete (Layers.ofLayers pend) :=
  fun E H F params vk τ N C inst h hE hD hS hK hni hI hNF =>
    Completeness.verifierComplete' E H F params vk τ N C inst h hE hD hS hK hni hI hNF

/-- **All headlines for the record, from the four that are neither corollaries nor proved.**
    * In words: for `ofLayers`, T1, T3, T4 and the two parts of T8 give `Statements.All`; T2 is
      `verifierComplete_ofLayers`.
    * Hypotheses: the five named.
    * Does not say: any of them. T1 is false for the record today (chapter F §4.1).
    * Proof: `all_of_parts` with `HonestAccepted` replaced by T2 itself. -/
theorem all_ofLayers (pend : Pending p G₁ G₂ Gₜ) (h1 : Statements.Refinement (Layers.ofLayers pend))
    (h3 : Statements.SoundCore (Layers.ofLayers pend))
    (h4 : Statements.KnowledgeSound (Layers.ofLayers pend))
    (h8 : Statements.JointWitness (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ))
    (h8' : Statements.KnownSecretForgery (Layers.ofLayers pend)) :
    Statements.All (Layers.ofLayers pend) :=
  ⟨h1, verifierComplete_ofLayers pend, h3, soundCoreReference_of_soundCore _ h3, h4,
    knowledgeSoundPlain_of_knowledgeSound _ h4, t5, contractSoundCore_of_soundCore _ h3, h8, h8'⟩

/-! ## 6. T1 for `ofLayers`, from its two halves -/

/-- **Missing link of T1 (D9): the verifier rejects `2^31` public inputs or more.** In words:
    with at least `2^31` public inputs the Reference verifier never accepts (the `i32` window of
    `plonk/verifier.rs:370` is shorter than the inputs, and the slice of `:947` panics). Not
    proved anywhere yet; chapter F §3.1 link A0. -/
def WideInputsRejected : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes),
    EnvOk E F → KeyShape vk F → 2 ^ 31 ≤ inst.size →
      verify (Gₜ := Gₜ) E H F params vk inst π ≠ .ok ()

/-- **Missing link of T1: the abstract verifier is complete for the Reference** (T1 right to
    left). In words: messages of the scheduled slots that `absAccepts` accepts under the derived
    challenges are accepted by the Reference verifier as bytes. **False today** with layer A's
    `Abs.Accepts` (chapter F §3.1); true once O3.2 ties the run's claims to the parsed proof. -/
def AbsRefinesVerify : Prop :=
  ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (C : Circuit (Fr p)) (N : ℕ),
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)), ms.map Msg.slot = schedule vk F →
      absAccepts E F vk τ (Abstract.Abs.challenges H E F vk inst ms) inst ms →
        verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok ()

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
/-- **T1 for `ofLayers`, left to right.**
    * In words: under T1's hypotheses, an accepted `π` is the wire form of scheduled messages that
      `absAccepts` accepts under the chain's challenges.
    * Hypotheses: `hw`, the verifier rejects `2^31` inputs or more (missing link A0); the rest is
      layer A's `verify_refines_abs` (open there, `sorry`).
    * Does not say: the converse.
    * Proof: below `2^31` inputs, `verify_refines_abs` with Core's key shape turned into layer A's
      (`KeyShape.ofCore`); above, `hw` contradicts acceptance. -/
theorem refinement_mp_ofLayers (hw : WideInputsRejected (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ))
    (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (C : Circuit (Fr p)) (N : ℕ)
    (hE : EnvOk E F) (hS : SrsOf (P := P) τ params) (hK : KeyOf (P := P) C F τ N vk)
    (inst : Array (Fr p)) (π : Bytes) (hv : verify (Gₜ := Gₜ) E H F params vk inst π = .ok ()) :
    ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
      absAccepts E F vk τ (Abstract.Abs.challenges H E F vk inst ms) inst ms := by
  -- Strategy: as in the docstring.
  by_cases hni : inst.size < 2 ^ 31
  · -- Layer A's key hypothesis: at 51397ee1 it is A's local `KeyShape`, reached from Core's by
    -- `KeyShape.ofCore`; A's wave-2 patch (decision S18(a)) makes it Core's own and removes
    -- `ofCore`. The `first` accepts both, so this file builds before and after that merge.
    obtain ⟨ms, hπ, hsl, V, hV⟩ := Abstract.verify_refines_abs E H F params vk τ hE
      (by first
        | exact Abstract.KeyShape.ofCore hK.shape
        | exact hK.shape) hS inst π hni hv
    exact ⟨ms, hπ, hsl, hni, V, hV⟩
  · exact absurd hv (hw E H F params vk inst π hE hK.shape (by omega))

/-- **T1 for `ofLayers`, from its two halves.**
    * In words: with the two missing links, T1 holds for the record, whatever the pending fields.
    * Hypotheses: `hw` (link A0), `hc` (`AbsRefinesVerify`, false today with layer A's
      definition).
    * Does not say: either hypothesis.
    * Proof: `refinement_ofLayers_iff`; left to right `refinement_mp_ofLayers`; right to left `hc`
      on `π = msgsWire E ms`. -/
theorem refinement_ofLayers_of (hw : WideInputsRejected (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ))
    (hc : AbsRefinesVerify (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))
    (pend : Pending p G₁ G₂ Gₜ) : Statements.Refinement (Layers.ofLayers pend) := by
  -- Strategy: as in the docstring.
  rw [refinement_ofLayers_iff]
  intro E H F params vk τ C N hE hD hS hK inst π
  refine ⟨refinement_mp_ofLayers hw E H F params vk τ C N hE hS hK inst π, ?_⟩
  rintro ⟨ms, rfl, hsl, hacc⟩
  exact hc E H F params vk τ C N hE hD hS hK inst ms hsl hacc

end Midfall.Security.Assembly

end
