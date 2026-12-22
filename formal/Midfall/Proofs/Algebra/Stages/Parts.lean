import Midfall.Statements
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# Midfall.Proofs.Algebra.Stages.Parts: from six parts to `Statements.Algebra`

## Purpose
The top of the algebra proof (docs/SKELETON.md §3, docs/STAGES.md §1). `Statements.Algebra` follows
from three facts about the read schedule of the Reference (`SchedRead`, `SchedWire`,
`SchedPrefix`, proved in `Schedule/Facts.lean`) and three facts about a typed verdict `Tacc`:
part 1 (the words compute it) and part 2 in two directions (it is the Reference's verdict outside
the three excluded events). Layer: algebra (SPEC §10).

## Main definitions
* `AcceptsMsgs`: the Reference's verdict on messages of the scheduled kinds.
* `A1Msgs`, `A2Msgs`: the events A1 and A2 on messages (A3 is `PairingCancelsOn`).
* `Part1`, `Part2Sound`, `Part2Complete`: the three facts about `Tacc`.
* `GoodPath`, `Garbage`: part 1 in two halves.
* `AlgebraParts gen`: the six parts, for a generator.

## Main statements
* `algebra_call`: the equivalence for one call, from the six parts.
* `algebra_of_parts`: `AlgebraParts gen → Statements.Algebra gen`.
* `part1_of_halves`: `GoodPath` and `Garbage` give `Part1` at every calldata.

## Proof strategy
Every proof is a short derivation: an accepted calldata is unpacked into messages (part 1), the
typed verdict is compared with the Reference (part 2), and each excluded event on messages is
lifted to the event on the calldata by the schedule facts.

## Assumptions
None of its own; `algebra_of_parts` passes on the hypotheses of `Statements.Algebra`.

## Not covered
The parts themselves: `Stages/Chain.lean` (part 1 from the stages), `Stages/Compare.lean`
(part 2 from the comparison with the Reference), and `gen_algebraParts`
(`Midfall/Proofs/Algebra/Main.lean`), which has all six for `Midfall.gen`.

## References
docs/STAGES.md §1; docs/SKELETON.md §3; `Midfall/Statements.lean` (`Algebra`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Generator Midfall.Reference.Schedule
open YulSemantics YulSemantics.EVM
open Midfall.Ir (Precompiles)


section Ref

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Sch1 gives the first schedule hypothesis of `Spec/Exclusions.lean`. -/
theorem readKindsDetermined_of (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (K : List WireSlot) (h : SchedRead E H F vk K) :
    ReadKindsDetermined E H F vk :=
  fun inst π π' ms ms' h1 h2 => (h inst π ms h1).trans (h inst π' ms' h2).symm

/-! ### The Reference verdict on messages of the scheduled kinds -/

/-- The Reference accepts some message list of kinds `K` and `ni` public inputs whose contract
    encoding is `cd`. No native proof bytes. -/
def AcceptsMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (cd : Bytes) : Prop :=
  ∃ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    inst.size = ni ∧ ms.map Msg.slot = K ∧
    cd = calldataOf E.g1 ms (inst.toList.map frWord) ∧
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () ∧
    accumulatorOk E params vk acc inst

/-- **`Reference.Accepts` in scheduled message form.** -/
theorem accepts_iff_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (cd : Bytes)
    (hc : E.g1.compressedRoundtrip) (h1 : SchedRead E H F vk K) (h2 : SchedWire E H F vk K) :
    Reference.Accepts E H F params vk ni acc cd ↔ AcceptsMsgs E H F params vk ni acc K cd := by
  rw [accepts_iff E H F params vk ni acc cd hc]
  constructor
  · rintro ⟨π, inst, ms, hn, hread, hok, hcd, ha⟩
    exact ⟨inst, ms, hn, h1 inst π ms hread, hcd, hok, ha⟩
  · rintro ⟨inst, ms, hn, hk, hcd, hok, ha⟩
    obtain ⟨g, hg, -⟩ := prepareMsgs_of_verifyMsgs_ok E H F params vk inst ms hok
    exact ⟨msgsWire E ms, inst, ms, hn, h2 inst ms g hk hg, hok, hcd, ha⟩

/-! ### The three events on messages, and their lift to the calldata events -/

/-- A1 on messages: the first half of the run on the wire bytes succeeds and `linearize` panics.
    For a generated contract that is a zero denominator of a lookup (`linearize_panics_iff_gen`). -/
def A1Msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : Prop :=
  ∃ (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript),
    runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) ∧
    ∃ site, linearizeAt E F vk inst tr alg = .error (Fault.panic site)

/-- A2 on messages: the evaluation challenge of the run on the wire bytes is in the domain. -/
def A2Msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : Prop :=
  ∃ x, evalChallenge E H F vk inst (msgsWire E ms) = some x ∧ x ^ vk.n = 1

/-- A1 on messages is A1 on their calldata. -/
theorem a1_of_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ni : Nat) (K : List WireSlot) (k₁ : Nat)
    (h3 : SchedPrefix E H F vk K k₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hn : inst.size = ni) (hk : ms.map Msg.slot = K) (h : A1Msgs E H F vk inst ms) :
    LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni
      (calldataOf E.g1 ms (inst.toList.map frWord)) := by
  obtain ⟨tr, alg, t₁, hrun, hlin⟩ := h
  exact ⟨msgsWire E ms, inst, ms.take k₁, ms.drop k₁, tr, alg, t₁, hn, hrun,
    h3 inst ms tr alg t₁ hk hrun, hlin, by rw [List.take_append_drop]⟩

/-- A2 on accepted messages is A2 on their calldata. -/
theorem a2_of_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot)
    (hc : E.g1.compressedRoundtrip) (h2 : SchedWire E H F vk K)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hn : inst.size = ni) (hk : ms.map Msg.slot = K)
    (hok : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ())
    (ha : accumulatorOk E params vk acc inst) (h : A2Msgs E H F vk inst ms) :
    EvalChallengeInDomain E H F params vk ni acc
      (calldataOf E.g1 ms (inst.toList.map frWord)) := by
  obtain ⟨g, hg, -⟩ := prepareMsgs_of_verifyMsgs_ok E H F params vk inst ms hok
  have hread := h2 inst ms g hk hg
  exact ⟨msgsWire E ms, inst, ms, ⟨hn, hread, rfl⟩,
    (verify_iff_msgs (Gₜ := Gₜ) E H F params vk inst _ hc).mpr ⟨ms, hread, hok⟩, ha, h⟩

/-- A3 on messages is A3 on their calldata. -/
theorem a3_of_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (h2 : SchedWire E H F vk K)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hn : inst.size = ni) (hk : ms.map Msg.slot = K)
    (h : PairingCancelsOn E H F params vk acc inst ms) :
    AccPairingCancels E H F params vk ni acc
      (calldataOf E.g1 ms (inst.toList.map frWord)) := by
  have hg : ∃ g, prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g := by
    cases acc with
    | none => exact absurd h (by simp [PairingCancelsOn])
    | some enc =>
        cases hp : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms with
        | ok g => exact ⟨g, rfl⟩
        | error e => simp [PairingCancelsOn, hp] at h
  obtain ⟨g, hg⟩ := hg
  exact ⟨msgsWire E ms, inst, ms, ⟨hn, h2 inst ms g hk hg, rfl⟩, h⟩

/-! ### Part 2, as two statements about a typed verdict `Tacc` -/

/-- **Part 2, soundness.** If the typed program accepts, the Reference accepts, or the lookup
    inversion panics (A1), or the batched pairing cancels (A3). -/
def Part2Sound (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) : Prop :=
  ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    inst.size = ni → ms.map Msg.slot = K → Tacc inst ms →
    (verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () ∧ accumulatorOk E params vk acc inst)
      ∨ A1Msgs E H F vk inst ms ∨ PairingCancelsOn E H F params vk acc inst ms

/-- **Part 2, completeness.** If the Reference accepts, the typed program accepts, or the
    evaluation challenge is in the domain (A2). -/
def Part2Complete (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) : Prop :=
  ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    inst.size = ni → ms.map Msg.slot = K →
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () → accumulatorOk E params vk acc inst →
    Tacc inst ms ∨ A2Msgs E H F vk inst ms

/-- **Part 1.** The meaning `M` accepts the calldata exactly when it is the contract encoding
    of `ni` public inputs and a message list of kinds `K` that the typed program accepts. -/
def Part1 (g1 : G1Codec G₁) (ni : Nat) (K : List WireSlot)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) (M : Prop) (cd : Bytes) : Prop :=
  M ↔ ∃ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    inst.size = ni ∧ ms.map Msg.slot = K ∧
    cd = calldataOf g1 ms (inst.toList.map frWord) ∧ Tacc inst ms

/-- **The algebra equivalence for one call, from the six parts.** -/
theorem algebra_call (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (K : List WireSlot) (k₁ : Nat)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) (M : Prop) (cd : Bytes)
    (hc : E.g1.compressedRoundtrip)
    (h1 : SchedRead E H F vk K) (h2 : SchedWire E H F vk K) (h3 : SchedPrefix E H F vk K k₁)
    (p1 : Part1 E.g1 ni K Tacc M cd)
    (ps : Part2Sound E H F params vk ni acc K Tacc)
    (pc : Part2Complete E H F params vk ni acc K Tacc) :
    (M → Reference.Accepts E H F params vk ni acc cd ∨
        LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd ∨
        AccPairingCancels E H F params vk ni acc cd) ∧
    (Reference.Accepts E H F params vk ni acc cd →
        M ∨ EvalChallengeInDomain E H F params vk ni acc cd) := by
  constructor
  · intro hM
    obtain ⟨inst, ms, hn, hk, rfl, ht⟩ := p1.mp hM
    rcases ps inst ms hn hk ht with ⟨hok, ha⟩ | h | h
    · exact .inl ((accepts_iff_msgs E H F params vk ni acc K _ hc h1 h2).mpr
        ⟨inst, ms, hn, hk, rfl, hok, ha⟩)
    · exact .inr (.inl (a1_of_msgs E H F vk ni K k₁ h3 inst ms hn hk h))
    · exact .inr (.inr (a3_of_msgs E H F params vk ni acc K h2 inst ms hn hk h))
  · intro hR
    obtain ⟨inst, ms, hn, hk, rfl, hok, ha⟩ :=
      (accepts_iff_msgs E H F params vk ni acc K cd hc h1 h2).mp hR
    rcases pc inst ms hn hk hok ha with ht | h
    · exact .inl (p1.mpr ⟨inst, ms, hn, hk, rfl, ht⟩)
    · exact .inr (a2_of_msgs E H F params vk ni acc K hc h2 inst ms hn hk hok ha h)

end Ref

/-! ### From the parts to `Statements.Algebra` -/

/-- **The six parts for a generator**: under the hypotheses of `Statements.Algebra` other than
    "not excluded", there are a schedule `K`, a cut `k₁` and a typed verdict with the six parts.
    `gen_algebraParts` (`Midfall/Proofs/Algebra/Main.lean`) proves this for `Midfall.gen`. -/
def AlgebraParts (gen : Generator) : Prop :=
  ∀ {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
    [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
    [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
    (params : ParamsVerifierKZG G₁ G₂) (product : Midfall.Yul.PairingProduct)
    (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → E.dummyQueries = false → RustConstants E →
    Decodes E c₂ I vk params → G1CodecLaws E.g1 → HonestPrecompiles P product →
    Eip2537.Holds E.g1 c₂ product →
    (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) →
    ∃ (K : List WireSlot) (k₁ : Nat) (Tacc : Array (Fr r) → List (Msg (Fr r) G₁) → Prop),
      SchedRead E H (Features.of I.render) vk K ∧
      SchedWire E H (Features.of I.render) vk K ∧
      SchedPrefix E H (Features.of I.render) vk K k₁ ∧
      Part1 E.g1 I.ni K Tacc (Meaning.Accepts A fmp W P H call) call.calldata ∧
      Part2Sound E H (Features.of I.render) params vk I.ni I.config.accumulator K Tacc ∧
      Part2Complete E H (Features.of I.render) params vk I.ni I.config.accumulator K Tacc

/-- **The parts give `Statements.Algebra`.** -/
theorem algebra_of_parts {gen : Generator} (h : AlgebraParts gen) : Statements.Algebra gen := by
  intro S H I A fmp W P call hgen hlink hS hx hfmp
  obtain ⟨K, k₁, Tacc, h1, h2, h3, p1, ps, pc⟩ :=
    h S.E S.c₂ S.vk S.params S.product H I A fmp W P call hgen hlink hS.noDummies hS.constants
      hS.input hS.codec hS.honest hS.curve hfmp
  obtain ⟨hs, hcpl⟩ := algebra_call S.E H (Features.of I.render) S.params S.vk I.ni
    I.config.accumulator K k₁ Tacc _ call.calldata hS.codec.compressedRoundtrip h1 h2 h3 p1 ps pc
  constructor
  · intro hM
    rcases hs hM with h | h | h
    · exact h
    · exact absurd (.inl h) hx
    · exact absurd (.inr (.inr h)) hx
  · intro hR
    rcases hcpl hR with h | h
    · exact h
    · exact absurd (.inr (.inl h)) hx

/-! ### Part 1 in two halves -/

section Halves
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

/-- **(a) Good path.** On a calldata that is the encoding of `ni` instances and messages of
    kinds `K`, the meaning accepts exactly when the typed verdict does. Proved by the chain of
    `Refines` (`goodPath_of_sections`, `Stages/Glue/ChainGood.lean`). -/
def GoodPath (g1 : G1Codec G₁) (ni : Nat) (K : List WireSlot)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) (M : Bytes → Prop) : Prop :=
  ∀ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    inst.size = ni → ms.map Msg.slot = K →
    (M (calldataOf g1 ms (inst.toList.map frWord)) ↔ Tacc inst ms)

/-- **(b) Garbage.** If the meaning accepts a calldata, it is such an encoding. Proved at word
    level from the checks an accepting run has passed (`garbage`, `Stages/Garbage/Accepted.lean`):
    shape, canonicality of every scalar, and the success of the precompile calls that take each
    point. -/
def Garbage (g1 : G1Codec G₁) (ni : Nat) (K : List WireSlot) (M : Bytes → Prop) : Prop :=
  ∀ cd, M cd → ∃ (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
    inst.size = ni ∧ ms.map Msg.slot = K ∧ cd = calldataOf g1 ms (inst.toList.map frWord)

/-- The two halves give `Part1` at every calldata. -/
theorem part1_of_halves (g1 : G1Codec G₁) (ni : Nat) (K : List WireSlot)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) (M : Bytes → Prop)
    (ha : GoodPath g1 ni K Tacc M) (hb : Garbage (p := p) g1 ni K M) (cd : Bytes) :
    Part1 g1 ni K Tacc (M cd) cd := by
  constructor
  · intro hM
    obtain ⟨inst, ms, hn, hk, rfl⟩ := hb cd hM
    exact ⟨inst, ms, hn, hk, rfl, (ha inst ms hn hk).mp hM⟩
  · rintro ⟨inst, ms, hn, hk, rfl, ht⟩
    exact (ha inst ms hn hk).mpr ht

/-- And back: `Part1` at every calldata gives the garbage half, so (b) is not stronger than
    `Part1`. -/
theorem garbage_of_part1 (g1 : G1Codec G₁) (ni : Nat) (K : List WireSlot)
    (Tacc : Array (Fr p) → List (Msg (Fr p) G₁) → Prop) (M : Bytes → Prop)
    (h : ∀ cd, Part1 g1 ni K Tacc (M cd) cd) : Garbage (p := p) g1 ni K M := by
  intro cd hM
  obtain ⟨inst, ms, hn, hk, hcd, -⟩ := (h cd).mp hM
  exact ⟨inst, ms, hn, hk, hcd⟩

end Halves

end Midfall.Proofs.Algebra.Stages
