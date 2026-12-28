import Mathlib.MeasureTheory.Measure.Basic
import MidfallSecurity.Accumulator.Fold
import MidfallSecurity.Core.Relation

/-!
# Accumulator.Ivc: T6, depth-bounded recursion, with its two hypotheses named

## What this file is
The IVC step relation of `aggregation/src/ivc/circuit.rs` ((R1)-(R6) of R/06 §2.3), the
hypothesis that a circuit enforces it (`IvcCircuitSpec`, both directions), the unrolled chain
(`Unroll`), the deterministic core (`ivc_unroll_core`), the sample-level inclusion
(`ivc_bad_subset`) and T6 as a union bound (`ivc_depth_bounded`).

## What it is for
SECURITY-SPEC T6 (§1, §7.5): conditional on per-level knowledge soundness and fold soundness,
an accepted depth-`d` chain unrolls to `d` valid steps.

## Where it sits
Imports `Accumulator/Fold` and Mathlib's measures (only for the final union bound).

## The main declarations
`IvcApp`, `InnerVerifier`, `StepData`, `ivcInst`, `StepRel`, `IvcCircuitSpec`, `ValidIn`,
`Unroll`, `BadFold`, `ivc_unroll_core`, `ivc_bad_subset`, `ivc_depth_bounded`,
`unroll_reaches_genesis`; `step_back` (one level of the unrolling, shared by the core and the
top level) and the satisfiable `StepRel` example (`unitApp`, `oneAcc`). For the headline
(`Assembly/T6.lean`), the hypotheses in the deployment's form, on Core's relation:
`EnforcesStep` (U5), `DecodesLength`, `ChainReads`, `TopKnowledgeError`,
`InnerKnowledgeError` (S10), `FoldError`.

## How to read it
LOCAL STAND-IN: the circuit's relation is an abstract `Sat : Array (Fr p) → W → Prop`. With
Core it is `C.Satisfied #[] inst` (the in-circuit verifier supports one phase, so no user
challenge) restricted to instances of the deployed length: `IvcCircuitSpec.sound` for every
`inst` cannot hold for Core's relation unless the circuit is unsatisfiable, because Core reads
the public inputs padded with zeros (`Assembly.sound_core_unsat`). The last section states the
hypotheses in that form. The inner verifier is a parameter (hazard H2: Poseidon transcript, not
ported).

## What it does not do
It does not prove the two hypotheses (hash in circuit; extractor-derived adversaries are not
algebraic, decision S10). It does not model the sponge: `sponge` is a parameter.
-/

set_option autoImplicit false

namespace Midfall.Security.Accumulator

open Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- An IVC application: the user traits of `aggregation/src/ivc/mod.rs`. -/
structure IvcApp (p : ℕ) where
  /-- the state -/
  State : Type
  /-- the transition witness -/
  TWit : Type
  /-- the transition `T` -/
  step : State → TWit → State
  /-- `IvcState::is_genesis` -/
  isGenesis : State → Prop
  /-- `format_public_input` -/
  fmt : State → Array (Fr p)
  /-- its constant size -/
  fmtSize : ℕ
  /-- sizes agree -/
  fmt_size : ∀ s, (fmt s).size = fmtSize
  /-- the encoding determines the state (user code; nothing in Rust enforces it) -/
  fmt_inj : Function.Injective fmt

/-- The inner verifier: `prepare` with the Poseidon transcript, up to the two evaluated sides
    of its deferred pairing (hazard H2). A parameter. -/
structure InnerVerifier (p : ℕ) (G₁ : Type) where
  /-- the two sides, or `none` when it fails before the pairing -/
  sides : VerifyingKey (Fr p) G₁ → Array (Fr p) → Bytes → Option (G₁ × G₁)

/-- The inner verifier accepts `π` for `inst`: its two sides satisfy Rust's pairing equation. -/
def InnerVerifier.AcceptsProof (V : InnerVerifier p G₁) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) : Prop :=
  ∃ L R, V.sides vk inst π = some (L, R) ∧ rustPairingCheck (Gₜ := Gₜ) params L R

/-- What one satisfied step decomposes into (the IVC witness, `ivc/circuit.rs:59-65`). -/
structure StepData (app : IvcApp p) (G₁ G₂ Gₜ : Type) where
  /-- the public key digest -/
  vkRepr : Fr p
  /-- the new state -/
  state : app.State
  /-- the new accumulator -/
  acc : KzgAcc (Fr p) G₁ G₂ Gₜ
  /-- the previous state -/
  prevState : app.State
  /-- the transition witness -/
  tw : app.TWit
  /-- the previous accumulator -/
  prevAcc : KzgAcc (Fr p) G₁ G₂ Gₜ
  /-- the previous proof -/
  prevProof : Bytes
  /-- the previous proof's accumulator, scaled by the genesis bit -/
  pa : KzgAcc (Fr p) G₁ G₂ Gₜ
  /-- the fold before `collapse` -/
  uncollapsed : KzgAcc (Fr p) G₁ G₂ Gₜ

/-- The public inputs of an IVC instance (`format_instance`, `ivc/circuit.rs:125-131`). -/
def ivcInst (app : IvcApp p) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vkRepr : Fr p) (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Array (Fr p) :=
  #[vkRepr] ++ app.fmt s ++ (KzgAcc.asPublicInput enc codec a).map wordFr

/-- **The step relation** (R1)-(R6), soundness direction; clause 4 semantic (hazard H6). -/
structure StepRel (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (d : StepData app G₁ G₂ Gₜ) : Prop where
  /-- (public inputs) -/
  inst_eq : inst = ivcInst app enc codec d.vkRepr d.state d.acc
  /-- (R2 for the output) -/
  acc_shape : CollapsedShape (selfVkFixedBaseNames (P := P) vk) d.acc
  /-- (R1) -/
  step_eq : d.state = app.step d.prevState d.tw
  /-- (R2) -/
  prev_shape : CollapsedShape (selfVkFixedBaseNames (P := P) vk) d.prevAcc
  /-- shape of the proof part -/
  pa_sized : WellSized d.pa ∧ NamesIn (selfVkFixedBases (P := P) vk) d.pa
  /-- (R3, R4): zero at genesis, else the inner verifier's deferred pairing -/
  pa_value :
    (app.isGenesis d.prevState ∧ d.pa.lhs.eval (selfVkFixedBases (P := P) vk) = 1 ∧
        d.pa.rhs.eval (selfVkFixedBases (P := P) vk) = 1) ∨
    (¬ app.isGenesis d.prevState ∧
        V.sides vk (ivcInst app enc codec d.vkRepr d.prevState d.prevAcc) d.prevProof =
          some (d.pa.lhs.eval (selfVkFixedBases (P := P) vk),
                d.pa.rhs.eval (selfVkFixedBases (P := P) vk)))
  /-- (R5, R6): the fold with the sponge of both encodings, then `collapse` -/
  fold_eq :
    KzgAcc.accumulate F numBits
        (sponge ((KzgAcc.asPublicInput enc codec d.pa ++
          KzgAcc.asPublicInput enc codec d.prevAcc).map wordFr))
        #[d.pa, d.prevAcc] = .ok d.uncollapsed ∧ d.acc = d.uncollapsed.collapse

/-- **Hypothesis (b): the step circuit enforces the step relation**, both directions.
    `Sat` is the circuit's relation (stand-in for Core's `Circuit.Satisfied`). It holds for the
    ideal relation (the `example` below). It is false for Core's `C.Satisfied #[]` as soon as one
    step exists (`Assembly.not_ivcCircuitSpec_core`): Core pads the public inputs with zeros, so
    `sound` for every instance forces an unsatisfiable circuit (`Assembly.sound_core_unsat`).
    The headline therefore uses `EnforcesStep`, for instances of the deployed length. -/
structure IvcCircuitSpec (app : IvcApp p) (V : InnerVerifier p G₁)
    (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding)
    (codec : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁) (W : Type)
    (Sat : Array (Fr p) → W → Prop) where
  /-- the witness layout -/
  decode : W → StepData app G₁ G₂ Gₜ
  /-- soundness: a satisfying witness decodes to a step -/
  sound : ∀ inst w, Sat inst w → StepRel app V sponge F numBits enc codec vk inst (decode w)
  /-- completeness: every step has a satisfying witness (used by completeness only) -/
  complete : ∀ inst d, StepRel app V sponge F numBits enc codec vk inst d →
    ∃ w, Sat inst w ∧ decode w = d

/-- `IvcCircuitSpec` can hold: the ideal relation (witness = step data) satisfies it. -/
example (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vk : VerifyingKey (Fr p) G₁) :
    IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc codec vk (StepData app G₁ G₂ Gₜ)
      (fun inst (d : StepData app G₁ G₂ Gₜ) => StepRel app V sponge F numBits enc codec vk inst d) :=
  { decode := id, sound := fun _ _ h => h, complete := fun _ d h => ⟨d, h, rfl⟩ }

/-- An instance is valid for the inner verifier: a proof passes and the accumulator passes. -/
def ValidIn (V : InnerVerifier p G₁) (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (inst : Array (Fr p)) : Prop :=
  (∃ π, V.AcceptsProof (Gₜ := Gₜ) params vk inst π) ∧ accumulatorOk E params vk (some enc) inst

/-- **`Unroll d s`**: `s` is at most `d` steps after a genesis state, or exactly `d` steps after
    a state that still has a valid inner instance. No depth counter in the circuit (H15). -/
inductive Unroll (app : IvcApp p) (StillValid : app.State → Prop) : ℕ → app.State → Prop
  | genesis {d : ℕ} {s s₀ : app.State} {tw : app.TWit} :
      app.isGenesis s₀ → s = app.step s₀ tw → Unroll app StillValid (d + 1) s
  | stop {s : app.State} : StillValid s → Unroll app StillValid 0 s
  | step {d : ℕ} {s s' : app.State} {tw : app.TWit} :
      s = app.step s' tw → Unroll app StillValid d s' → Unroll app StillValid (d + 1) s

/-- The fold of a decomposed step is bad: the output passes, an input fails. -/
def BadFold {app : IvcApp p} (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (d : StepData app G₁ G₂ Gₜ) : Prop :=
  d.acc.check params (selfVkFixedBases (P := P) vk) = .ok true ∧
  ¬ (d.pa.check params (selfVkFixedBases (P := P) vk) = .ok true ∧
     d.prevAcc.check params (selfVkFixedBases (P := P) vk) = .ok true)

/-- The encoding side conditions of `accumulatorOk_asPublicInput_iff` for an IVC instance. -/
structure IvcEncodingOk (app : IvcApp p) (enc : AccumulatorEncoding) : Prop where
  /-- encoding A -/
  kind : enc.kind = .pointAndScalar
  /-- seven 56-bit limbs -/
  shape : enc.limbShapeOk = true
  /-- the accumulator follows `vk_repr` and the state -/
  offset : enc.offset = 1 + app.fmtSize

/-- `IvcEncodingOk` can hold: the generator's `AccumulatorEncoding.new` at the right offset. -/
example (app : IvcApp p) : IvcEncodingOk app (AccumulatorEncoding.new (1 + app.fmtSize) 7 56) :=
  ⟨rfl, rfl, rfl⟩

/-- The one-state IVC application: its only state is a genesis state, with no public state
    words. A witness for the satisfiable `StepRel` example below. -/
def unitApp : IvcApp p where
  State := Unit
  TWit := Unit
  step := fun _ _ => ()
  isGenesis := fun _ => True
  fmt := fun _ => #[]
  fmtSize := 0
  fmt_size := fun _ => rfl
  fmt_inj := fun _ _ _ => rfl

/-- The accumulator with one identity base and scalar `1` on each side and no fixed-base
    scalar: collapsed, well sized, and both sides evaluate to the identity. -/
def oneAcc : KzgAcc (Fr p) G₁ G₂ Gₜ :=
  { lhs := { bases := #[1], scalars := #[1], fixedBaseScalars := #[] }
    rhs := { bases := #[1], scalars := #[1], fixedBaseScalars := #[] } }

/-- **`StepRel` can hold** (non-vacuity of hypothesis (b)): the genesis step of `unitApp`, for
    every inner verifier, sponge, profile, encoding, codec and key. The proof part and the
    previous accumulator are `oneAcc` (the genesis case of (R3, R4) asks for identity sides), the
    output is the collapsed fold the Reference computes with the sponge's scalar, and the
    instance is the output's own `ivcInst`. -/
example (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : ℕ)
    (enc : AccumulatorEncoding) (codec : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁) :
    ∃ (inst : Array (Fr p)) (d : StepData unitApp G₁ G₂ Gₜ),
      StepRel unitApp V sponge F numBits enc codec vk inst d := by
  -- The fold of `#[oneAcc, oneAcc]` is one `foldStep` (`accumulate_cons`); every field of
  -- `StepRel` then holds by computation on these small arrays.
  set r := sponge ((KzgAcc.asPublicInput enc codec (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂)
    (Gₜ := Gₜ)) ++ KzgAcc.asPublicInput enc codec (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂)
    (Gₜ := Gₜ))).map wordFr) with hr
  set U : KzgAcc (Fr p) G₁ G₂ Gₜ := foldStep oneAcc (oneAcc, foldWeight F numBits r 1) with hU
  refine ⟨ivcInst unitApp enc codec vk.transcriptRepr () U.collapse,
    { vkRepr := vk.transcriptRepr, state := (), acc := U.collapse, prevState := (), tw := (),
      prevAcc := oneAcc, prevProof := ByteArray.empty, pa := oneAcc, uncollapsed := U }, ?_⟩
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · -- (R2) for the output: one base and one scalar per side, no fixed-base scalar.
    refine ⟨rfl, rfl, ?_, rfl, rfl, Or.inl ?_⟩ <;>
      simp [hU, foldStep, KzgAcc.collapse, AccMsm.collapse, AccMsm.accumulateWithR, oneAcc]
  · -- (R2) for the previous accumulator.
    exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl (by simp [oneAcc])⟩
  · -- The proof part is well sized and names no fixed base.
    exact ⟨⟨rfl, rfl⟩, fun e he => by simp [oneAcc] at he⟩
  · -- (R3, R4), genesis: both sides of the proof part are the identity.
    refine Or.inl ⟨trivial, ?_, ?_⟩ <;> simp [oneAcc, accMsm_eval_single, gsmul_one]
  · -- (R5, R6): the Reference's fold, then `collapse`.
    refine ⟨?_, rfl⟩
    rw [accumulate_cons]
    rfl

/-- **Equal IVC instances have the same key digest and the same state**, whatever their
    accumulators: the first word is the digest, the next `fmtSize` words determine the state
    (`fmt_size`, `fmt_inj`). -/
theorem ivcInst_inj (app : IvcApp p) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    {v v' : Fr p} {s s' : app.State} {a a' : KzgAcc (Fr p) G₁ G₂ Gₜ}
    (h : ivcInst app enc codec v s a = ivcInst app enc codec v' s' a') : v = v' ∧ s = s' := by
  -- Split the arrays at `1 + fmtSize`, then at `1` (`Array.append_inj`).
  unfold ivcInst at h
  have h1 := (Array.append_inj h (by simp [app.fmt_size])).1
  have h2 := Array.append_inj h1 rfl
  exact ⟨by simpa using h2.1, app.fmt_inj h2.2⟩

/-- **One level of the unrolling.** A satisfying witness of an instance with the key's digest,
    whose fold is not bad, and whose instance accumulator passes, decomposes into a step from
    its previous state, which is a genesis state or has an instance (with the key's digest)
    whose proof the inner verifier accepts and whose accumulator passes. Used by
    `ivc_unroll_core` and, for the top level, by `ivc_bad_subset`. -/
theorem step_back (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    {Sat : Array (Fr p) → W → Prop}
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat)
    (henc : IvcEncodingOk app enc) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256) (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (w : W)
    (hsat : Sat (ivcInst app enc E.g1 vk.transcriptRepr s a) w)
    (hbad : ¬ BadFold params vk (S.decode w))
    (hacc : accumulatorOk E params vk (some enc) (ivcInst app enc E.g1 vk.transcriptRepr s a)) :
    (S.decode w).vkRepr = vk.transcriptRepr ∧
      s = app.step (S.decode w).prevState (S.decode w).tw ∧
      (app.isGenesis (S.decode w).prevState ∨
        (V.AcceptsProof (Gₜ := Gₜ) params vk
            (ivcInst app enc E.g1 vk.transcriptRepr (S.decode w).prevState (S.decode w).prevAcc)
            (S.decode w).prevProof ∧
          accumulatorOk E params vk (some enc)
            (ivcInst app enc E.g1 vk.transcriptRepr (S.decode w).prevState (S.decode w).prevAcc))) := by
  -- Strategy: 1. `S.sound` gives the step relation, whose public inputs identify the digest and
  -- the state (`ivcInst_inj`); 2. at genesis, done; 3. otherwise the instance accumulator is the
  -- step's output (`accumulatorOk_asPublicInput_iff`, the output being collapsed), so it passes,
  -- and `¬ BadFold` makes both fold inputs pass; 4. the proof part passing is the inner pairing
  -- (`kzgAcc_check_iff`), the previous accumulator passing is `accumulatorOk` of the previous
  -- instance (`accumulatorOk_asPublicInput_iff` again).
  -- Step 1.
  have hR := S.sound _ w hsat
  obtain ⟨hv, hs⟩ := ivcInst_inj app enc E.g1 hR.inst_eq
  have hpre : ∀ (v : Fr p) (s' : app.State), (#[v] ++ app.fmt s').size = enc.offset := by
    intro v s'
    simp [app.fmt_size, henc.offset, Nat.add_comm]
  refine ⟨hv.symm, hs.trans hR.step_eq, ?_⟩
  rcases hR.pa_value with ⟨hg, -, -⟩ | ⟨-, hsides⟩
  · -- Step 2.
    exact Or.inl hg
  · -- Step 3.
    right
    have hout : (S.decode w).acc.check params (selfVkFixedBases (P := P) vk) = .ok true := by
      rw [hR.inst_eq] at hacc
      exact (accumulatorOk_asPublicInput_iff E params vk enc henc.kind henc.shape hc hp hp'
        (S.decode w).acc hR.acc_shape _ (hpre _ _)).1 hacc
    obtain ⟨hpa, hprev⟩ : (S.decode w).pa.check params (selfVkFixedBases (P := P) vk) = .ok true ∧
        (S.decode w).prevAcc.check params (selfVkFixedBases (P := P) vk) = .ok true := by
      by_contra h
      exact hbad ⟨hout, h⟩
    -- Step 4.
    rw [← hv] at hsides
    exact ⟨⟨_, _, hsides, ((kzgAcc_check_iff _ _ _).1 hpa).2.2⟩,
      (accumulatorOk_asPublicInput_iff E params vk enc henc.kind henc.shape hc hp hp'
        (S.decode w).prevAcc hR.prev_shape _ (hpre _ _)).2 hprev⟩

/-- **Deterministic core of T6.** `Good k inst π` is any predicate ("no bad event, `k` levels to
    go") such that a good accepted pair yields a satisfying witness whose fold is not bad and
    whose previous instance and proof are good one level down. Then a good accepted top pair
    with first word `vk.transcriptRepr` (premise E2, hazard H3) unrolls `d` levels.
    Proof: induction on `d`; at `0` the pair itself is the still-valid instance; otherwise
    `hwit` gives the witness and `step_back` the step: genesis gives `Unroll.genesis`, else the
    previous instance is accepted and its accumulator passes, so the induction hypothesis
    applies. `BadFold` is stated on `check` directly, so no defect algebra is needed here.
    No probability. -/
theorem ivc_unroll_core (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    {Sat : Array (Fr p) → W → Prop}
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat)
    (henc : IvcEncodingOk app enc) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256)
    (Good : ℕ → Array (Fr p) → Bytes → Prop)
    (hwit : ∀ k inst π, Good (k + 1) inst π →
      V.AcceptsProof (Gₜ := Gₜ) params vk inst π → accumulatorOk E params vk (some enc) inst →
      ∃ w, Sat inst w ∧ ¬ BadFold params vk (S.decode w) ∧
        Good k (ivcInst app enc E.g1 (S.decode w).vkRepr (S.decode w).prevState
          (S.decode w).prevAcc) (S.decode w).prevProof) :
    ∀ (d : ℕ) (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (π : Bytes),
      Good d (ivcInst app enc E.g1 vk.transcriptRepr s a) π →
      V.AcceptsProof (Gₜ := Gₜ) params vk (ivcInst app enc E.g1 vk.transcriptRepr s a) π →
      accumulatorOk E params vk (some enc) (ivcInst app enc E.g1 vk.transcriptRepr s a) →
      Unroll app (fun s' => ∃ a' : KzgAcc (Fr p) G₁ G₂ Gₜ, ValidIn V E params vk enc
        (ivcInst app enc E.g1 vk.transcriptRepr s' a')) d s := by
  -- Induction on `d`, for every state, accumulator and proof.
  intro d
  induction d with
  | zero =>
      intro s a π _ hπ hacc
      exact Unroll.stop ⟨a, ⟨π, hπ⟩, hacc⟩
  | succ k ih =>
      intro s a π hg hπ hacc
      obtain ⟨w, hsat, hbad, hgood⟩ := hwit k _ π hg hπ hacc
      obtain ⟨hv, hstep, hcase⟩ :=
        step_back app V sponge F numBits enc E params vk S henc hc hp hp' s a w hsat hbad hacc
      rcases hcase with hgen | ⟨hπ', hacc'⟩
      · exact Unroll.genesis hgen hstep
      · rw [hv] at hgood
        exact Unroll.step hstep (ih _ _ _ hgood hπ' hacc')

/-- The event T6 bounds, on a sample `ω`: the top proof and accumulator are accepted, the top
    instance has the key's digest, and the state does not unroll `d` levels. -/
def IvcFails {Ω : Type} (app : IvcApp p) (V : InnerVerifier p G₁) (E : VerifierEnv p G₁ G₂ Gₜ)
    (Hout : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (d : ℕ) (instAt : ℕ → Ω → Array (Fr p))
    (proofAt : ℕ → Ω → Bytes) : Set Ω :=
  {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
       accumulatorOk E params vk (some enc) (instAt 0 ω) ∧
       ∃ (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ),
         instAt 0 ω = ivcInst app enc E.g1 vk.transcriptRepr s a ∧
         ¬ Unroll app (fun s' => ∃ a' : KzgAcc (Fr p) G₁ G₂ Gₜ, ValidIn V E params vk enc
           (ivcInst app enc E.g1 vk.transcriptRepr s' a')) d s}

/-- **T6 at sample level (deterministic)**: a failing sample lies in some level's bad event:
    knowledge soundness fails at level `j` (`ksBad j`) or its fold is bad. `hchain`: level
    `j + 1`'s instance and proof are read out of level `j`'s extracted witness.
    Proof: on a sample outside every bad event, level 0 by hand (`verify`, `step_back`), then
    `ivc_unroll_core` on the `d - 1` levels below with
    `Good k inst π := k ≤ d - 1 ∧ inst = instAt (d - k) ω ∧ π = proofAt (d - k) ω`. -/
theorem ivc_bad_subset {Ω : Type} (app : IvcApp p) (V : InnerVerifier p G₁)
    (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding)
    (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) {W : Type} {Sat : Array (Fr p) → W → Prop}
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat)
    (henc : IvcEncodingOk app enc) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256) (d : ℕ) (hd : 1 ≤ d)
    (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → W)
    (hchain : ∀ j ω,
      instAt (j + 1) ω = ivcInst app enc E.g1 (S.decode (witAt j ω)).vkRepr
        (S.decode (witAt j ω)).prevState (S.decode (witAt j ω)).prevAcc ∧
      proofAt (j + 1) ω = (S.decode (witAt j ω)).prevProof) :
    IvcFails app V E Hout F params vk enc d instAt proofAt ⊆
      ⋃ j ∈ Finset.range d,
        ({ω | (if j = 0 then verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok ()
               else V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω)) ∧
             ¬ Sat (instAt j ω) (witAt j ω)} ∪
         {ω | BadFold params vk (S.decode (witAt j ω))}) := by
  -- Strategy: take a failing sample outside every bad event; then every accepted level has a
  -- satisfying witness and a good fold. 1. Level 0 by hand: `verify` accepts, so the witness
  -- satisfies, and `step_back` gives the step from the previous state; 2. at genesis, done;
  -- 3. otherwise `ivc_unroll_core` on the `d - 1` levels below, with
  -- `Good k inst π := k ≤ d - 1 ∧ inst = instAt (d - k) ω ∧ π = proofAt (d - k) ω`, whose
  -- `hwit` is the absence of bad events at level `d - (k + 1) ≥ 1` and `hchain`. The sample
  -- then unrolls, against `IvcFails`.
  rintro ω ⟨hver, hacc, s, a, hinst, hnot⟩
  by_contra hω
  have hout : ∀ j < d, ω ∉
      ({ω | (if j = 0 then verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok ()
               else V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω)) ∧
             ¬ Sat (instAt j ω) (witAt j ω)} ∪
         {ω | BadFold params vk (S.decode (witAt j ω))}) :=
    fun j hj h => hω (Set.mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, h⟩)
  have hsat : ∀ j < d,
      (if j = 0 then verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok ()
        else V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω)) →
      Sat (instAt j ω) (witAt j ω) :=
    fun j hj hc => by_contra fun h => hout j hj (Or.inl ⟨hc, h⟩)
  have hfold : ∀ j < d, ¬ BadFold params vk (S.decode (witAt j ω)) :=
    fun j hj h => hout j hj (Or.inr h)
  apply hnot
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  -- Step 1.
  have hs0 := hsat 0 (by omega) (by simpa using hver)
  rw [hinst] at hs0 hacc
  obtain ⟨hv, hstep, hcase⟩ := step_back app V sponge F numBits enc E params vk S henc hc hp hp'
    s a (witAt 0 ω) hs0 (hfold 0 (by omega)) hacc
  rcases hcase with hgen | ⟨hπ', hacc'⟩
  · -- Step 2.
    exact Unroll.genesis hgen hstep
  · -- Step 3.
    refine Unroll.step hstep (ivc_unroll_core app V sponge F numBits enc E params vk S henc hc hp
      hp' (fun k inst π => k ≤ d' ∧ inst = instAt (d' + 1 - k) ω ∧ π = proofAt (d' + 1 - k) ω)
      ?_ d' _ _ _ ?_ hπ' hacc')
    · rintro k inst π ⟨hk, rfl, rfl⟩ hπ -
      have hj1 : d' + 1 - (k + 1) ≠ 0 := by omega
      have hjk : d' + 1 - k = d' + 1 - (k + 1) + 1 := by omega
      refine ⟨witAt (d' + 1 - (k + 1)) ω,
        hsat _ (by omega) (by simp only [hj1, ↓reduceIte]; exact hπ), hfold _ (by omega),
        by omega, ?_, ?_⟩
      · rw [hjk]
        exact (hchain _ ω).1.symm
      · rw [hjk]
        exact (hchain _ ω).2.symm
    · refine ⟨le_rfl, ?_, ?_⟩
      · rw [show d' + 1 - d' = 0 + 1 by omega, (hchain 0 ω).1, hv]
      · rw [show d' + 1 - d' = 0 + 1 by omega, (hchain 0 ω).2]

/-- **T6, depth-bounded recursion**: for any measure, the failure event has measure at most
    `Σ_{j<d} (εKS j + εFold j)`. `hKS` at `j ≥ 1` is the heuristic assumption (hash in a
    circuit; extractor-derived adversaries not algebraic); `hFold` is T5 with a query bound.
    Proof: `ivc_bad_subset`, `measure_mono`, `measure_biUnion_finset_le`, `measure_union_le`. -/
theorem ivc_depth_bounded {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p) (F : Features)
    (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    {Sat : Array (Fr p) → W → Prop}
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat)
    (henc : IvcEncodingOk app enc) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256) (d : ℕ) (hd : 1 ≤ d)
    (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → W)
    (εKS εFold : ℕ → ENNReal)
    (hKS0 : μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
      ¬ Sat (instAt 0 ω) (witAt 0 ω)} ≤ εKS 0)
    (hKS : ∀ j, 1 ≤ j → j < d → μ {ω | V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω)
      (proofAt j ω) ∧ ¬ Sat (instAt j ω) (witAt j ω)} ≤ εKS j)
    (hFold : ∀ j, j < d → μ {ω | BadFold params vk (S.decode (witAt j ω))} ≤ εFold j)
    (hchain : ∀ j ω,
      instAt (j + 1) ω = ivcInst app enc E.g1 (S.decode (witAt j ω)).vkRepr
        (S.decode (witAt j ω)).prevState (S.decode (witAt j ω)).prevAcc ∧
      proofAt (j + 1) ω = (S.decode (witAt j ω)).prevProof) :
    μ (IvcFails app V E Hout F params vk enc d instAt proofAt)
      ≤ ∑ j ∈ Finset.range d, (εKS j + εFold j) := by
  -- The inclusion of `ivc_bad_subset`, then the union bound over the levels and over the two
  -- events of each level; level `0`'s knowledge event is `hKS0`, the others `hKS`.
  refine (MeasureTheory.measure_mono (ivc_bad_subset app V sponge F numBits enc E Hout params vk
    S henc hc hp hp' d hd instAt proofAt witAt hchain)).trans
    ((MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have hjd := Finset.mem_range.1 hj
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ (hFold j hjd))
  by_cases hj0 : j = 0
  · subst hj0
    simpa using hKS0
  · simpa [hj0] using hKS j (Nat.one_le_iff_ne_zero.2 hj0) hjd

/-! ## The hypotheses of T6 in the deployment's form

The headline `Assembly.T6Statement` states T6 on Core's relation `C.Satisfied #[]` (the
extracted witness of T4) and names each hypothesis below. Each is a property of the deployed
circuit, of its witness layout, of the chain of levels, or of one level's error; none is a free
proposition. `Assembly.t6_hypotheses_hold` shows that all of them hold together, with errors
`0`, for a satisfiable circuit. -/

/-- **Hypothesis U5: the circuit enforces the step.** Every assignment that satisfies `C` (Core's
    relation, no user challenge) for an instance of the deployed length `L` decodes to a step
    of that instance (`StepRel`, (R1)-(R6): the new state is the transition of the previous
    one, the new accumulator is the collapsed fold of the proof's accumulator and the previous
    accumulator, with the in-circuit sponge's scalar).
    The length is what lets a real circuit meet it: Core reads the public inputs padded with
    zeros, so a circuit cannot tell `inst` from `inst.push 0`, while a step fixes its instance.
    Without `inst.size = L` the hypothesis forces `C` to be unsatisfiable
    (`Assembly.sound_core_unsat`). -/
def EnforcesStep (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (L : ℕ)
    (decode : Assignment (Fr p) → StepData app G₁ G₂ Gₜ) : Prop :=
  ∀ inst w, inst.size = L → C.Satisfied #[] inst w →
    StepRel app V sponge F numBits enc codec vk inst (decode w)

/-- **The witness layout fixes the previous instance's length.** For every assignment, the
    previous instance read out of it (`vk_repr`, previous state, previous accumulator) has the
    deployed length `L`: the circuit verifies a proof of itself, and the previous accumulator
    sits in cells of a fixed shape. -/
def DecodesLength (app : IvcApp p) (enc : AccumulatorEncoding) (codec : G1Codec G₁) (L : ℕ)
    (decode : Assignment (Fr p) → StepData app G₁ G₂ Gₜ) : Prop :=
  ∀ w, (ivcInst app enc codec (decode w).vkRepr (decode w).prevState (decode w).prevAcc).size = L

/-- **The chain of levels.** On every sample, level `j + 1`'s instance and proof are the previous
    instance and proof carried by level `j`'s extracted witness. This is how the levels of the
    experiment are defined from the extractors' outputs, not a property of the adversary. -/
def ChainReads {Ω : Type} (app : IvcApp p) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (decode : Assignment (Fr p) → StepData app G₁ G₂ Gₜ) (instAt : ℕ → Ω → Array (Fr p))
    (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → Assignment (Fr p)) : Prop :=
  ∀ j ω,
    instAt (j + 1) ω = ivcInst app enc codec (decode (witAt j ω)).vkRepr
      (decode (witAt j ω)).prevState (decode (witAt j ω)).prevAcc ∧
    proofAt (j + 1) ω = (decode (witAt j ω)).prevProof

/-- **The top level's knowledge error**: the probability that the Reference verifier accepts the
    top proof while the extracted assignment does not satisfy `C`, at most `ε`. This is the
    event of T4 for the top level, where the adversary is the algebraic prover. -/
def TopKnowledgeError {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash) (F : Features) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (instAt : ℕ → Ω → Array (Fr p))
    (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → Assignment (Fr p)) (ε : ENNReal) : Prop :=
  μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
    ¬ C.Satisfied #[] (instAt 0 ω) (witAt 0 ω)} ≤ ε

/-- **The inner levels' knowledge errors (decision S10).** For each level `1 ≤ j < d`: the
    probability that the inner verifier accepts level `j`'s proof while the extracted assignment
    does not satisfy `C`, at most `ε j`. Assumed, not derived from T4: below the top the
    "prover" is built from an extractor, which is not algebraic, and the hash runs inside the
    circuit. This is the recursion heuristic. -/
def InnerKnowledgeError {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (V : InnerVerifier p G₁) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (d : ℕ) (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes)
    (witAt : ℕ → Ω → Assignment (Fr p)) (ε : ℕ → ENNReal) : Prop :=
  ∀ j, 1 ≤ j → j < d →
    μ {ω | V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω) ∧
      ¬ C.Satisfied #[] (instAt j ω) (witAt j ω)} ≤ ε j

/-- **The fold errors.** For each level `j < d`: the probability that the step decoded from level
    `j`'s assignment has a bad fold (the output accumulator passes `check`, an input does not),
    at most `ε j`. T5 counts the bad folding scalars for fixed inputs (`deferredCheck_two`); the
    probability needs the in-circuit sponge as a random oracle, so it is assumed here. -/
def FoldError {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {app : IvcApp p}
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (decode : Assignment (Fr p) → StepData app G₁ G₂ Gₜ) (d : ℕ)
    (witAt : ℕ → Ω → Assignment (Fr p)) (ε : ℕ → ENNReal) : Prop :=
  ∀ j, j < d → μ {ω | BadFold params vk (decode (witAt j ω))} ≤ ε j

/-- **With a height that the decider bounds, unrolling is reachability from genesis** in at
    most `d` steps. Proof: induction on `d`; `stop` cannot occur at positive height. -/
theorem unroll_reaches_genesis (app : IvcApp p) (StillValid : app.State → Prop)
    (height : app.State → ℕ) (hstep : ∀ s tw, height (app.step s tw) = height s + 1)
    (hgen : ∀ s, app.isGenesis s ↔ height s = 0)
    (d : ℕ) (s : app.State) (hs : height s ≤ d) (hpos : 0 < height s)
    (h : Unroll app StillValid d s) :
    ∃ (k : ℕ) (chain : Fin (k + 1) → app.State), k ≤ d ∧ chain 0 = s ∧
      app.isGenesis (chain (Fin.last k)) ∧
      ∀ i : Fin k, ∃ tw, chain i.castSucc = app.step (chain i.succ) tw := by
  -- Strategy: induction on the derivation of `Unroll`, with the two height bounds reverted.
  -- `genesis` gives the chain `[s, s₀]`; `stop` is impossible at positive height (`hpos`,
  -- `height s ≤ 0`); `step` from `s'`: if `s'` has height zero it is a genesis state (`hgen`)
  -- and the chain is `[s, s']`, otherwise the induction hypothesis gives a chain for `s'`
  -- (its height is one less, `hstep`) and `Fin.cons s` extends it.
  revert hs hpos
  induction h with
  | @genesis d s s₀ tw hg he =>
      intro _ _
      refine ⟨1, ![s, s₀], by omega, rfl, hg, fun i => ⟨tw, ?_⟩⟩
      rw [Fin.fin_one_eq_zero i]
      exact he
  | stop _ => intro hs hpos; omega
  | @step d s s' tw he _ ih =>
      intro hs hpos
      have hh : height s = height s' + 1 := by rw [he, hstep]
      by_cases h0 : height s' = 0
      · refine ⟨1, ![s, s'], by omega, rfl, (hgen s').2 h0, fun i => ⟨tw, ?_⟩⟩
        rw [Fin.fin_one_eq_zero i]
        exact he
      · obtain ⟨k, chain, hk, h0', hlast, hlink⟩ := ih (by omega) (by omega)
        refine ⟨k + 1, Fin.cons s chain, by omega, rfl, ?_, fun i => ?_⟩
        · rw [← Fin.succ_last, Fin.cons_succ]
          exact hlast
        · refine Fin.cases ⟨tw, ?_⟩ (fun j => ?_) i
          · simp only [Fin.castSucc_zero, Fin.cons_zero, Fin.succ_zero_eq_one, Fin.cons_one]
            rw [h0']
            exact he
          · obtain ⟨tw', htw'⟩ := hlink j
            refine ⟨tw', ?_⟩
            rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ]
            exact htw'

end Midfall.Security.Accumulator
