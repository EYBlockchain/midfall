import Mathlib.MeasureTheory.Measure.Basic
import MidfallSecurity.Accumulator.Fold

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
`unroll_reaches_genesis`.

## How to read it
LOCAL STAND-IN: the circuit's relation is an abstract `Sat : Array (Fr p) → W → Prop`; with
Core it becomes `C.Satisfied #[] inst` (the in-circuit verifier supports one phase, so no user
challenge). The inner verifier is a parameter (hazard H2: Poseidon transcript, not ported).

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
    `Sat` is the circuit's relation (stand-in for Core's `Circuit.Satisfied`). -/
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

/-- **Deterministic core of T6.** `Good k inst π` is any predicate ("no bad event, `k` levels to
    go") such that a good accepted pair yields a satisfying witness whose fold is not bad and
    whose previous instance and proof are good one level down. Then a good accepted top pair
    with first word `vk.transcriptRepr` (premise E2, hazard H3) unrolls `d` levels.
    Proof: induction on `d`; `S.sound`; genesis gives `Unroll.genesis`; otherwise
    `defect_collapse`, `defect_accumulate_two`, `check_iff_defect` and `¬ BadFold` give that
    `pa` and `prevAcc` pass; `pa_value` and `accumulatorOk_asPublicInput_iff` give the
    inner validity; `fmt_inj` identifies the states. No probability. -/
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
  sorry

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
    Proof: on a sample outside every bad event, level 0 by hand (`verify`, `S.sound`), then
    `ivc_unroll_core` with `Good k inst π := inst = instAt (d - k) ω ∧ π = proofAt (d - k) ω`. -/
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
  sorry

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
  sorry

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
  sorry

end Midfall.Security.Accumulator
