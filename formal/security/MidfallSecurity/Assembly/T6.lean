import MidfallSecurity.Accumulator.Ivc
import MidfallSecurity.Witness.ToyGroup
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# T6 assembled: depth-bounded recursion, on Core's relation

## What this file is
Layer F (assembly) for T6 (SECURITY-SPEC §1, §7.5). `T6Statement` is the concrete statement that
replaces the placeholder `Statements.IvcDepthBounded` (proposal C11): layer H's
`ivc_depth_bounded`, quantified over its data, with the circuit's relation Core's
`C.Satisfied #[]` (the extracted witness of T4) and every hypothesis named
(`Accumulator.EnforcesStep` for U5, `Accumulator.InnerKnowledgeError` for S10, and the others of
`Accumulator/Ivc.lean`'s last section). `t6` proves it.

## What it is for
The assembly of the headlines (`Statements.All` does not contain T6; this file is its target).
The other results guard against vacuity (SECURITY-SPEC §8): `sound_core_unsat` says why the
hypothesis U5 must carry the instance length, `t6_hypotheses_hold` shows that the six named
hypotheses hold together, with all errors `0` and a satisfiable circuit, in every setting, and
`t6_joint_instance` adds the setting conditions on one closed instance.

## Where it sits
Imports `Accumulator/Ivc` (which imports Core's relation), layer I's `Witness/ToyGroup` (the toy
group and codec; a light module, no kernel check) and Mathlib's Dirac measure. Imported by
nothing yet. After C11, `Statements.lean` imports `Accumulator/Ivc`, and a file importing both
proves `Statements.IvcDepthBounded` as `t6` (checked on a scratch copy of the C11 text).

## The main declarations
`T6Statement`, `t6`; `instCol_push_zero`, `denote_push_zero`, `cell_push_zero`,
`satisfied_push_zero`, `sound_core_unsat`, `not_ivcCircuitSpec_core`; `pinPoly`, `pinGate`,
`pinCircuit`, `pinCircuit_satisfied_iff`, `collapse_foldStep_oneAcc`, `oneAcc_check`,
`genesisStep`, `genesisStep_stepRel`, `t6_hypotheses_hold`; `copy_toyCodec_laws` (with three
copied byte lemmas), `r_bounds`, `toyVk`, `t6_joint_instance`.

## How to read it
`t6` first (the proof is `ivc_bad_subset` and a union bound, as for `ivc_depth_bounded`), then
the vacuity check, then the instances.

## What it does not do
It proves none of the hypotheses for the deployed circuits (SPEC §1, "Not claimed"). The
instances are toys: a one-state application whose every step is a genesis step, a circuit that
only pins its public inputs, an inner verifier that accepts everything in the closed instance. They do
not exhibit an accepted top proof (`verify` returning `ok` on an IVC instance), which would need
an IVC circuit and a prover. The relation is read with no user challenge (`#[]`): the in-circuit
verifier supports one phase.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Reference Midfall.Security.Accumulator

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## The statement and its proof -/

/-- **T6, depth-bounded recursion, on Core's relation.** The replacement for the placeholder
    `Statements.IvcDepthBounded` (proposal C11).
    * In words: take a measure `μ` on samples, an IVC application, the inner verifier, the
      in-circuit sponge, the deployed key, a circuit `C` with `L` public inputs and its witness
      layout `decode`, and on each sample the instance, proof and extracted assignment of each
      of `d ≥ 1` levels. Suppose the circuit enforces the step (U5), the layout gives previous
      instances of length `L`, the levels are chained by the extracted witnesses, the top level
      has knowledge error `εKS 0` (T4's event), each inner level `j` has knowledge error `εKS j`
      (S10, the recursion heuristic), and each level's fold is bad with probability at most
      `εFold j`. Then the probability that the Reference verifier accepts a top proof and
      accumulator for an instance of `L` words carrying the key's digest, whose state does not
      unroll `d` levels (back to genesis, or to a still-valid inner instance), is at most
      `Σ_{j<d} (εKS j + εFold j)`.
    * Hypotheses: the setting (`IvcEncodingOk`, `G1CodecLaws`, `2^224 ≤ p < 2^256`, the
      conditions of `accumulatorOk_asPublicInput_iff`), `1 ≤ d`, and the six named hypotheses of
      `Accumulator/Ivc.lean`. The probabilities `εKS j`, `εFold j` are data, bounded by
      hypotheses on concrete events.
    * Does not say: that the hypotheses hold for the deployed circuits; that `εKS j` follows
      from T4 below the top (decision S10); that `εFold j` follows from T5 (the sponge runs in
      the circuit).
    * Proof: `t6`. -/
def T6Statement : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p) (F : Features)
    (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (L : ℕ) (decode : Assignment (Fr p) → StepData app G₁ G₂ Gₜ) (d : ℕ)
    (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes)
    (witAt : ℕ → Ω → Assignment (Fr p)) (εKS εFold : ℕ → ENNReal),
    IvcEncodingOk app enc → Midfall.Assumptions.G1CodecLaws E.g1 → 2 ^ 224 ≤ p → p < 2 ^ 256 →
    1 ≤ d →
    EnforcesStep app V sponge F numBits enc E.g1 vk C L decode →
    DecodesLength app enc E.g1 L decode →
    ChainReads app enc E.g1 decode instAt proofAt witAt →
    TopKnowledgeError μ E Hout F params vk C instAt proofAt witAt (εKS 0) →
    InnerKnowledgeError μ V params vk C d instAt proofAt witAt εKS →
    FoldError μ params vk decode d witAt εFold →
    μ (IvcFails app V E Hout F params vk enc d instAt proofAt ∩ {ω | (instAt 0 ω).size = L}) ≤
      ∑ j ∈ Finset.range d, (εKS j + εFold j)

/-- **T6 holds.**
    * In words: `T6Statement`, for every group setting.
    * Proof: 1. a circuit specification in `ivc_bad_subset`'s form, on the witness type
      `Assignment ⊕ StepData`: an assignment counts when the instance has length `L` and `C` is
      satisfied (soundness is U5), a step datum when it is a step (which gives completeness);
      2. `ivc_bad_subset` with the assignments as left witnesses: a failing sample is in some
      level's bad event; 3. on a sample whose top instance has `L` words, every level's instance
      has `L` words (`ChainReads`, `DecodesLength`), so the level's knowledge event is the one
      on `C` alone; 4. the union bound over the levels and the two events of each, as in
      `ivc_depth_bounded`. -/
theorem t6 : T6Statement (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) := by
  intro Ω _ μ app V sponge F numBits enc E Hout params vk C L decode d instAt proofAt witAt εKS
    εFold henc hc hp hp' hd hU hlen hchain hKS0 hKS hFold
  -- Step 1.
  let Sat' : Array (Fr p) → Assignment (Fr p) ⊕ StepData app G₁ G₂ Gₜ → Prop := fun inst w =>
    match w with
    | .inl a => inst.size = L ∧ C.Satisfied #[] inst a
    | .inr s => StepRel app V sponge F numBits enc E.g1 vk inst s
  let dec' : Assignment (Fr p) ⊕ StepData app G₁ G₂ Gₜ → StepData app G₁ G₂ Gₜ := fun w =>
    match w with
    | .inl a => decode a
    | .inr s => s
  let S' : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk
      (Assignment (Fr p) ⊕ StepData app G₁ G₂ Gₜ) Sat' :=
    { decode := dec'
      sound := fun inst w h => by
        rcases w with a | s
        · exact hU inst a h.1 h.2
        · exact h
      complete := fun _ s h => ⟨.inr s, h, rfl⟩ }
  -- Step 2.
  have hsub := ivc_bad_subset app V sponge F numBits enc E Hout params vk S' henc hc hp hp' d hd
    instAt proofAt (fun j ω => .inl (witAt j ω)) (fun j ω => hchain j ω)
  -- Step 3.
  have hsize : ∀ j ω, (instAt 0 ω).size = L → (instAt j ω).size = L := by
    intro j ω h0
    cases j with
    | zero => exact h0
    | succ k => rw [(hchain k ω).1]; exact hlen _
  have hsub' : IvcFails app V E Hout F params vk enc d instAt proofAt ∩
      {ω | (instAt 0 ω).size = L} ⊆
      ⋃ j ∈ Finset.range d,
        ({ω | (if j = 0 then verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok ()
               else V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω)) ∧
             ¬ C.Satisfied #[] (instAt j ω) (witAt j ω)} ∪
         {ω | BadFold params vk (decode (witAt j ω))}) := by
    rintro ω ⟨hf, hs0⟩
    obtain ⟨j, hj, hω⟩ := Set.mem_iUnion₂.1 (hsub hf)
    refine Set.mem_iUnion₂.2 ⟨j, hj, ?_⟩
    rcases hω with ⟨hacc, hnot⟩ | hbad
    · exact Or.inl ⟨hacc, fun hs => hnot ⟨hsize j ω hs0, hs⟩⟩
    · exact Or.inr hbad
  -- Step 4.
  refine (MeasureTheory.measure_mono hsub').trans
    ((MeasureTheory.measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun j hj => ?_))
  have hjd := Finset.mem_range.1 hj
  refine (MeasureTheory.measure_union_le _ _).trans (add_le_add ?_ (hFold j hjd))
  by_cases hj0 : j = 0
  · subst hj0
    simpa [TopKnowledgeError] using hKS0
  · simpa [hj0] using hKS j (Nat.one_le_iff_ne_zero.2 hj0) hjd

/-! ## Why U5 carries the instance length

Core reads the public inputs through `instCol`, which pads them with zeros. So `inst` and
`inst.push 0` are the same to every circuit, while a step (`StepRel.inst_eq`) fixes its instance,
length included. The form of `IvcCircuitSpec.sound` without a length therefore forces the circuit
to be unsatisfiable, and `IvcCircuitSpec` as a whole is false for Core's relation as soon as one
step exists (the `StepRel` example of `Accumulator/Ivc.lean`, or `genesisStep_stepRel` below). -/

/-- Appending `0` to the public inputs does not change any instance column Core reads. -/
theorem instCol_push_zero (inst : Array (Fr p)) : instCol (inst.push 0) = instCol inst := by
  -- Row `inst.size` reads the pushed `0` on one side and the default `0` on the other.
  funext col row
  unfold instCol
  split_ifs
  · rw [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_push]
    split_ifs with h
    · subst h
      simp
    · rfl
  · rfl

/-- Appending `0` to the public inputs does not change the value of any expression on any row.
    Proof: induction on the expression; the instance case is `instCol_push_zero`. -/
theorem denote_push_zero (C : Circuit (Fr p)) (chal inst : Array (Fr p)) (w : Assignment (Fr p))
    (i : ℕ) (e : Expression (Fr p)) :
    C.denote chal (inst.push 0) w i e = C.denote chal inst w i e := by
  -- Every case is the same on both sides once `instCol_push_zero` is rewritten.
  induction e with
  | «instance» q => simp only [Circuit.denote, instCol_push_zero]
  | negated a ih => simp only [Circuit.denote, ih]
  | sum a b iha ihb => simp only [Circuit.denote, iha, ihb]
  | product a b iha ihb => simp only [Circuit.denote, iha, ihb]
  | scaled a s ih => simp only [Circuit.denote, ih]
  | _ => rfl

/-- Appending `0` to the public inputs does not change any cell of the permutation argument. -/
theorem cell_push_zero (C : Circuit (Fr p)) (inst : Array (Fr p)) (w : Assignment (Fr p))
    (c : ℕ × ℕ) : C.cell (inst.push 0) w c = C.cell inst w c := by
  -- The instance branch reads `instCol`.
  simp only [Circuit.cell, instCol_push_zero]

/-- **A satisfied circuit stays satisfied when `0` is appended to the public inputs.**
    Proof: field by field, with `denote_push_zero` and `cell_push_zero`. -/
theorem satisfied_push_zero (C : Circuit (Fr p)) (chal inst : Array (Fr p))
    (w : Assignment (Fr p)) (h : C.Satisfied chal inst w) : C.Satisfied chal (inst.push 0) w := by
  -- The four fields read the instance only through `denote` and `cell`.
  have hd : C.denote chal (inst.push 0) w = C.denote chal inst w :=
    funext fun i => funext fun e => denote_push_zero C chal inst w i e
  have hc : C.cell (inst.push 0) w = C.cell inst w := funext fun c => cell_push_zero C inst w c
  exact
    { gates := fun g hg P hP i hi => by rw [hd]; exact h.gates g hg P hP i hi
      copies := fun c hcell => by rw [hc]; exact h.copies c hcell
      lookup := fun L hL i hi hsel ins hins => by
        rw [hd] at hsel ⊢
        exact h.lookup L hL i hi hsel ins hins
      trash := fun T hT i hi hsel e he => by
        rw [hd] at hsel ⊢
        exact h.trash T hT i hi hsel e he }

/-- **U5 without the length forces an unsatisfiable circuit.**
    * In words: if every assignment satisfying `C` for any instance decodes to a step of that
      instance, then no assignment satisfies `C` for any instance.
    * Why: a satisfying `(inst, w)` gives a satisfying `(inst.push 0, w)`
      (`satisfied_push_zero`); both decode to the same step, whose instance is then both `inst`
      and `inst.push 0`, of different lengths.
    * Consequence: `IvcCircuitSpec` (both directions, every instance) on Core's relation is false
      when a step exists (`not_ivcCircuitSpec_core`), so `T6Statement` takes U5 for instances of
      the deployed length only (`EnforcesStep`). -/
theorem sound_core_unsat (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (decode : Assignment (Fr p) → StepData app G₁ G₂ Gₜ)
    (hsound : ∀ inst w, C.Satisfied #[] inst w →
      StepRel app V sponge F numBits enc codec vk inst (decode w)) :
    ∀ inst w, ¬ C.Satisfied #[] inst w := by
  -- The two instances are both the decoded step's instance; compare their sizes.
  intro inst w h
  have h1 := (hsound _ _ h).inst_eq
  have h2 := (hsound _ _ (satisfied_push_zero C #[] inst w h)).inst_eq
  have := congrArg Array.size (h2.trans h1.symm)
  simp at this

/-- **`IvcCircuitSpec` is false for Core's relation** as soon as some step exists: completeness
    gives a satisfying assignment, which `sound_core_unsat` forbids. -/
theorem not_ivcCircuitSpec_core (app : IvcApp p) (V : InnerVerifier p G₁)
    (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding)
    (codec : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (hex : ∃ (inst : Array (Fr p)) (s : StepData app G₁ G₂ Gₜ),
      StepRel app V sponge F numBits enc codec vk inst s)
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc codec vk (Assignment (Fr p))
      (fun inst w => C.Satisfied #[] inst w)) : False := by
  -- Completeness at the given step, then `sound_core_unsat`.
  obtain ⟨inst, s, hs⟩ := hex
  obtain ⟨w, hw, -⟩ := S.complete inst s hs
  exact sound_core_unsat app V sponge F numBits enc codec vk C S.decode S.sound inst w hw

/-! ## An instance on which every hypothesis holds

The one-state application `unitApp` (every state is a genesis state), its genesis step whose
proof part, previous accumulator and output are all `oneAcc` (the collapsed fold of two
`oneAcc` is `oneAcc` again), and a circuit that only pins its public inputs to that step's
instance `T`. Every level carries `T`, the empty proof and any assignment. Then every hypothesis
of `T6Statement` holds with all errors `0`, for every setting, measure and depth, and the circuit
is satisfied at every level. The setting conditions themselves (`IvcEncodingOk`, `G1CodecLaws`,
`2^224 ≤ p < 2^256`) hold together for `AccumulatorEncoding.new (1 + fmtSize) 7 56` (the
`example` in `Accumulator/Ivc.lean`) and, at the BLS12-381 scalar prime, the toy group and codec
of layer I (`Witness/ToyGroup.lean`, `toyCodec_laws` in `Witness/CoreToy.lean`); that module
imports a kernel check of the gate witness, so it is cited here, not imported. -/

/-- The pinning polynomial: the public input of the row minus the fixed value of the row. -/
def pinPoly : Expression (Fr p) :=
  .sum (Expression.instance { index := none, columnIndex := 1, rotation := .cur })
    (.negated (.fixed { index := none, columnIndex := 0, rotation := .cur }))

/-- The pinning gate: `pinPoly`, no selector. -/
def pinGate : Gate (Fr p) :=
  { name := "pin", constraintNames := #[], polys := #[pinPoly], queriedSelectors := #[],
    queriedCells := #[] }

/-- **The pinning circuit**: the gate `pinGate` on every row, the fixed column holding `T`, and
    `2 ^ T.size` rows, so more rows than `T` has words. No permutation, lookup or trash
    argument. -/
def pinCircuit (T : Array (Fr p)) : Circuit (Fr p) where
  cs := { ConstraintSystem.default with gates := #[pinGate] }
  k := T.size
  ω := 1
  δ := 1
  fixed := fun c i => if c = 0 then T.getD i 0 else 0
  σ := id

omit [Fact (Nat.Prime p)] in
/-- Row `i` rotated by `cur` is row `i`, below `n`. -/
theorem rotRow_cur (C : Circuit (Fr p)) (i : ℕ) (hi : i < C.n) : C.rotRow i .cur = i := by
  -- `(i + 0) mod n = i` for `i < n`.
  unfold Circuit.rotRow
  simp only [Rotation.int, add_zero]
  rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast hi)]
  simp

/-- **The pinning circuit is satisfied exactly by the instances that agree with `T` on its rows.**
    Proof: the one gate at row `i` is `inst[i] - T[i]` (`rotRow_cur`); the other three fields are
    about empty lists. -/
theorem pinCircuit_satisfied_iff (T inst : Array (Fr p)) (w : Assignment (Fr p)) :
    (pinCircuit T).Satisfied #[] inst w ↔ ∀ i < 2 ^ T.size, inst.getD i 0 = T.getD i 0 := by
  -- Strategy: as in the docstring; the gate's value is computed by `simp` after `rotRow_cur`.
  have hval : ∀ i < 2 ^ T.size, (pinCircuit T).denote #[] inst w i pinPoly =
      inst.getD i 0 - T.getD i 0 := by
    intro i hi
    have hr : (pinCircuit T).rotRow i .cur = i := rotRow_cur _ i hi
    simp only [pinPoly, Circuit.denote, hr, instCol]
    simp [pinCircuit, sub_eq_add_neg]
  constructor
  · intro h i hi
    have := h.gates pinGate (by simp [pinCircuit]) pinPoly (by simp [pinGate]) i hi
    rw [hval i hi] at this
    exact sub_eq_zero.1 this
  · intro h
    exact
      { gates := fun g hg P hP i hi => by
          simp only [pinCircuit, List.mem_toArray, List.mem_singleton] at hg
          subst hg
          simp only [pinGate, List.mem_toArray, List.mem_singleton] at hP
          subst hP
          rw [hval i hi, h i hi, sub_self]
        copies := fun c hcell => by
          exfalso
          have := hcell.1
          simp [pinCircuit, ConstraintSystem.default, PermutationArgument.new] at this
        lookup := fun L hL => by simp [pinCircuit, ConstraintSystem.default] at hL
        trash := fun T' hT' => by simp [pinCircuit, ConstraintSystem.default] at hT' }

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)] P in
/-- **The collapsed fold of two `oneAcc` is `oneAcc`**, whatever the weight: both sides become
    one base, the value `1 ^ 1 · 1 ^ t = 1`, with scalar `1` and no fixed-base scalar. -/
theorem collapse_foldStep_oneAcc (t : Fr p) :
    (foldStep (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)) (oneAcc, t)).collapse = oneAcc := by
  -- Compute: the merged bases are `#[1, 1]`, and every multiple of the identity is the identity.
  simp [foldStep, KzgAcc.collapse, AccMsm.collapse, AccMsm.accumulateWithR, oneAcc,
    msmSpecific_eq_prod, gsmul_one_pt]

/-- **`oneAcc` passes the check**, for every parameters and fixed-base map: both sides are the
    identity, so the defect is zero (`check_iff_defect`). -/
theorem oneAcc_check (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁)) :
    (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)).check params fb = .ok true := by
  -- Well sized, no fixed-base name; both sides evaluate to `1`.
  rw [check_iff_defect (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)) params fb ⟨rfl, rfl⟩
    (fun e he => by simp [oneAcc] at he)]
  simp [defect, oneAcc, accMsm_eval_single, gsmul_one, pairingDefect]

/-- The genesis step of `unitApp` with every accumulator `oneAcc`: the proof part and the
    previous accumulator are `oneAcc`, the fold is the Reference's fold of the two with the
    sponge's scalar, and its collapse, the output, is `oneAcc` again. -/
def genesisStep (sponge : Array (Fr p) → Fr p) (F : Features) (numBits : ℕ)
    (enc : AccumulatorEncoding) (codec : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁) :
    StepData (unitApp (p := p)) G₁ G₂ Gₜ :=
  { vkRepr := vk.transcriptRepr, state := (), acc := oneAcc, prevState := (), tw := (),
    prevAcc := oneAcc, prevProof := ByteArray.empty, pa := oneAcc,
    uncollapsed := foldStep oneAcc (oneAcc, foldWeight F numBits
      (sponge ((KzgAcc.asPublicInput enc codec (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)) ++
        KzgAcc.asPublicInput enc codec (oneAcc (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ))).map
          wordFr)) 1) }

/-- **The genesis step is a step of its own instance** `ivcInst unitApp … vk.transcriptRepr ()
    oneAcc`, for every inner verifier, sponge, profile, encoding, codec and key. Proof: as the
    `StepRel` example of `Accumulator/Ivc.lean`, with `collapse_foldStep_oneAcc` for the
    output. -/
theorem genesisStep_stepRel (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (vk : VerifyingKey (Fr p) G₁) :
    StepRel unitApp V sponge F numBits enc codec vk
      (ivcInst unitApp enc codec vk.transcriptRepr () (oneAcc (G₂ := G₂) (Gₜ := Gₜ)))
      (genesisStep (G₂ := G₂) (Gₜ := Gₜ) sponge F numBits enc codec vk) := by
  -- Field by field; the fold is one `foldStep` (`accumulate_cons`).
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl (by simp [genesisStep, oneAcc])⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, Or.inl (by simp [genesisStep, oneAcc])⟩
  · exact ⟨⟨rfl, rfl⟩, fun e he => by simp [genesisStep, oneAcc] at he⟩
  · refine Or.inl ⟨trivial, ?_, ?_⟩ <;>
      simp [genesisStep, oneAcc, accMsm_eval_single, gsmul_one]
  · refine ⟨?_, (collapse_foldStep_oneAcc _).symm⟩
    rw [accumulate_cons]
    rfl

/-- **Every hypothesis of `T6Statement` can hold, together, with all errors `0`.**
    * In words: for every setting (groups, inner verifier, sponge, profile, encoding,
      environment, hash, parameters, key), every measure and every depth, there are a circuit
      `C`, a length `L`, a layout and the levels' data on which U5, the layout, the chain, and
      the three error hypotheses with `εKS = εFold = 0` all hold, and `C` is satisfied, with an
      instance of length `L`, at every level of every sample. So no hypothesis of T6 holds only
      vacuously (SECURITY-SPEC §8, V1 for the hypotheses that T6 adds).
    * The instance: `unitApp`, `genesisStep` as the decoded step of every assignment,
      `pinCircuit T` for `T` its instance, `L = T.size`, every level carrying `T` and the empty
      proof.
    * Proof: U5 is `pinCircuit_satisfied_iff` (an instance of length `L` that agrees with `T` on
      more rows than `T` has is `T`) and `genesisStep_stepRel`; the layout and the chain hold by
      definition; the knowledge events are empty because `C` is satisfied; the fold event is
      empty because `oneAcc` passes (`oneAcc_check`). -/
theorem t6_hypotheses_hold (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p)
    (F : Features) (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ)
    (Hout : Hash) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (d : ℕ) :
    ∃ (C : Circuit (Fr p)) (L : ℕ)
      (decode : Assignment (Fr p) → StepData (unitApp (p := p)) G₁ G₂ Gₜ)
      (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes)
      (witAt : ℕ → Ω → Assignment (Fr p)),
      EnforcesStep unitApp V sponge F numBits enc E.g1 vk C L decode ∧
      DecodesLength unitApp enc E.g1 L decode ∧
      ChainReads unitApp enc E.g1 decode instAt proofAt witAt ∧
      TopKnowledgeError μ E Hout F params vk C instAt proofAt witAt 0 ∧
      InnerKnowledgeError μ V params vk C d instAt proofAt witAt (fun _ => 0) ∧
      FoldError μ params vk decode d witAt (fun _ => 0) ∧
      ∀ j ω, (instAt j ω).size = L ∧ C.Satisfied #[] (instAt j ω) (witAt j ω) := by
  -- Strategy: as in the docstring. `hT` is the circuit's satisfaction at `T`, `hbad` the
  -- absence of a bad fold.
  set T := ivcInst unitApp enc E.g1 vk.transcriptRepr () (oneAcc (G₂ := G₂) (Gₜ := Gₜ)) with hTdef
  set s₀ := genesisStep (G₂ := G₂) (Gₜ := Gₜ) sponge F numBits enc E.g1 vk with hs₀
  let w₀ : Assignment (Fr p) := ⟨fun _ _ => 0⟩
  have hT : ∀ w, (pinCircuit T).Satisfied #[] T w :=
    fun w => (pinCircuit_satisfied_iff T T w).2 fun _ _ => rfl
  have hbad : ¬ BadFold params vk s₀ := fun h => h.2 ⟨oneAcc_check _ _, oneAcc_check _ _⟩
  refine ⟨pinCircuit T, T.size, fun _ => s₀, fun _ _ => T, fun _ _ => ByteArray.empty,
    fun _ _ => w₀, ?_, fun _ => rfl, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_, ?_, fun _ _ => ⟨rfl, hT w₀⟩⟩
  · -- U5: the instance is `T`, and the genesis step is a step of `T`.
    intro inst w hsize hsat
    have hpin := (pinCircuit_satisfied_iff T inst w).1 hsat
    have hinst : inst = T := by
      refine Array.ext hsize fun i h1 h2 => ?_
      have := hpin i (lt_trans h2 Nat.lt_two_pow_self)
      rwa [Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h1,
        Array.getElem?_eq_getElem h2, Option.getD_some, Option.getD_some] at this
    rw [hinst]
    exact genesisStep_stepRel V sponge F numBits enc E.g1 vk
  · -- The top knowledge event is empty.
    refine le_of_eq (MeasureTheory.measure_mono_null ?_ MeasureTheory.measure_empty)
    intro ω h
    exact (h.2 (hT w₀)).elim
  · -- The inner knowledge events are empty.
    intro j _ _
    refine le_of_eq (MeasureTheory.measure_mono_null ?_ MeasureTheory.measure_empty)
    intro ω h
    exact (h.2 (hT w₀)).elim
  · -- The fold events are empty.
    intro j _
    refine le_of_eq (MeasureTheory.measure_mono_null ?_ MeasureTheory.measure_empty)
    intro ω h
    exact (hbad h).elim


/-! ## One closed instance, setting included

The setting conditions of `T6Statement` (`IvcEncodingOk`, `G1CodecLaws`, `2^224 ≤ p < 2^256`)
together with the six named hypotheses, at the BLS12-381 scalar prime `r`, on layer I's toy group
`ToyG r` (`Witness/ToyGroup.lean`: a point is its discrete logarithm, the pairing multiplies
logarithms) with its codec. The codec laws are layer I's `toyCodec_laws`
(`Witness/CoreToy.lean`); that module imports a kernel check of the gate witness, so its four
codec lemmas are copied below (names prefixed `copy_`), proofs unchanged. -/

section Closed

open Midfall.Security.Witness

/-- A big-endian encoding has the width asked for. Copy of layer I's `natToBytesBE_size'`. -/
theorem copy_natToBytesBE_size (n len : ℕ) : (natToBytesBE n len).size = len := by
  -- The low-first emitter writes `len` bytes.
  unfold natToBytesBE
  rw [ByteArray.size]
  simp [Array.length_toList, Midfall.Assumptions.natToBytesLowFirst_size]

/-- Writing back what was read, big-endian, at the width of the string. Copy of layer I's
    `natToBytesBE_bytesToNatBE'`: the little-endian round trip on the reversed string. -/
theorem copy_natToBytesBE_bytesToNatBE (b : Bytes) :
    natToBytesBE (bytesToNatBE b) b.size = b := by
  -- Reverse, apply `natToBytesLE_bytesToNatLE`, reverse back.
  set c : Bytes := ByteArray.mk b.data.toList.reverse.toArray with hc
  have hs : c.size = b.size := by rw [ByteArray.size, ByteArray.size]; simp
  have hv : bytesToNatLE c = bytesToNatBE b := by
    unfold bytesToNatLE
    apply congrArg bytesToNatBE
    apply ByteArray.ext
    simp [hc]
  have h := Midfall.Assumptions.natToBytesLE_bytesToNatLE c
  rw [hv, hs] at h
  apply ByteArray.ext
  show ((natToBytesLE (bytesToNatBE b) b.size).data.toList.reverse).toArray = b.data
  rw [h]
  simp [hc]

variable {q : ℕ} [Fact (Nat.Prime q)]

/-- Reading `n` bytes gives back a point whose encoding is the string. Copy of layer I's
    `toyRead_some`. -/
theorem copy_toyRead_some {n : ℕ} {b : Bytes} {Q : ToyG q} (h : toyRead n b = some Q) :
    natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n = b := by
  -- The accepted branch: the value is below `q` and the width is `n`.
  unfold toyRead at h
  split at h
  · rename_i hb
    cases h
    show natToBytesBE (ZMod.val ((bytesToNatBE b : ℕ) : ZMod q)) n = b
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hb.2, ← hb.1]
    exact copy_natToBytesBE_bytesToNatBE b
  · cases h

/-- Writing then reading `n` bytes gives the point back, when `q ≤ 256 ^ n`. Copy of layer I's
    `toyRead_write`. -/
theorem copy_toyRead_write {n : ℕ} (hn : q ≤ 256 ^ n) (Q : ToyG q) :
    toyRead n (natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n) = some Q := by
  -- The written value is below `256 ^ n`, so it reads back.
  have hval : ZMod.val (Multiplicative.toAdd Q) < q := ZMod.val_lt _
  have hread : bytesToNatBE (natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n) =
      ZMod.val (Multiplicative.toAdd Q) := by
    rw [bytesToNatBE_natToBytesBE, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hval hn)]
  have hsize : (natToBytesBE (ZMod.val (Multiplicative.toAdd Q)) n).size = n :=
    copy_natToBytesBE_size _ _
  rw [toyRead, hread, ite_eq_left_of_eq_true _ _ (eq_true ⟨hsize, hval⟩), ZMod.natCast_zmod_val]
  rfl

/-- **The toy codec is lawful** below the BLS12-381 base modulus. Copy of layer I's
    `toyCodec_laws` (same statement, same proof). -/
theorem copy_toyCodec_laws (hq : q < Midfall.Assumptions.pBase) :
    Midfall.Assumptions.G1CodecLaws (toyCodec (p := q)) := by
  -- The base modulus fits in 48 bytes, so every logarithm does; the frame law writes the
  -- logarithm as the `y` coordinate with `x = 0`.
  have hb : Midfall.Assumptions.pBase < 256 ^ 48 := by
    unfold Midfall.Assumptions.pBase; norm_num
  have h48 : q ≤ 256 ^ 48 := le_of_lt (lt_trans hq hb)
  have hc : q ≤ 256 ^ g1CompressedWidth := h48
  have he : q ≤ 256 ^ g1EipWidth :=
    le_trans h48 (Nat.pow_le_pow_right (by norm_num) (by decide))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun b Q h => copy_toyRead_some (n := g1EipWidth) h
  · exact fun b Q h => copy_toyRead_some (n := g1CompressedWidth) h
  · intro Q
    dsimp only [toyCodec]
    exact copy_toyRead_write he Q
  · intro Q
    dsimp only [toyCodec]
    exact copy_toyRead_write hc Q
  · intro Q hQ
    have h0 : ZMod.val (Multiplicative.toAdd Q) ≠ 0 := fun h => hQ (by
      have := ZMod.natCast_zmod_val (Multiplicative.toAdd Q)
      rw [h, Nat.cast_zero] at this
      exact Multiplicative.toAdd.injective this.symm)
    have hlt : ZMod.val (Multiplicative.toAdd Q) < 256 ^ 48 :=
      Nat.lt_of_lt_of_le (ZMod.val_lt _) h48
    have h1 := natToBytesBE_split 0 (ZMod.val (Multiplicative.toAdd Q)) 48 hlt 80
    have h2 := natToBytesBE_split 0 0 16 (by decide) 64
    have h3 := natToBytesBE_split 0 0 48 (by decide) 16
    rw [Nat.zero_mul, Nat.zero_add] at h1 h2 h3
    refine ⟨0, _, by decide, Nat.lt_trans (ZMod.val_lt _) hq, fun h => h0 h.2, ?_⟩
    dsimp only [toyCodec]
    rw [show g1EipWidth = 48 + 80 from rfl, h1, h2, h3]
  · dsimp only [toyCodec]
    rw [show Multiplicative.toAdd (1 : ToyG q) = 0 from rfl, ZMod.val_zero]
    rfl
  · exact fun Q => copy_natToBytesBE_size _ _
  · exact fun Q => copy_natToBytesBE_size _ _

/-- The BLS12-381 scalar prime lies in the range `accumulatorOk_asPublicInput_iff` needs, and
    below the base modulus (for the toy codec). -/
theorem r_bounds : 2 ^ 224 ≤ Midfall.Assumptions.r ∧ Midfall.Assumptions.r < 2 ^ 256 ∧
    Midfall.Assumptions.r < Midfall.Assumptions.pBase := by
  -- Literals.
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [Midfall.Assumptions.r, Midfall.Assumptions.pBase, BLS12_381.scalarFieldSize] <;>
    norm_num

/-- The toy setting at `r`: the empty-domain key (the T6 hypotheses read only its digest and its
    fixed-base names), the SRS `g2 = s_g2 = [1]`, field constants with the right bit count. -/
def toyVk : VerifyingKey (Fr Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r) :=
  { domain := ⟨1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 1, #[], 1⟩,
    fixedCommitments := #[], permutation := ⟨#[]⟩, cs := ConstraintSystem.default, csDegree := 0,
    transcriptRepr := 0 }

/-- **All hypotheses of `T6Statement` hold together on one closed instance** (SECURITY-SPEC §8,
    V1 for T6's hypotheses).
    * In words: at the BLS12-381 scalar prime `r`, on the toy group with its lawful codec, with
      the generator's encoding `AccumulatorEncoding.new 1 7 56`, an inner verifier that accepts
      every proof (both sides the identity), the zero sponge, the Solidity profile, the toy hash, the empty-domain key,
      one sample (Dirac measure) and two levels, there are a circuit, a length, a layout and the
      levels' data on which the four setting conditions, `1 ≤ d` and the six named hypotheses all
      hold, with all errors `0`; the circuit is satisfied at every level, and the inner verifier
      accepts at every level, so the inner knowledge event is not empty for want of acceptance.
    * Proof: `copy_toyCodec_laws`, `r_bounds`, the `IvcEncodingOk` example's computation, and
      `t6_hypotheses_hold`. -/
theorem t6_joint_instance :
    ∃ (V : InnerVerifier Midfall.Assumptions.r (ToyG Midfall.Assumptions.r))
      (sponge : Array (Fr Midfall.Assumptions.r) → Fr Midfall.Assumptions.r) (F : Features)
      (numBits : ℕ) (enc : AccumulatorEncoding)
      (E : VerifierEnv Midfall.Assumptions.r (ToyG Midfall.Assumptions.r)
        (ToyG Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r)) (Hout : Hash)
      (params : ParamsVerifierKZG (ToyG Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r))
      (vk : VerifyingKey (Fr Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r))
      (C : Circuit (Fr Midfall.Assumptions.r)) (L : ℕ)
      (decode : Assignment (Fr Midfall.Assumptions.r) →
        StepData (unitApp (p := Midfall.Assumptions.r)) (ToyG Midfall.Assumptions.r)
          (ToyG Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r))
      (instAt : ℕ → Unit → Array (Fr Midfall.Assumptions.r)) (proofAt : ℕ → Unit → Bytes)
      (witAt : ℕ → Unit → Assignment (Fr Midfall.Assumptions.r)),
      IvcEncodingOk (unitApp (p := Midfall.Assumptions.r)) enc ∧
      Midfall.Assumptions.G1CodecLaws E.g1 ∧
      2 ^ 224 ≤ Midfall.Assumptions.r ∧ Midfall.Assumptions.r < 2 ^ 256 ∧ 1 ≤ 2 ∧
      EnforcesStep unitApp V sponge F numBits enc E.g1 vk C L decode ∧
      DecodesLength unitApp enc E.g1 L decode ∧
      ChainReads unitApp enc E.g1 decode instAt proofAt witAt ∧
      TopKnowledgeError (MeasureTheory.Measure.dirac ()) E Hout F params vk C instAt proofAt
        witAt 0 ∧
      InnerKnowledgeError (MeasureTheory.Measure.dirac ()) V params vk C 2 instAt proofAt witAt
        (fun _ => 0) ∧
      FoldError (MeasureTheory.Measure.dirac ()) params vk decode 2 witAt (fun _ => 0) ∧
      (∀ j ω, (instAt j ω).size = L ∧ C.Satisfied #[] (instAt j ω) (witAt j ω)) ∧
      ∀ j ω, V.AcceptsProof (Gₜ := ToyG Midfall.Assumptions.r) params vk (instAt j ω)
        (proofAt j ω) := by
  -- Strategy: fix the setting, then take the rest from `t6_hypotheses_hold`; the inner verifier
  -- returns the identity on both sides, which passes Rust's pairing equation.
  obtain ⟨hr1, hr2, hr3⟩ := r_bounds
  let E : VerifierEnv Midfall.Assumptions.r (ToyG Midfall.Assumptions.r)
      (ToyG Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r) :=
    toyEnv { numBits := 255, s := 32, rootOfUnity := 1, zeta := 1 } 1
  let V : InnerVerifier Midfall.Assumptions.r (ToyG Midfall.Assumptions.r) :=
    ⟨fun _ _ _ => some (1, 1)⟩
  let params : ParamsVerifierKZG (ToyG Midfall.Assumptions.r) (ToyG Midfall.Assumptions.r) :=
    ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd 1)
  obtain ⟨C, L, decode, instAt, proofAt, witAt, h1, h2, h3, h4, h5, h6, h7⟩ :=
    t6_hypotheses_hold V (fun _ => 0) Features.solidity 255 (AccumulatorEncoding.new 1 7 56) E
      toyHash params toyVk (MeasureTheory.Measure.dirac ()) 2
  exact ⟨V, fun _ => 0, Features.solidity, 255, AccumulatorEncoding.new 1 7 56, E, toyHash, params,
    toyVk, C, L, decode, instAt, proofAt, witAt, ⟨rfl, rfl, rfl⟩, copy_toyCodec_laws hr3, hr1, hr2,
    by norm_num, h1, h2, h3, h4, h5, h6, h7, fun _ _ => ⟨1, 1, rfl, by simp [rustPairingCheck]⟩⟩

end Closed

end Midfall.Security.Assembly
