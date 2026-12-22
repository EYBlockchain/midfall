import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.Entry.Names

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Accumulator: the accumulator against the Reference

## Purpose
The public inputs of a proof may carry the pairing check of an earlier proof, an *accumulator*. The
contract reads it first (`accT`: two points, or a rejection); the Reference reads it as Rust's data
structure (`readAcc`: for each side a base, a scalar and scalars for named bases) and evaluates it
only when it checks it (`KzgAcc.check`). This file proves that the two agree: they read in the same
cases, the contract's two points are the values of the two sides, and Rust's check of what was read
is its pairing equation on these points. Layer: algebra (SPEC §10), part 2, group V3 of
docs/STAGES.md.

## Main definitions
None.

## Main statements
* `accT_none`: without an accumulator the stage does nothing (field `acc_none` of `Agrees`,
  `Stages/Compare.lean`).
* `Entry.tail_eq`: the product over the tail is the same for the contract's list of bases and for
  the Reference's named bases.
* `accT_some`: **the check passes exactly when Rust reads an accumulator, with the same two points**
  (field `acc_some`), with or without a tail.
* `accT_check`: **Rust's check of what was read is its pairing equation** (field `acc_check`).

## Proof strategy
Both readings use the same readers of a point and of a side (`accPoint`, `accSideA`), so only the
condition on the number of public inputs and the values are left. The condition is the planner's
check `AccSupported`. The value of a side is the product of the multiples of its bases
(`accMsm_eval_single`, `msmSpecific_eq_prod`). For the tail, the Reference looks every base up by
its name in the table `selfVkFixedBases`, which is the plan's list (`Entry/Names.lean`), so the
`j`-th scalar meets the same base on both sides, with one difference: the contract multiplies the
generator by minus the scalar, the Reference minus the generator by the scalar (`Entry.gsmul_neg`).

## Assumptions
None.

## Not covered
The code of the check: `acc_refines` (`Stages/Accumulator/Refines.lean`). It is for a plan without a
tail only (`Plan.build` refuses the others, `Generated.tail`); the statements here hold for both.

## References
`Midfall/Reference/AccumulatorVerdict.lean`; Rust `circuits/src/verifier/msm.rs:139-161`,
`circuits/src/verifier/accumulator.rs:139-149`; SPEC §2.3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan QuotientSizes)

namespace Entry

section Group
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-- Minus a scalar times a point is the scalar times the inverse of the point. -/
theorem gsmul_neg (s : Fr r) (Q : G) : gsmul (-s) Q = gsmul s Q⁻¹ := by
  show Additive.toMul ((-s) • Additive.ofMul Q) = Additive.toMul (s • Additive.ofMul Q⁻¹)
  rw [neg_smul, ofMul_inv, smul_neg]

end Group

/-! ### The tail -/

section Tail
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {p : Plan} {vk : VerifyingKey (Fr r) G₁}

/-- The number of the Reference's fixed bases: one for the generator, one for each commitment. -/
theorem names_size (vk : VerifyingKey (Fr r) G₁) : (selfVkFixedBaseNames (P := P) vk).size =
    1 + vk.fixedCommitments.size + vk.permutation.commitments.size := by
  unfold selfVkFixedBaseNames
  rw [Array.size_map, ← Array.length_toList, selfVkFixedBases_toList]
  simp only [named, List.length_append, List.length_map, textOrder_length, List.length_singleton]

/-- **The plan's list of bases is the Reference's table**, when there is a tail: the entry with the
    sign of its scalar moved to the base. -/
theorem tailBases_eq (ht : p.accTail ≠ 0) (hf : p.protocol.fixedColumns = vk.fixedCommitments.size)
    (hs : p.protocol.permColumns = vk.permutation.commitments.size) :
    (accTailBasesT P.g₁ p vk).map (fun b => if b.1 then b.2⁻¹ else b.2) =
      (selfVkFixedBases (P := P) vk).toList.map Prod.snd := by
  unfold accTailBasesT
  rw [ite_eq_right ht, selfVkFixedBases_toList, hf, hs]
  simp only [named, List.map_append, List.map_map, List.map_cons, List.map_nil,
    Function.comp_def, ite_true, Bool.false_eq_true, ite_false]

/-- **The product over the tail.**

    In words: let the plan have a tail. Then the product of the plan's bases with the scalars
    `f 0, f 1, …`, the first one negated, is the product of the Reference's bases, looked up by
    their names, with the same scalars. -/
theorem tail_eq (ht : p.accTail ≠ 0) (hf : p.protocol.fixedColumns = vk.fixedCommitments.size)
    (hs : p.protocol.permColumns = vk.permutation.commitments.size) (f : ℕ → Fr r) :
    ((accTailBasesT P.g₁ p vk).zipIdx.map fun b =>
        gsmul (if b.1.1 then -f b.2 else f b.2) b.1.2).prod =
      (((selfVkFixedBaseNames (P := P) vk).toList.zip
          ((List.range (selfVkFixedBaseNames (P := P) vk).size).map f)).map fun nt =>
        gsmul nt.2 (AccMsm.lookupFixedBase (selfVkFixedBases (P := P) vk) nt.1)).prod := by
  have hB := tailBases_eq (P := P) ht hf hs
  have hsort := (selfVkFixedBases_sorted (P := P) vk).1
  unfold selfVkFixedBaseNames
  rw [Array.toList_map, Array.size_map, ← Array.length_toList]
  generalize hT : selfVkFixedBases (P := P) vk = T at hB hsort ⊢
  generalize accTailBasesT P.g₁ p vk = B at hB ⊢
  have hlen : B.length = T.toList.length := by simpa using congrArg List.length hB
  congr 1
  refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
  have hiB : i < B.length := by simpa using h1
  have hiT : i < T.toList.length := hlen ▸ hiB
  have hi : (if B[i].1 then B[i].2⁻¹ else B[i].2) = T.toList[i].2 := by
    have := List.getElem_of_eq hB (i := i) (by simpa using hiB)
    simpa only [List.getElem_map] using this
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, List.getElem_range,
    Nat.zero_add]
  rw [lookup_of_mem T hsort (List.getElem_mem hiT), ← hi]
  cases B[i].1
  · rfl
  · exact gsmul_neg _ _

end Tail

end Entry

open Entry

/-! ### The comparison -/

section V3
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {I : GenInput} {z : QuotientSizes} {p : Plan} {vk : VerifyingKey (Fr r) G₁}

/-- **Without an accumulator the check does nothing** (the field `acc_none` of `Agrees`). -/
theorem accT_none (hp : Plan.of I z = .ok p) (g1 : G1Codec G₁)
    (h : I.config.accumulator = none) (inst : Array (Fr r)) :
    accT g1 P.g₁ p vk inst = some none := by
  unfold accT
  rw [(checked_of_plan hp).input, h]

/-- **The two readings of a point pair** are the same, with the same two points. -/
theorem Entry.accT_pair (E : VerifierEnv r G₁ G₂ Gₜ) (enc : AccumulatorEncoding)
    (h : p.input.config.accumulator = some enc) (hk : enc.kind = .pointPair)
    (inst : Array (Fr r)) (hs : enc.offset + 8 = inst.size) :
    accT E.g1 P.g₁ p vk inst = (readAcc (P := P) E.g1 vk enc inst).map fun a =>
      some (a.lhs.eval (selfVkFixedBases (P := P) vk),
        a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
  unfold accT readAcc readAccB
  rw [h]
  simp only [hk]
  rw [ite_eq_left hs]
  simp only [Nat.add_assoc, Nat.reduceAdd]
  split
  · next L R hL hR =>
      rw [hL, hR]
      simp only
      rw [Option.map_some, (pointPairAcc_eval L R _).1, (pointPairAcc_eval L R _).2]
  · next hno =>
      split
      · next L R hL hR => exact (hno L R hL hR).elim
      · rfl

/-- **The two readings of points with scalars** are the same, with the same two points: without a
    tail, and with one. -/
theorem Entry.accT_scalar (E : VerifierEnv r G₁ G₂ Gₜ) (enc : AccumulatorEncoding)
    (h : p.input.config.accumulator = some enc) (hk : enc.kind = .pointAndScalar)
    (hf : p.protocol.fixedColumns = vk.fixedCommitments.size)
    (hs : p.protocol.permColumns = vk.permutation.commitments.size) (inst : Array (Fr r))
    (hn : inst.size = p.ni)
    (hT : p.ni = enc.offset + 12 ∨ p.ni = enc.offset + 12 +
      (1 + vk.fixedCommitments.size + vk.permutation.commitments.size)) :
    accT E.g1 P.g₁ p vk inst = (readAcc (P := P) E.g1 vk enc inst).map fun a =>
      some (a.lhs.eval (selfVkFixedBases (P := P) vk),
        a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
  have hz : p.accTail = p.ni - (enc.offset + 12) := by
    unfold Plan.accTail
    rw [h]
    simp only [hk, accPayloadWords]
  unfold accT readAcc readAccA
  rw [h]
  simp only [hk]
  rw [ite_eq_left (by rw [names_size, hn]; omega)]
  split
  · next PL sL PR sR hL hR =>
      rw [hL, hR]
      simp only
      rw [Option.map_some, accMsm_eval_single, accMsm_eval_single, msmSpecific_eq_prod]
      simp only [List.map_nil, List.prod_nil, mul_one, List.zip_cons_cons, List.map_cons,
        List.prod_cons, List.zip_map', List.map_map, Function.comp_def]
      congr 4
      rcases hT with hT | hT
      · have h0 : inst.size - (enc.offset + 12) = 0 := by omega
        have h1 : accTailBasesT P.g₁ p vk = [] := by
          unfold accTailBasesT; exact ite_eq_left (by omega)
        rw [h0, h1]
        simp
      · have h0 : inst.size - (enc.offset + 12) = (selfVkFixedBaseNames (P := P) vk).size := by
          rw [names_size]; omega
        rw [h0]
        exact tail_eq (P := P) (vk := vk) (by omega) hf hs
          fun j => inst.getD (enc.offset + 12 + j) 0
  · next hno =>
      split
      · next PL sL PR sR hL hR => exact (hno PL sL PR sR hL hR).elim
      · rfl

/-- **The check passes exactly when Rust reads an accumulator** (the field `acc_some` of `Agrees`).

    In words: let the planner accept the key, with the accumulator encoding `enc`. On `ni` public
    inputs, `accT` has the value `o` exactly when `readAcc` reads an accumulator `a`, and then `o`
    is the two points to which the sides of `a` evaluate, with the bases of the key's own
    commitments.

    It covers the tail too, although `Plan.build` refuses it at present: `accT` negates the first
    tail scalar and uses the generator, the Reference uses the base `-G`; the other bases are in the
    order of their names as texts on both sides.

    `hp` is needed for the number of inputs: `accT` does not test it, `readAcc` does. -/
theorem accT_some (hp : Plan.of I z = .ok p) (E : VerifierEnv r G₁ G₂ Gₜ)
    (hvk : I.vk = vk.mapG E.g1.toEip) (enc : AccumulatorEncoding)
    (h : I.config.accumulator = some enc) (inst : Array (Fr r)) (o : Option (G₁ × G₁))
    (hn : inst.size = I.ni) :
    accT E.g1 P.g₁ p vk inst = some o ↔
      ∃ a : KzgAcc (Fr r) G₁ G₂ Gₜ, readAcc E.g1 vk enc inst = some a ∧
        o = some (a.lhs.eval (selfVkFixedBases (P := P) vk),
          a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
  have hc := checked_of_plan hp
  obtain ⟨-, -, -, ha⟩ := hc.accumulator enc h
  have h' : p.input.config.accumulator = some enc := by rw [hc.input]; exact h
  have hni : p.ni = I.ni := by
    show p.input.config.numInstances = I.config.numInstances
    rw [hc.input]
  have e1 : I.vk.fixedCommitments.size = vk.fixedCommitments.size := by
    rw [hvk]; exact Array.size_map ..
  have e2 : I.vk.permutation.commitments.size = vk.permutation.commitments.size := by
    rw [hvk]; exact Array.size_map ..
  have hf : p.protocol.fixedColumns = vk.fixedCommitments.size := by
    rw [hc.protocol, ← e1]
    exact hc.key.fixed.symm
  have hs : p.protocol.permColumns = vk.permutation.commitments.size := by
    rw [hc.protocol, ← e2]
    exact hc.counts.2.1.symm
  have key : accT E.g1 P.g₁ p vk inst = (readAcc (P := P) E.g1 vk enc inst).map fun a =>
      some (a.lhs.eval (selfVkFixedBases (P := P) vk),
        a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
    cases hk : enc.kind with
    | pointPair =>
        rw [hk] at ha
        exact accT_pair E enc h' hk inst (ha.trans hn.symm)
    | pointAndScalar =>
        rw [hk, e1, e2, ← hni] at ha
        exact accT_scalar E enc h' hk hf hs inst (hn.trans hni.symm) ha
  rw [key, Option.map_eq_some_iff]
  exact exists_congr fun a => and_congr_right fun _ => eq_comm

/-- **Rust's check of what was read is its pairing equation** (the field `acc_check` of `Agrees`).

    In words: on an accumulator read from the public inputs, `Accumulator::check` does not panic: a
    side has one base and one scalar, and every name of the tail is a name of the table. So its
    result is `true` exactly when the pairing equation holds on the two evaluated points. It needs
    no plan. -/
theorem accT_check (E : VerifierEnv r G₁ G₂ Gₜ) (enc : AccumulatorEncoding)
    (params : ParamsVerifierKZG G₁ G₂) (inst : Array (Fr r)) (a : KzgAcc (Fr r) G₁ G₂ Gₜ)
    (h : readAcc E.g1 vk enc inst = some a) :
    KzgAcc.check a params (selfVkFixedBases (P := P) vk) = .ok true ↔
      rustPairingCheck params (a.lhs.eval (selfVkFixedBases (P := P) vk))
        (a.rhs.eval (selfVkFixedBases (P := P) vk)) := by
  rw [kzgAcc_check_iff]
  suffices hs : a.lhs.evalChecked (selfVkFixedBases (P := P) vk) =
        .ok (a.lhs.eval (selfVkFixedBases (P := P) vk)) ∧
      a.rhs.evalChecked (selfVkFixedBases (P := P) vk) =
        .ok (a.rhs.eval (selfVkFixedBases (P := P) vk)) from
    ⟨fun h => h.2.2, fun h => ⟨hs.1, hs.2, h⟩⟩
  unfold readAcc at h
  cases hk : enc.kind with
  | pointPair =>
      simp only [hk] at h
      unfold readAccB at h
      split at h
      · split at h
        · cases h; exact pointPairAcc_evalChecked _ _ _
        · cases h
      · cases h
  | pointAndScalar =>
      simp only [hk] at h
      obtain ⟨-, PL, PR, -, -, rfl⟩ := (readAccA_eq_some_iff _ _ _ _ _).mp h
      exact ⟨AccMsm.evalChecked_of (fun e he => absurd he (List.not_mem_nil)) rfl,
        AccMsm.evalChecked_of
          (fun e he => findIdx_isSome_of_mem _ _ (List.of_mem_zip he).1) rfl⟩

end V3

end Midfall.Proofs.Algebra.Stages
