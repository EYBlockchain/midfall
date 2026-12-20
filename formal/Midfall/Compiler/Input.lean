import Midfall.Compiler.CheckedGenerator
import Mathlib.GroupTheory.OrderOfElement

/-!
Finite checks for the V3 key, domain and supported compilation profile.
All checks observe the actual key. No list of sample commitments or
supplied witness of key well-formedness is used.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Checking two powers suffices for the order of a dyadic domain. -/
def rootCheck (x : Fr p) (k : Nat) : Bool :=
  decide (x ^ (2 ^ k : Nat) = 1) &&
    match k with
    | 0 => true
    | j + 1 => decide (x ^ (2 ^ j : Nat) ≠ 1)

theorem rootCheck_iff (x : Fr p) (k : Nat) :
    rootCheck x k = true ↔ orderExactly x (2 ^ k) := by
  cases k with
  | zero =>
    simp [rootCheck, orderExactly]
    omega
  | succ j =>
    simp only [rootCheck, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h, hn⟩
      have exactOrder := orderOf_eq_prime_pow (x := x) (n := j) (p := 2) hn h
      refine ⟨by positivity, h, fun m hpos hlt he => ?_⟩
      have hle := orderOf_le_of_pow_eq_one hpos he
      rw [exactOrder] at hle
      exact Nat.not_le.mpr hlt hle
    · intro h
      exact ⟨h.pow_eq_one, h.pow_ne_one (by positivity)
        (by
          rw [pow_succ]
          have : 0 < 2 ^ j := by positivity
          omega)⟩

def pointCheck (b : Bytes) : Bool :=
  match g1Of? b with
  | some pt => g1PointMsmValid pt
  | none => false

theorem pointCheck_iff (b : Bytes) :
    pointCheck b = true ↔ Midfall.LoweringV2.ptReadable b := by
  unfold pointCheck Midfall.LoweringV2.ptReadable
  cases g1Of? b <;> simp

private def degreeCheck (d : Except Fault Nat) (n : Nat) : Bool :=
  match d with
  | .ok m => m == n
  | .error _ => false

private theorem degreeCheck_iff (d : Except Fault Nat) (n : Nat) :
    degreeCheck d n = true ↔ d = .ok n := by
  cases d <;> simp [degreeCheck]

/-- All fields of the present `VerifyingKey.WellFormed`, including advice
    order and chunk positivity. Structural equality of a few counts alone
    would not imply safe reads of this key. -/
def keyCheck (v : VerifyingKey (Fr p) G₁) : Bool :=
  degreeCheck v.cs.degree v.csDegree &&
  decide (3 ≤ v.csDegree) &&
  decide (v.domain.n = 2 ^ v.domain.k ∧ v.domain.quotientPolyDegree = v.csDegree - 1) &&
  decide (v.permutation.commitments.size = v.cs.permutation.columns.size) &&
  decide (v.fixedCommitments.size = v.cs.numFixedColumns) &&
  decide (v.cs.numChallenges = 0) &&
  decide (v.cs.adviceColumnPhase.size = v.cs.numAdviceColumns) &&
  decide (v.cs.challengePhase.size = v.cs.numChallenges) &&
  v.cs.lookups.toList.all (fun l =>
    match l.nbParallelLookupsPerChunk v.csDegree with
    | .ok nb => decide (0 < nb)
    | .error _ => false) &&
  decide (v.cs.numSimpleSelectors ≤ v.cs.numFixedColumns) &&
  decide (v.cs.fixedQueries.size ≤ v.cs.numFixedColumns) &&
  decide (v.cs.numSimpleSelectors ≤ (v.cs.fixedQueries.toList.filter
    (fun q => v.cs.hasSimpleSelectorCol q.1.index)).length) &&
  v.cs.instanceQueries.toList.all (fun q => decide (q.2.int = 0)) &&
  v.cs.instanceQueries.toList.all (fun q => decide (q.1.index < v.cs.numInstanceColumns)) &&
  decide (v.cs.phases.flatMap (fun ph =>
    (List.range v.cs.numAdviceColumns).filterMap fun i =>
      if (v.cs.adviceColumnPhase[i]?.map (fun q => q.val)) == some ph.val
      then some i else none) = List.range v.cs.numAdviceColumns)

omit [Fact (Nat.Prime p)] [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
theorem keyCheck_iff (v : VerifyingKey (Fr p) G₁) :
    keyCheck v = true ↔ v.WellFormed Features.solidity := by
  simp only [keyCheck, Bool.and_eq_true, degreeCheck_iff, decide_eq_true_eq,
    List.all_eq_true, and_assoc]
  constructor
  · rintro ⟨d, c, n, q, perm, fixed, one, a, ch, l, b, f, s, r, i, o⟩
    exact ⟨d, c, ⟨n, q⟩, perm, fixed, one, rfl, a, ch, l, b, f, s, r, i, o⟩
  · rintro ⟨d, c, ⟨n, q⟩, perm, fixed, one, _, a, ch, l, b, f, s, r, i, o⟩
    exact ⟨d, c, n, q, perm, fixed, one, a, ch, l, b, f, s, r, i, o⟩

/-- Static shape and point checks with bounded exponents before checking
    the domain or invoking the generator. -/
def profileCheck (gi : GenInput p G₁ G₂ Gₜ) : Bool :=
  decide (gi.vk.domain.k < 64) &&
  decide (gi.cfg.numInstances < 2 ^ 64) &&
  decide (p = frModulusConstant) &&
  decide (gi.vk.cs.numAdviceColumns ≠ 0) &&
  decide (gi.vk.cs.numInstanceColumns = 2 ∧ gi.cfg.numCommittedInstances = 1) &&
  decide (gi.flags.trace = false ∧ gi.flags.gasCheckpoints = false) &&
  gi.cfg.accumulator.isNone &&
  decide (gi.flags.externalQuotient = false) &&
  gi.flags.expectedQuotient.isNone &&
  gi.flags.separate &&
  keyCheck gi.vk &&
  (gi.vk.fixedCommitments.toList ++ gi.vk.permutation.commitments.toList).all
    (fun C => pointCheck (gi.E.g1.toEip C))

structure Shape (gi : GenInput p G₁ G₂ Gₜ) : Prop where
  k : gi.vk.domain.k < 64
  count : gi.cfg.numInstances < 2 ^ 64
  modulus : p = frModulusConstant
  advice : gi.vk.cs.numAdviceColumns ≠ 0
  instShape : gi.vk.cs.numInstanceColumns = 2 ∧ gi.cfg.numCommittedInstances = 1
  production : gi.flags.trace = false ∧ gi.flags.gasCheckpoints = false
  noAcc : gi.cfg.accumulator = none
  embedded : gi.flags.externalQuotient = false ∧ gi.flags.expectedQuotient = none
  separate : gi.flags.separate = true
  wf : gi.vk.WellFormed Features.solidity
  points : ∀ C ∈ gi.vk.fixedCommitments.toList ++ gi.vk.permutation.commitments.toList,
    Midfall.LoweringV2.ptReadable (gi.E.g1.toEip C)

theorem profileCheck_iff (gi : GenInput p G₁ G₂ Gₜ) : profileCheck gi = true ↔ Shape gi := by
  simp only [profileCheck, Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none,
    keyCheck_iff, List.all_eq_true, pointCheck_iff, and_assoc]
  constructor
  · rintro ⟨k, n, m, a, i, c, t, g, z, e, q, s, w, pts⟩
    exact ⟨k, n, m, a, ⟨i, c⟩, ⟨t, g⟩, z, ⟨e, q⟩, s, w, pts⟩
  · rintro ⟨k, n, m, a, ⟨i, c⟩, ⟨t, g⟩, z, ⟨e, q⟩, s, w, pts⟩
    exact ⟨k, n, m, a, i, c, t, g, z, e, q, s, w, pts⟩

#assert_axioms rootCheck_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms pointCheck_iff [propext, Quot.sound] native []
#assert_axioms keyCheck_iff [propext, Quot.sound] native []
#assert_axioms profileCheck_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator
