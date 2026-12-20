import Midfall.Compiler.Production.Shared
import Midfall.Compiler.Compact.Test

/-! Exact truncation in the monomial basis. Lagrange bases for different
domains generally cannot be compared by taking a prefix. Evaluate each
monomial at each domain's own roots, then compare the retained powers.
The exhaustive checker is independent of the shared verifier check. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance downsizeG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance downsizeG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open DeciderRequest (Model)
variable {leaf outer : Model} {x y : Ceremony.Input} {p : PairingProduct}

/-- Commitment to X^i, computed from the public Lagrange basis. -/
def power (x : Ceremony.Input) (i : Nat) : G₁z :=
  (Compact.summarize x.basis (x.key.domain.getOmega ^ i)).tauSum

/-- List of group elements used by a monomial-basis prover. -/
def monomials (gi : Model) : List G₁z :=
  (List.range gi.vk.domain.n).map fun i =>
    srsTauCommitment gi.srs.gLagrange (gi.vk.domain.getOmega ^ i)

def Downsize (leaf outer : Model) : Prop :=
  Shared leaf outer ∧ monomials leaf = (monomials outer).take leaf.vk.domain.n

/-- Exact comparison of all retained elements. This simple implementation
takes time proportional to the product of the two basis lengths. -/
def checkDownsize (x y : Ceremony.Input) : Bool :=
  aligned (header x) (header y) &&
    (List.range x.basis.length).all (fun i => decide (power x i = power y i))

theorem power_eq (x : Ceremony.Input) (i : Nat) :
    power x i = srsTauCommitment x.basis (x.key.domain.getOmega ^ i) :=
  (Compact.summarize_ok _ _).tau.symm

theorem monomial_weights (ω : Fr r) (n i : Nat) :
    omegaPowers (ω^i) n = (List.range n).map (fun j => (ω^j)^i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Compact.omega_succ,ih,List.range_succ,List.map_append,pow_right_comm]
    rfl

theorem power_lagrange (x : Ceremony.Input) (i : Nat) :
    power x i =
      (((List.range x.basis.length).map fun j => (x.key.domain.getOmega ^ j)^i).zip x.basis).foldl
        (fun acc (s,g) => acc * gsmul s g) 1 := by
  rw [power_eq]
  unfold srsTauCommitment
  rw [monomial_weights]

theorem power_one (x : Ceremony.Input) :
    power x 1 = srsTauCommitment x.basis x.key.domain.getOmega := by
  rw [power_eq,pow_one]

theorem power_model (l : Setup leaf x) (i : Nat) :
    srsTauCommitment leaf.srs.gLagrange (leaf.vk.domain.getOmega ^ i) = power x i := by
  rw [l.basis,l.key,power_eq]

theorem monomials_eq (l : Setup leaf x) :
    monomials leaf = (List.range leaf.vk.domain.n).map (power x) :=
  List.map_congr_left fun i _ => power_model l i

theorem downsize_iff (l : Setup leaf x) (o : Setup outer y) :
    Downsize leaf outer ↔ Shared leaf outer ∧
      ∀ i < x.basis.length, power x i = power y i := by
  unfold Downsize
  apply and_congr_right
  intro h
  rw [monomials_eq l,monomials_eq o,←List.map_take,List.take_range,
    min_eq_left h.domainLE,List.map_eq_map_iff,←h.leafBasis,l.basis]
  simp only [List.mem_range]

theorem checkDownsize_iff (l : Setup leaf x) (o : Setup outer y)
    (cl : Release.Coherent leaf) (co : Release.Coherent outer) :
    checkDownsize x y = true ↔ Downsize leaf outer := by
  rw [checkDownsize,downsize_iff l o,Bool.and_eq_true,List.all_eq_true]
  simp only [List.mem_range,decide_eq_true_eq]
  exact and_congr ⟨shared l o cl co,fun h => h.checked l o⟩ Iff.rfl

theorem retained_mismatch {i : Nat} (hi : i < x.basis.length) (hne : power x i ≠ power y i) :
    checkDownsize x y = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have all := (Bool.and_eq_true_iff.mp h).2
  exact hne (of_decide_eq_true ((List.all_eq_true.mp all) i (List.mem_range.mpr hi)))

/-- Compact specialization for the disposable public setup, with an
actual basis at each size. No hash comparison or missing list tail. -/
theorem test_power {k : Nat} (hx : x.basis = Compact.testBasis g1zGen k) (i : Nat) :
    power x i = g1zGen := by
  rw [power_eq,hx]
  exact (Compact.test_matches _ _ _).tau

theorem test_downsize {k m : Nat} (l : Setup leaf x) (o : Setup outer y)
    (h : Shared leaf outer) (hx : x.basis = Compact.testBasis g1zGen k)
    (hy : y.basis = Compact.testBasis g1zGen m) : Downsize leaf outer :=
  (downsize_iff l o).mpr ⟨h,fun i _ => (test_power hx i).trans (test_power hy i).symm⟩

#assert_axioms power_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms monomial_weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_lagrange [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms monomials_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms downsize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkDownsize_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms retained_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_power [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_downsize [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

