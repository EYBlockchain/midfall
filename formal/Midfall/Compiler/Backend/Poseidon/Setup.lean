import Midfall.Compiler.Backend.Poseidon.Input
import Midfall.Compiler.Coverage.Setup
import Midfall.Compiler.WidenedWitness.PoseidonProfile

/-!
Check the two public setup equations independently of compilation.
Both the group sum and the actual ordered commitment to X are computed
through the certified Lagrange coefficients of the entire test basis.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1setupModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1setupModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

local instance f1setupPrime : PrimeOrderWith G₁z r := primeOrderZ

def powers := (List.range domain.n).map lagrangeAt


section

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (g : G)

private theorem sum_eq (xs : List (Fr r)) (b : Fr r) :
    (xs.map fun x => gsmul x g).foldl (· * ·) (gsmul b g) =
      gsmul (xs.foldl (· + ·) b) g := by
  induction xs generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.foldl_cons,← gsmul_add]
    exact ih _

private theorem weighted_eq (ws xs : List (Fr r)) (b : Fr r) :
    (ws.zip (xs.map fun x => gsmul x g)).foldl
      (fun z (w,p) => z * gsmul w p) (gsmul b g) =
      gsmul ((ws.zip xs).foldl (fun z (w,x) => z + w*x) b) g := by
  induction xs generalizing b ws with
  | nil => cases ws <;> rfl
  | cons x xs ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      simp only [List.map_cons,List.zip_cons_cons,List.foldl_cons,← gsmul_mul_gsmul,← gsmul_add]
      exact ih _ _


theorem setup_laws (xs : List G) (ω : Fr r)
    (h : xs = (List.range domain.n).map (fun i => gsmul (lagrangeAt i) g))
    (hs : powers.foldl (· + ·) 0 = 1)
    (hw : ((omegaPowers ω powers.length).zip powers).foldl
      (fun z (w,x) => z + w*x) 0 = trapdoor) :
    xs.foldl (· * ·) 1 = g ∧ srsTauCommitment xs ω = gsmul trapdoor g := by
  have hp : xs = powers.map (fun x => gsmul x g) := by
    rw [h,powers,List.map_map]
    rfl
  constructor
  · rw [hp,← gsmul_zero (p := r) g,sum_eq,hs,gsmul_one]
  · rw [hp,srsTauCommitment,List.length_map,← gsmul_zero (p := r) g,weighted_eq,hw]

end

theorem unweighted : powers.foldl (· + ·) 0 = 1 := by decide +kernel

theorem weighted :
    ((omegaPowers key.domain.getOmega powers.length).zip powers).foldl
      (fun z (w,x) => z + w*x) 0 = trapdoor := by decide +kernel


theorem sum : basis.foldl (· * ·) 1 = g1zGen :=
  (setup_laws g1zGen basis key.domain.getOmega basis_eq unweighted weighted).1

theorem tau : srsTauCommitment basis key.domain.getOmega = gsmul trapdoor g1zGen :=
  (setup_laws g1zGen basis key.domain.getOmega basis_eq unweighted weighted).2

theorem setup : Coverage.Setup key basis (Multiplicative.ofAdd trapdoor) := by
  refine ⟨by decide +kernel,sum,?_⟩
  erw [tau]
  change ((1 : Nat) : ZMod blsR) • Additive.ofMul (gsmul trapdoor g1zGen) =
    (trapdoor : ZMod blsR) • Additive.ofMul g1zGen
  rw [Nat.cast_one,one_smul]
  rfl

theorem qvm_advertised : Coverage.BaseAdvertised .qvm request := by
  apply Coverage.base_iff.mp
  refine ⟨?_,setup⟩
  exact Bool.and_eq_true_iff.mpr ⟨(Coverage.circuit_iff _ _).mpr circuit,rfl⟩

theorem direct_advertised : Coverage.BaseAdvertised .direct request :=
  qvm_advertised.change trivial

theorem optimized_advertised : Coverage.BaseAdvertised (.optimized {}) request :=
  qvm_advertised.change (by decide +kernel)

#assert_axioms setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms qvm_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_advertised [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
