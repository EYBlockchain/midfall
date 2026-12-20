import Midfall.Compiler.Compact.Sums
import Midfall.Compiler.Public.Setup

/-! A disposable test-only setup at the public point τ = 1. It has all
2^k Lagrange entries. At evaluation point 1 only the zeroth Lagrange
coefficient is nonzero. This is a correctness test vector, unsuitable
for proving systems requiring a secret evaluation point. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified


def testBasis {G : Type} [One G] (g : G) (k : Nat) := g :: List.replicate (2^k-1) 1

def testSums {G : Type} (g : G) : Sums G := ⟨g,g⟩

theorem test_length {G : Type} [One G] (g : G) (k : Nat) : (testBasis g k).length = 2^k := by
  rw [testBasis,List.length_cons,List.length_replicate]
  have : 0 < 2^k := Nat.two_pow_pos k
  omega

theorem test_get {G : Type} [One G] (g : G) (k i : Nat) (hi : i < 2^k) :
    (testBasis g k)[i]? = some (if i = 0 then g else 1) := by
  cases i with
  | zero => rfl
  | succ i =>
    have lt : i < 2^k-1 := by omega
    simp [testBasis,lt]

private theorem zeros {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
    (g : G) (n : Nat) (ω : FrR) :
    (testSums g).Matches (g :: List.replicate n 1) ω := by
  induction n with
  | zero =>
    refine ⟨?_,tau_single g ω⟩
    exact one_mul g
  | succ n ih =>
    rw [List.replicate_succ',← List.cons_append]
    constructor
    · rw [List.foldl_append,List.foldl_cons,List.foldl_nil,mul_one,ih.base]
    · rw [tau_snoc,gsmul_one_pt,mul_one,ih.tau]

theorem test_matches {G : Type} [Group G] [PrimeOrderWith G r]
    [Module (ZMod r) (Additive G)] (g : G) (k : Nat) (ω : FrR) :
    (testSums g).Matches (testBasis g k) ω := zeros g _ _

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Sums G₁}

def testInput (gi : GenInput r G₁ G₂ Gₜ) : GenInput r G₁ G₂ Gₜ :=
  {gi with srs := ⟨testBasis P.g₁ gi.vk.domain.k,P.g₂,P.g₂⟩}

theorem test_full (hn : gi.vk.domain.n = 2^gi.vk.domain.k) :
    (testInput gi).srs.gLagrange.length = (testInput gi).vk.domain.n :=
  (test_length P.g₁ _).trans hn.symm

theorem test_input_matches (gi : GenInput r G₁ G₂ Gₜ) :
    (testSums P.g₁).Matches (testInput gi).srs.gLagrange (testInput gi).vk.domain.getOmega :=
  test_matches P.g₁ _ _

theorem test_coherent (gi : GenInput r G₁ G₂ Gₜ) : Release.Coherent (testInput gi) := by
  have hm := test_input_matches gi
  refine ⟨hm.base,rfl,?_⟩
  rw [hm.tau]
  rfl

#assert_axioms test_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_full [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_coherent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact

