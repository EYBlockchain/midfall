import Midfall.Compiler.Weights.Layout
import Midfall.Compiler.Weights.Reader

/-! Field model of the generated sweeps. In the zero branch the second
sweep deliberately reads the original, initialized denominators. The
common multiplier annihilates all of them, exactly as in lIRange. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.LoweringV3.LagrangeAlg (powVartime_eq_pow)

variable {G : Type} {vk : VerifyingKey FrR G} {w : Config} {alg : Algebra G}
    {inst : Array FrR} {n : Nat}

def powers (first omega : FrR) (n : Nat) :=
  (List.range n).map fun i => first * omega ^ i

@[simp] theorem powers_nil (first omega : FrR) : powers first omega 0 = [] := rfl

@[simp] theorem powers_length (first omega : FrR) (n : Nat) :
    (powers first omega n).length = n := by simp [powers]

theorem powers_cons (first omega : FrR) (n : Nat) :
    powers first omega (n+1) = first :: powers (first*omega) omega n := by
  unfold powers
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp [Function.comp_def, pow_succ', mul_assoc]

theorem powers_split (first omega : FrR) (m n : Nat) :
    powers first omega (m+n) = powers first omega m ++ powers (first*omega^m) omega n := by
  simp [powers, List.range_add, Function.comp_def, pow_add, mul_assoc]

def numerator (xn weight : FrR) := (xn-1) * weight

def slot (x xn weight root : FrR) := numerator xn weight * ((x-root)⁻¹ * root)

def prepared (x xn root : FrR) := if xn-1 = 0 then x-root else (x-root)⁻¹

theorem combine (x xn weight root : FrR) :
    numerator xn weight * (prepared x xn root * root) = slot x xn weight root := by
  unfold prepared slot
  split
  · rename_i h
    simp [numerator, h]
  · rfl

theorem domain_zero (x xn weight root : FrR) (h : xn-1 = 0) :
    slot x xn weight root = 0 ∧ (xn-1)⁻¹ = 0 := by
  simp [slot, numerator, h]

theorem RowsRead.power (h : RowsRead vk inst n alg) (hd : Domain vk w) :
    alg.xn = alg.x ^ vk.n := by
  rw [h.xn, h.splitting, powVartime_eq_pow, ← pow_succ, Nat.sub_add_cancel]
  rw [hd.2.1]
  exact Nat.one_le_pow _ _ (by decide)

theorem Domain.root (h : Domain vk w) (i : Nat) :
    (vk.domain.omegaInv ^ w.m * vk.domain.omega ^ i) ^ vk.n = 1 := by
  obtain ⟨_,_,hi,hn⟩ := h
  have hinv : vk.domain.omegaInv ^ vk.n = 1 := by
    have he := congrArg (fun a : FrR => a ^ vk.n) hi
    simpa [mul_pow, hn] using he
  rw [mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, hinv, ← pow_mul, Nat.mul_comm i,
    pow_mul, hn, one_pow, one_pow, one_mul]

def nodes (vk : VerifyingKey FrR G) (w : Config) :=
  powers (vk.domain.omegaInv ^ w.m) vk.domain.omega w.count

@[simp] theorem nodes_length (vk : VerifyingKey FrR G) (w : Config) :
    (nodes vk w).length = w.count := powers_length ..

theorem nonzero_denoms {x xn : FrR} (hd : Domain vk w) (hx : xn = x ^ vk.n)
    (hne : xn-1 ≠ 0) : ∀ v ∈ (nodes vk w).map (x-·), v ≠ 0 := by
  intro v hv h0
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hv
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hz
  apply hne
  rw [hx, sub_eq_zero.mp h0, hd.root i, sub_self]

/-- The native zero convention makes entrywise inverse valid even for
    coinciding roots. No off-domain hypothesis occurs in this equation. -/
theorem native_weights (d : EvaluationDomain FrR) (x xn : FrR) (rots : List Int) :
    (d.lIRange x xn rots).toList =
      rots.map (fun i => slot x xn d.barycentricWeight (d.rotateOmega 1 (.value i))) := by
  unfold EvaluationDomain.lIRange
  dsimp only
  rw [batchInvert_toList, biInv_map, List.zipWith_map_left, List.zipWith_self]
  apply List.map_congr_left
  intro i _
  have hinv (v : FrR) : (if v = 0 then 0 else v⁻¹) = v⁻¹ := by
    split
    · subst v; simp
    · rfl
  rw [hinv, slot, numerator, rotateOmega_value, rotateOmega_value]
  split <;> ring

theorem public_nodes (vk : VerifyingKey FrR G) (x xn : FrR) (n : Nat) :
    (publicWeights vk x xn n).toList =
      (powers 1 vk.domain.omega n).map (slot x xn vk.domain.barycentricWeight) := by
  rw [publicWeights, native_weights, powers, List.map_map, List.map_map]
  apply List.map_congr_left
  intro i _
  simp [rotateOmega_value, EvaluationDomain.getOmega, powVartime_eq_pow]

def negativeWeights (vk : VerifyingKey FrR G) (x xn : FrR) (m : Nat) :=
  (powers (vk.domain.omegaInv ^ m) vk.domain.omega m).map (slot x xn vk.domain.barycentricWeight)

@[simp] theorem negative_length (vk : VerifyingKey FrR G) (x xn : FrR) (m : Nat) :
    (negativeWeights vk x xn m).length = m := by simp [negativeWeights]

theorem nodes_split (hd : Domain vk w) (x xn : FrR) :
    (nodes vk w).map (slot x xn vk.domain.barycentricWeight) =
      negativeWeights vk x xn w.m ++ (publicWeights vk x xn (max w.n 1)).toList := by
  rw [nodes, Config.count, nodeCount, Nat.add_comm, powers_split, ← mul_pow, hd.2.2.1, one_pow,
    List.map_append, negativeWeights, public_nodes]

def rotations (m : Nat) :=
  (List.range (m+1)).map fun i : Nat => -(m : Int) + (i : Int)

theorem negative_nodes (vk : VerifyingKey FrR G) (x xn : FrR) (m : Nat)
    (hi : vk.domain.omegaInv * vk.domain.omega = 1) :
    (vk.domain.lIRange x xn (rotations m)).toList =
      negativeWeights vk x xn m ++ [slot x xn vk.domain.barycentricWeight 1] := by
  have he : (vk.domain.lIRange x xn (rotations m)).toList =
      (powers (vk.domain.omegaInv ^ m) vk.domain.omega (m+1)).map
        (slot x xn vk.domain.barycentricWeight) := by
    rw [rotations, native_weights, powers, List.map_map, List.map_map]
    apply List.map_congr_left
    intro i h
    have hi' := Nat.le_of_lt_succ (List.mem_range.mp h)
    simp only [Function.comp_apply, rotateOmega_neg_range _ hi', omegaInv_pow_mul_omega_pow hi hi']
  rw [he, powers_split, ← mul_pow, hi, one_pow, List.map_append, powers_cons, powers_nil,
    negativeWeights]
  rfl

#assert_axioms combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms domain_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms RowsRead.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms nonzero_denoms [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms nodes_split [propext, Classical.choice, Quot.sound] native []
#assert_axioms negative_nodes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

