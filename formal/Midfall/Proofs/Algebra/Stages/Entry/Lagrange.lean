import Midfall.Proofs.Algebra.Stages.Early
import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.QuotientQueries
import Midfall.Proofs.Algebra.Stages.TranscriptVAlgebra
import Midfall.Proofs.Algebra.Field.Interpolation

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Lagrange: the Lagrange values are the Reference's

## Purpose
The Lagrange block of the contract computes the values at `x` of a few Lagrange polynomials of the
key's domain, and with them the evaluation of the public inputs. This file compares the block's
numbers (`lagrangeT`) with what the Reference verifier computes (`lagrangeTriple`, `publicEvalOf`).
No machine word occurs. Layer: algebra (SPEC §10), part 2, group V2 of docs/STAGES.md.

## Main definitions
* `Entry.rowRoot`: the root of unity of a row, for a rotation of either sign.

## Main statements
* `Entry.lIRange_eq`: **the Reference's list of Lagrange values, in closed form**, for every `x`.
* `lagrange_none`: **the block has no value exactly when `x` is in the domain.**
* `lagrange_values`: **outside the domain the block's numbers are the Reference's.**
* `lagrange_ok`: the same from the setting of the comparison of the quotient.

## Proof strategy
`lIRange` inverts all denominators together; `batchInvert_eq` says that this is the inverse of each.
So entry `i` of the list is `(x^n - 1) · w · (x - ρ)⁻¹ · ρ`, with the weight `w` of the key and the
root `ρ` of row `i`; that is `lagValueT` if `w` is the inverse of the number of rows. The contract
finds the root of entry `e` of its table as `(ω⁻¹)^l ω^e`; since `ω ω⁻¹ = 1`, it is the root of
row `e - l`. What is left is to read the entries off the lists. That `x` is outside the domain is
used only to know that the block has a value.

## Assumptions
That the weight of the key is `1 / 2^k` (`hw`): the planner checks it, see `weight_of_plan`.

## Not covered
The code of the block: `lagrange_refines` (`Stages/Lagrange/Refines.lean`).

## References
Rust `proofs/src/poly/domain.rs:410-473`, `proofs/src/plonk/mod.rs:509-515`,
`proofs/src/plonk/verifier.rs:345-374`; template `Lagrange.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan QuotientSizes QuotientBlock)

namespace Entry

/-! ### The Reference's list in closed form -/

/-- The list of the numbers `0, …, n - 1` as integers. The Reference's definitions write it as a
    monadic lift of the list, which Lean inserts where an integer is expected. -/
theorem cast_range (n : ℕ) :
    (do let a ← List.range n; pure (a : ℤ)) = (List.range n).map fun a : ℕ => (a : ℤ) :=
  List.flatMap_pure_eq_map _ _

section Field
variable {F : Type} [Field F]

/-- **The root of unity of row `i`**: `ω^i`, and `(ω⁻¹)^(-i)` for a row counted from the end. -/
def rowRoot (omega omegaInv : F) (i : ℤ) : F :=
  if 0 ≤ i then omega ^ i.toNat else omegaInv ^ i.natAbs

/-- The Reference moves a value to another row by multiplying it with the row's root. -/
theorem rotateOmega_eq [DecidableEq F] (d : EvaluationDomain F) (v : F) (i : ℤ) :
    d.rotateOmega v (.value i) = v * rowRoot d.omega d.omegaInv i := by
  show (if 0 ≤ i then v * powVartime d.omega i.toNat else v * powVartime d.omegaInv i.natAbs) = _
  unfold rowRoot
  split <;> rw [powVartime_eq]

/-- **The root that the contract computes for entry `e` of its table is that of row `e - l`**, if
    `ω⁻¹` is the inverse of `ω`. -/
theorem rowRoot_table {omega omegaInv : F} (h : omega * omegaInv = 1) (l e : ℕ) :
    rowRoot omega omegaInv ((e : ℤ) - l) = rowRootT omega omegaInv l e := by
  unfold rowRoot rowRootT
  by_cases hl : l ≤ e
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [ite_eq_left (by omega), show ((((l + n : ℕ) : ℤ) - l).toNat) = n by omega, pow_add,
      ← mul_assoc, ← mul_pow, mul_comm omegaInv, h, one_pow, one_mul]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_le hl)
    rw [ite_eq_right (by omega), show (((e : ℤ) - ((e + n : ℕ) : ℤ)).natAbs) = n by omega, pow_add,
      mul_comm (omegaInv ^ e), mul_assoc, ← mul_pow, mul_comm omegaInv, h, one_pow, mul_one]

/-- **The Reference's list of Lagrange values, in closed form**: one value for each rotation of the
    list, each as `lagValueT` of the row's root.

    `hw`: the weight of the domain is the inverse of `2^k`. There is no condition on `x`: where `x`
    is a root, both sides have the inverse of 0, which is 0. -/
theorem lIRange_eq [DecidableEq F] {d : EvaluationDomain F} {k : ℕ}
    (hw : d.barycentricWeight = ((2 ^ k : ℕ) : F)⁻¹) (x : F) (rs : List ℤ) :
    (d.lIRange x (x ^ 2 ^ k) rs).toList =
      rs.map fun i => lagValueT k x (rowRoot d.omega d.omegaInv i) := by
  unfold EvaluationDomain.lIRange
  simp only [batchInvert_eq, hw, rotateOmega_eq, one_mul, List.map_map, List.zipWith_map_left,
    List.zipWith_self, Function.comp_def]
  refine List.map_congr_left fun i _ => ?_
  unfold lagValueT
  ring

/-- **The rows of the table are the Reference's rotations**: the list of values at the rotations
    `-l, -l+1, …` is the list of the values of the table's entries `0, 1, …`. -/
theorem lIRange_table [DecidableEq F] {d : EvaluationDomain F} {k : ℕ}
    (h : d.omega * d.omegaInv = 1)
    (hw : d.barycentricWeight = ((2 ^ k : ℕ) : F)⁻¹) (x : F) (l n : ℕ) :
    (d.lIRange x (x ^ 2 ^ k)
        ((List.range n).map fun i : ℕ => -((l : ℕ) : ℤ) + (i : ℤ))).toList =
      (List.range n).map fun e => lagValueT k x (rowRootT d.omega d.omegaInv l e) := by
  rw [lIRange_eq hw, List.map_map]
  refine List.map_congr_left fun e _ => ?_
  show lagValueT k x (rowRoot d.omega d.omegaInv (-(l : ℤ) + e)) = _
  rw [neg_add_eq_sub, rowRoot_table h]

/-- **The evaluation of the public inputs**: the Reference's sum over the pairs of an input and its
    Lagrange value is the block's sum. The list of inputs may have any length. -/
theorem public_sum (v : ℕ → F) (l : List F) :
    (List.zip l ((List.range l.length).map v)).foldl (fun a e => a + e.1 * e.2) 0 =
      (l.zipIdx.map fun a => v a.2 * a.1).sum := by
  have key : ∀ (l : List F) (n : ℕ) (a : F),
      (List.zip l ((List.range' n l.length).map v)).foldl (fun a e => a + e.1 * e.2) a =
        a + ((l.zipIdx n).map fun a => v a.2 * a.1).sum := by
    intro l
    induction l with
    | nil => intro n a; simp
    | cons b l ih =>
        intro n a
        rw [List.length_cons, List.range'_succ, List.map_cons, List.zip_cons_cons,
          List.foldl_cons, ih, List.zipIdx_cons, List.map_cons, List.sum_cons]
        ring
  rw [List.range_eq_range', key l 0 0, zero_add]

end Field

end Entry

open Entry

/-! ### The comparison -/

section Reference
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Halo2.Hash} {F : Features} {I : GenInput} {z : QuotientSizes}
  {p : Plan} {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)} {rd : Reads (Fr r) G₁}
  {tr : VerifierTrace (Fr r) G₁} {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- **The Lagrange block has no value exactly when `x` is in the domain** (the field
    `lagrange_none` of `StageAgrees`).

    In words: let the planner accept the key and let the typed reads be those of the Reference's
    first half. Then `lagrangeT` is `none` exactly when `x^n = 1` for the Reference's `x`.

    This is where exclusion A2 enters, and only here: the Reference goes on in this case, with every
    Lagrange value 0 (`batchInvert` skips a zero), and the contract stops. -/
theorem lagrange_none (hp : Plan.of I z = .ok p) {f : G₁ → Bytes} (hvk : I.vk = vk.mapG f)
    (h : FirstHalf E H F p vk inst rd tr alg t₁) :
    lagrangeT p vk inst rd = none ↔ alg.x ^ vk.n = 1 := by
  rw [show alg.x = rd.x by rw [h.algebra]; rfl, (domain_of_plan hp hvk).1]
  unfold lagrangeT lagrangeValuesT
  by_cases hx : rd.x ^ 2 ^ p.lagrange.k = 1
  · rw [ite_eq_left hx]; exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [ite_eq_right hx]; exact ⟨fun h => (nomatch h), fun h => absurd h hx⟩

omit [Group G₁] [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
/-- **`lagrangeTriple` in closed form**, for a key whose domain is in order: the value of the last
    usable row, the sum over the rows after it, and the value of row 0, each by its entry of the
    table with `l = bf + 1` rows before row 0. -/
theorem Entry.lagrangeTriple_eq {k bf : ℕ} (hb : vk.cs.blindingFactors = .ok bf)
    (h : vk.domain.omega * vk.domain.omegaInv = 1)
    (hw : vk.domain.barycentricWeight = ((2 ^ k : ℕ) : Fr r)⁻¹) (x : Fr r) :
    lagrangeTriple vk x (x ^ 2 ^ k) =
      let v := fun e => lagValueT k x (rowRootT vk.domain.omega vk.domain.omegaInv (bf + 1) e)
      .ok ⟨v 0, ((List.range bf).map fun j => v (1 + j)).sum, v (bf + 1)⟩ := by
  unfold lagrangeTriple
  simp only [cast_range, List.map_map, Function.comp_def]
  simp only [hb, bind, Except.bind]
  generalize hv : (fun e => lagValueT k x
    (rowRootT vk.domain.omega vk.domain.omegaInv (bf + 1) e)) = v
  have hl := lIRange_table h hw x (bf + 1) (bf + 2)
  rw [hv] at hl
  generalize vk.domain.lIRange x (x ^ 2 ^ k)
    ((List.range (bf + 2)).map fun i : ℕ => -((bf + 1 : ℕ) : ℤ) + (i : ℤ)) = L at hl ⊢
  have hs : L.size = bf + 2 := by rw [← Array.length_toList, hl]; simp
  have hg : ∀ i < bf + 2, L[i]! = v i := by
    intro i hi
    rw [getElem!_pos L i (by omega), ← Array.getElem_toList]
    simp only [hl, List.getElem_map, List.getElem_range]
  have hm : (L.toList.drop 1).take bf = (List.range bf).map fun j => v (1 + j) := by
    rw [hl, List.range_succ_eq_map, List.map_cons, List.drop_succ_cons, List.drop_zero,
      List.map_map, ← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_succ _)]
    exact List.map_congr_left fun j _ => congrArg v (Nat.add_comm j 1)
  simp only [hs, beq_self_eq_true, hg 0 (by omega), hg (bf + 1) (by omega), hm,
    ← List.sum_eq_foldl, ite_true]
  subst hv
  rfl

/-- **The Lagrange values are the Reference's.**

    In words: outside the domain the block's numbers are what the Reference computes: `x^n`; the
    values of the last usable row, of the rows after it (the sum), and of row 0 (`lagrangeTriple`);
    and the evaluation of the public inputs. `x = 0` is included: both give `n⁻¹` everywhere.

    `hw` is needed: the Reference takes the factor from the key's domain record, the contract
    computes the inverse of the number of rows. The planner checks that they agree
    (`weight_of_plan`). There is no hypothesis on the number of public inputs: both sides go through
    the whole list, whatever its length. -/
theorem lagrange_values (hp : Plan.of I z = .ok p) {f : G₁ → Bytes} (hvk : I.vk = vk.mapG f)
    (h : FirstHalf E H F p vk inst rd tr alg t₁)
    (hw : vk.domain.barycentricWeight = ((2 ^ p.lagrange.k : ℕ) : Fr r)⁻¹) (lg : Lagr (Fr r))
    (hl : lagrangeT p vk inst rd = some lg) :
    lg.xn = alg.xn ∧ lagrangeTriple vk alg.x alg.xn = .ok ⟨lg.lLast, lg.lBlind, lg.l0⟩ ∧
      lg.instEval = publicEvalOf vk inst alg.x := by
  obtain ⟨hn, -, ho, bf, hb, hbf, -⟩ := domain_of_plan hp hvk
  have hx : alg.x = rd.x := by rw [h.algebra]; rfl
  have hxn : alg.xn = rd.x ^ 2 ^ p.lagrange.k := by rw [h.algebra, ← hn]; rfl
  unfold lagrangeT lagrangeValuesT at hl
  rw [hbf] at hl
  split at hl
  · cases hl
  · cases hl
    refine ⟨hxn.symm, ?_, ?_⟩
    · rw [hx, hxn, Entry.lagrangeTriple_eq hb ho hw]
      rfl
    · rw [hx]
      unfold publicEvalOf instLagrange
      rw [hn, lIRange_eq hw, cast_range, List.map_map, List.map_map, ← Array.length_toList]
      refine Eq.trans ?_ (public_sum _ inst.toList).symm
      refine congrArg List.sum (List.map_congr_left fun a _ => ?_)
      show lagValueT _ _ (rowRootT _ _ _ (bf + 1 + a.2)) * a.1 =
        lagValueT _ _ (rowRoot _ _ ((a.2 : ℕ) : ℤ)) * a.1
      rw [← rowRoot_table ho]
      congr 3
      omega

/-- **The Lagrange values in the setting of the quotient's comparison.**

    In words: on the reads `rd` of a run in which the block has the value `lg`, `lagrangeTriple`
    succeeds with the three values of the block, and the block's evaluation of the public inputs is
    the Reference's. It is `lagrange_values`; the plan, the encoded key and the weight are fields of
    `QRef`. -/
theorem lagrange_ok {Q : QuotientBlock} {D : QSteps} {lg : Lagr (Fr r)}
    (S : QRef E H F p vk Q D inst rd lg tr alg t₁) :
    lagrangeTriple vk rd.x (rd.x ^ vk.n) = .ok ⟨lg.lLast, lg.lBlind, lg.l0⟩ ∧
      lg.instEval = publicEvalOf vk inst rd.x := by
  obtain ⟨I, z, hp⟩ := S.plan
  obtain ⟨f, hf⟩ := S.encoded
  have hk : p.lagrange.k = vk.domain.k := by
    change p.protocol.k = _
    rw [S.key.plan]; rfl
  obtain ⟨-, h2, h3⟩ := lagrange_values hp (plan_input hp ▸ hf) S.first
    (by rw [hk]; exact S.weight) lg S.lagrange
  have hx : alg.x = rd.x := by rw [S.first.algebra]; rfl
  have hxn : alg.xn = rd.x ^ vk.n := by rw [S.first.algebra]; rfl
  rw [hx, hxn] at h2
  rw [hx] at h3
  exact ⟨h2, h3⟩

end Reference

end Midfall.Proofs.Algebra.Stages
