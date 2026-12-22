import Midfall.Proofs.Algebra.Stages.Quotient.LookupRules

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.LookupProducts: the products of a chunk

## Purpose
The identity of a chunk needs the product of its factors and the sum, over the factors, of the
product of all others. The contract has no inversion there: four loops compute both from a table of
the factors (`productsPC`). This file proves that they do. Layer: algebra (SPEC §10).

## Main definitions
* `ProdTabs`: the three tables between two iterations: the factors, the products before each, the
  products after each.

## Main statements
* `othersSum_eq`: the sum is `Σ_i (Π_{j<i} f_j) · (Π_{j>i} f_j)`.
* `products_run`: **the four loops leave the product and the sum in two variables.**

## Proof strategy
Each loop is run by `forN_inv`. Invariants, before iteration `j`: the product has the first `j`
factors; the table of prefixes is right below `j + 1`; the table of suffixes is right from
`k - 1 - j` on; the sum has its first `j` terms. The theorem is then `othersSum_eq`.

## Assumptions
None. The factors may be 0: nothing is divided.

## Not covered
Chunks of one input, which have no loop: `LookupChunk.lean`.

## References
`Midfall/Ir/Blocks/Quotient/Lookup.lean` (`productsPC`); Rust `src/lowering/quotient.rs:1652-1699`
of `proofs/solidity-verifier`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-! ### The sum of the products without one factor -/

/-- **`othersSum` with the products before and after each element.** -/
theorem othersSum_eq {F : Type} [CommSemiring F] : ∀ fs : List F, othersSum fs =
    ∑ i ∈ Finset.range fs.length, (fs.take i).prod * (fs.drop (i + 1)).prod
  | [] => by simp [othersSum]
  | f :: fs => by
      rw [othersSum, othersSum_eq fs, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
      simp only [List.take_succ_cons, List.drop_succ_cons, List.prod_cons, List.take_zero,
        List.prod_nil, List.drop_zero, one_mul, mul_assoc]
      exact add_comm _ _

/-! ### The four loops -/

/-- **The three tables in the middle of the loops**, for the factors `fs` in tables of `M` words:
    the factors, the products before `i` for `i < a`, the products after `i` for `b ≤ i`; nothing
    outside the tables has changed since `σ`. -/
structure ProdTabs (M : Nat) (fs : List (Fr r)) (σ : Store) (a b : Nat) (σ' : Store) : Prop where
  /-- The factors. -/
  tab : FactorTab fs σ'
  /-- The products of the factors before. -/
  pre : ∀ i < a, σ' (.mem "stack" (M + i)) = wd (fs.take i).prod
  /-- The products of the factors after. -/
  suf : ∀ i, b ≤ i → i < fs.length → σ' (.mem "stack" (2 * M + i)) = wd (fs.drop (i + 1)).prod
  /-- The other slots. -/
  frame : ∀ k, ¬ stackPW (3 * M) k → σ' k = σ k

/-- One more prefix. -/
theorem ProdTabs.setPre {M : Nat} {fs : List (Fr r)} {σ σ' : Store} {a b : Nat}
    (h : ProdTabs M fs σ a b σ') (hM : fs.length ≤ M) (ha : a < fs.length) {w : U256}
    (hw : w = wd (fs.take a).prod) :
    ProdTabs M fs σ (a + 1) b (σ'.set (.mem "stack" (M + a)) w) := by
  have e : ∀ i, i ≠ M + a → (σ'.set (.mem "stack" (M + a)) w) (.mem "stack" i) =
      σ' (.mem "stack" i) := fun i hi => by simp [Store.set, hi]
  refine ⟨fun i hi => (e i (by omega)).trans (h.tab i hi), fun i hi => ?_, fun i h1 h2 =>
    (e _ (by omega)).trans (h.suf i h1 h2), fun k hk => ?_⟩
  · by_cases hia : i = a
    · subst hia; simp [Store.set, hw]
    · exact (e _ (by omega)).trans (h.pre i (by omega))
  · rw [← h.frame k hk, Store.set, ite_eq_right]
    rintro rfl; exact hk ⟨_, by omega, rfl⟩

/-- One more suffix. -/
theorem ProdTabs.setSuf {M : Nat} {fs : List (Fr r)} {σ σ' : Store} {a b : Nat}
    (h : ProdTabs M fs σ a (b + 1) σ') (hM : fs.length ≤ M) (ha : a ≤ fs.length)
    (hb : b < fs.length) {w : U256} (hw : w = wd (fs.drop (b + 1)).prod) :
    ProdTabs M fs σ a b (σ'.set (.mem "stack" (2 * M + b)) w) := by
  have e : ∀ i, i ≠ 2 * M + b → (σ'.set (.mem "stack" (2 * M + b)) w) (.mem "stack" i) =
      σ' (.mem "stack" i) := fun i hi => by simp [Store.set, hi]
  refine ⟨fun i hi => (e i (by omega)).trans (h.tab i hi), fun i hi =>
    (e _ (by omega)).trans (h.pre i hi), fun i h1 h2 => ?_, fun k hk => ?_⟩
  · by_cases hib : i = b
    · subst hib; simp [Store.set, hw]
    · exact (e _ (by omega)).trans (h.suf i (by omega) h2)
  · rw [← h.frame k hk, Store.set, ite_eq_right]
    rintro rfl; exact hk ⟨_, by omega, rfl⟩

/-- The product before the next element. -/
theorem take_succ_prod {fs : List (Fr r)} {i : Nat} (h : i < fs.length) :
    (fs.take (i + 1)).prod = (fs.take i).prod * fs.getD i 0 := by
  rw [List.take_succ_eq_append_getElem h, List.prod_append, List.prod_singleton,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- The product from an element on. -/
theorem drop_prod {fs : List (Fr r)} {i : Nat} (h : i < fs.length) :
    (fs.drop i).prod = (fs.drop (i + 1)).prod * fs.getD i 0 := by
  rw [List.drop_eq_getElem_cons h, List.prod_cons, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h, Option.getD_some, mul_comm]

/-- **The product, and the sum of the products without one factor.**

    In words: let the first words of the stack region hold `k ≥ 2` factors `fs`, and let `M ≥ k` be
    the size of a table. Then the four loops end normally; they leave `Π fs` in `q_lookup_product`
    and `Σ_i Π_{j≠i} fs_j` in `q_lookup_sum`; they change only the three tables.

    Factors that are 0 are allowed. `h2`: the generator prints these loops for two inputs or more;
    for one it has another text (`lkChunk_adds`).

    Used by `lkChunk_adds`. -/
theorem products_run {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars}
    (hr : look V "r" = some rW) {M : Nat}
    {fs : List (Fr r)} (h2 : 2 ≤ fs.length) (hM : fs.length ≤ M) {σ : Store}
    (h : FactorTab fs σ) :
    ∃ σ', semL C env ω (toACodeL (productsPC M fs.length)) V σ =
        .next (("q_lookup_sum", wd (othersSum fs)) :: ("q_lookup_product", wd fs.prod) :: V) σ' ∧
      ∀ k, ¬ stackPW (3 * M) k → σ' k = σ k := by
  -- Strategy: four loops, each by `forN_inv`, with the invariants of the module docstring; then the
  -- lines in a row. 1. the product; 2. the prefixes; 3. the suffixes; 4. the sum.
  have w1 : (1#256 : U256) = wd 1 := by rw [wd, ZMod.val_one]
  have w0 : (0#256 : U256) = wd 0 := by simp [wd]
  generalize hk : fs.length = k at *
  -- 1. the product
  obtain ⟨_, _, e₁, rfl, rfl⟩ := forN_inv C env ω k "q_lookup_prod_i" (pd 0)
    (.op2 .lt (pv "q_lookup_prod_i") (pd k)) (padd (pv "q_lookup_prod_i") (pd 1))
    (fun n => [.assign "q_lookup_product" (pmulmod (pv "q_lookup_product")
      (.load (lkAt "q_lookup_f" "q_lookup_prod_i") "stack" n) (pv "r"))]) .line
    (fun j V' σ' => V' = ("q_lookup_product", wd (fs.take j).prod) :: V ∧ σ = σ')
    (V := ("q_lookup_product", wd 1) :: V) (σ := σ) (by simp) (by rintro j _ _ ⟨rfl, -⟩; rfl) (by
      rintro j hj c _ _ ⟨rfl, rfl⟩
      refine ⟨_, _, ?_, rfl, rfl⟩
      lksem [hr, h j (by omega), take_succ_prod (fs := fs) (i := j) (by omega)])
  rw [← hk, List.take_length, hk] at e₁
  have hV : ∀ x, look (("q_lookup_product", wd fs.prod) :: V) x =
      if "q_lookup_product" = x then some (wd fs.prod) else look V x := fun x => look_cons ..
  generalize ("q_lookup_product", wd fs.prod) :: V = V₁ at *
  have hr₁ : look V₁ "r" = some rW := by simpa [hV] using hr
  -- 2. the prefixes
  have t₀ : ProdTabs M fs σ 1 k (σ.set (.mem "stack" M) (wd 1)) :=
    ProdTabs.setPre (a := 0) ⟨h, by simp, fun i h1 h2 => by omega, fun _ _ => rfl⟩ (by omega)
      (by omega) (by simp)
  obtain ⟨_, σ₂, e₂, rfl, t₂⟩ := forN_inv C env ω (k - 1) "q_lookup_pref_i" (pd 1)
    (.op2 .lt (pv "q_lookup_pref_i") (pd k)) (padd (pv "q_lookup_pref_i") (pd 1))
    (fun n =>
       [.letE "q_lookup_pref_prev" (.op2 .sub (pv "q_lookup_pref_i") (pd 1)),
        .store (lkAt "q_lookup_prefix" "q_lookup_pref_i") "stack" (M + (n + 1))
          (pmulmod (.load (lkAt "q_lookup_prefix" "q_lookup_pref_prev") "stack" (M + n))
            (.load (lkAt "q_lookup_f" "q_lookup_pref_prev") "stack" n) (pv "r"))]) .line
    (fun j V' σ' => V₁ = V' ∧ ProdTabs M fs σ (j + 1) k σ') ⟨rfl, t₀⟩
    (by rintro j _ _ ⟨rfl, -⟩; rfl) (by
      rintro j hj c _ σ' ⟨rfl, t⟩
      refine ⟨_, _, ?_, rfl, t.setPre (by omega) (by omega) rfl⟩
      lksem [hr₁, t.tab j (by omega), t.pre j (by omega),
        take_succ_prod (fs := fs) (i := j) (by omega)])
  -- 3. the suffixes, from the last one down
  have t₃ : ProdTabs M fs σ k (k - 1) (σ₂.set (.mem "stack" (2 * M + (k - 1))) (wd 1)) :=
    ProdTabs.setSuf (b := k - 1) (by
      rw [show k - 1 + 1 = k by omega] at t₂ ⊢; exact t₂) (by omega)
      (by omega) (by omega) (by rw [List.drop_of_length_le (by omega)]; rfl)
  obtain ⟨_, σ₄, e₄, rfl, t₄⟩ := forN_inv C env ω (k - 1) "q_lookup_suf_i"
    (.op2 .sub (pd k) (pd 1)) (.op2 .gt (pv "q_lookup_suf_i") (pd 0))
    (.op2 .sub (pv "q_lookup_suf_i") (pd 1))
    (fun n =>
       [.letE "q_lookup_suf_prev" (.op2 .sub (pv "q_lookup_suf_i") (pd 1)),
        .store (lkAt "q_lookup_suffix" "q_lookup_suf_prev") "stack" (2 * M + (k - 2 - n))
          (pmulmod (.load (lkAt "q_lookup_suffix" "q_lookup_suf_i") "stack" (2 * M + (k - 1 - n)))
            (.load (lkAt "q_lookup_f" "q_lookup_suf_i") "stack" (k - 1 - n)) (pv "r"))]) .line
    (fun j V' σ' => V₁ = V' ∧ ProdTabs M fs σ k (k - 1 - j) σ') ⟨rfl, t₃⟩
    (by rintro j _ _ ⟨rfl, -⟩; rfl) (by
      rintro j hj c _ σ' ⟨rfl, t⟩
      have hj' : k - 1 - j = k - 2 - j + 1 := by omega
      rw [show k - 1 - (j + 1) = k - 2 - j by omega]
      rw [hj'] at t ⊢
      refine ⟨_, _, ?_, rfl, t.setSuf (by omega) (by omega) (by omega) rfl⟩
      lksem [hr₁, t.tab (k - 2 - j + 1) (by omega), t.suf (k - 2 - j + 1) (by omega) (by omega),
        drop_prod (fs := fs) (i := k - 2 - j + 1) (by omega)])
  rw [show k - 1 - (k - 1) = 0 by omega] at t₄
  -- 4. the sum
  obtain ⟨_, _, e₅, rfl, rfl⟩ := forN_inv C env ω k "q_lookup_sum_i" (pd 0)
    (.op2 .lt (pv "q_lookup_sum_i") (pd k)) (padd (pv "q_lookup_sum_i") (pd 1))
    (fun n => [.assign "q_lookup_sum" (.op3 .addmod (pv "q_lookup_sum")
       (pmulmod (.load (lkAt "q_lookup_prefix" "q_lookup_sum_i") "stack" (M + n))
        (.load (lkAt "q_lookup_suffix" "q_lookup_sum_i") "stack" (2 * M + n)) (pv "r"))
       (pv "r"))]) .line
    (fun j V' σ' => V' = ("q_lookup_sum", wd (∑ i ∈ Finset.range j,
      (fs.take i).prod * (fs.drop (i + 1)).prod)) :: V₁ ∧ σ₄ = σ')
    (V := ("q_lookup_sum", wd 0) :: V₁) (σ := σ₄) (by simp) (by rintro j _ _ ⟨rfl, -⟩; rfl) (by
      rintro j hj c _ _ ⟨rfl, rfl⟩
      refine ⟨_, _, ?_, rfl, rfl⟩
      lksem [hr₁, t₄.pre j (by omega), t₄.suf j (by omega) (by omega), Finset.sum_range_succ])
  -- the lines in a row
  refine ⟨σ₄, ?_, t₄.frame⟩
  rw [othersSum_eq, hk, productsPC]
  refine .trans (semL_let _ (by exact w1)) (.trans (semL_step _ e₁) ?_)
  refine .trans (semL_store _ (by exact w1)) (.trans (semL_step _ e₂) ?_)
  refine .trans (semL_store _ (by exact w1)) (.trans (semL_step _ e₄) ?_)
  exact .trans (semL_let _ (by exact w0)) (.trans (semL_step _ e₅) rfl)

end Midfall.Proofs.Algebra.Stages
