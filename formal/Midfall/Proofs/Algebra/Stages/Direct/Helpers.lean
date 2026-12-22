import Midfall.Gen.Plan.Direct.Functions
import Midfall.Proofs.Algebra.Stages.Direct.Tree
import Midfall.Proofs.Algebra.Stages.Opening.Rules
import Midfall.Proofs.Quotient.Direct.Recognize

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Helpers: the helpers compute their sums

## Purpose
The direct quotient has three helpers: a sum over a vector, a sum over a table of products, and the
function that makes such a table. This file proves what their bodies do. Layer: algebra (SPEC §10).

## Main definitions
* `entry`: entry `k` of a table of products.

## Main statements
* `sumPF_sig`, `degreePF_sig`, `productPF_sig`: how the helpers are declared.
* `dot_sem`: the lines for `s := ∑ c_i · x_i`.
* `sumBody_sem`, `degreeBody_sem`: **the helper returns the sum**, and writes nothing.
* `productBody_sem`: **the helper writes the table of products** (`tableDen`), and nothing else.

## Proof strategy
The first line of a helper is never taken, because its first operand is an address and not 0
(`barrier_sem`). The next line reads the modulus. Then a sum is one induction over its terms
(`dot_sem`), and the table is an invariant over its entries (`semL_up`): the first `k` entries are
written, and all other words are as before.

The number of terms may be 0. Then `s` keeps the value 0 that it has at the start; a table with an
empty vector has only such sums.

## Assumptions
The words that the operands name are in memory, `msm[1]` is the modulus, and the first operand is
not 0.

## Not covered
That the calls of the gates name the right words: `Stages/Direct/Store.lean`.

## References
`Midfall/Gen/Plan/Direct/Tree.lean` (`sumBody`, `degreeBody`),
`Midfall/Gen/Plan/Direct/Functions.lean` (`productBody`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Assumptions (r)

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r}

/-! ### The first lines -/

/-- **The first line of a helper is not taken**: its operand is not 0. -/
theorem barrier_sem {x : String} (rets : List String) (f : String) (args : List String) {V : Vars}
    {w : U256} (h : look V x = some w) (hw : w ≠ 0) (cs : List PCode) (σ : Store) :
    semL C env ω (toACodeL (barrierPC x rets f args :: cs)) V σ =
      semL C env ω (toACodeL cs) V σ := by
  have : (barrierPC x rets f args).toACode.sem C env ω V σ = .next V σ := by
    simp only [barrierPC, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, h, Op1.eval,
      Option.getD_some]
    rw [ite_eq_right (by simpa [b2w] using hw)]
  rw [toACodeL, semL_cons_next _ this]

/-- The line that reads the modulus. -/
theorem loadR_sem (x : String) (V : Vars) {σ : Store} (hr : σ (.mem "msm" 1) = rW)
    (cs : List PCode) : semL C env ω (toACodeL (loadR D x :: cs)) V σ =
      semL C env ω (toACodeL cs) ((x, rW) :: V) σ := by
  have : (loadR D x).toACode.sem C env ω V σ = .next ((x, rW) :: V) σ := by
    simp [loadR, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, hr]
  rw [toACodeL, semL_cons_next _ this]

/-! ### Sums -/

/-- The value of a load does not depend on its address. -/
theorem wordPX_eval (a : String) (i : Nat) (q : RegionName) (n : Nat) (W : Vars) (σ : Store) :
    (wordPX a i q n).toAExpr.eval env W σ = σ (.mem q n) := by
  simp [wordPX, PExpr.toAExpr, AExpr.eval]

/-- The value of a word of the key's table is written at the load. -/
theorem romPX_eval (a : String) (i : Nat) (c : Scal) (W : Vars) (σ : Store) :
    (romPX a i c.val).toAExpr.eval env W σ = wd c := by
  simp [romPX, PExpr.toAExpr, AExpr.eval, wd]

/-- **The lines `s := ∑ c_i · x_i`** set the variable `s` to the sum; without a term there is no
    line.

    `f` gives the two factors of the term `x`; `u x` and `v x` are their values. -/
theorem dot_sem {A : Type} (f : A → PExpr × PExpr) (u v : A → Scal) {V : Vars} {σ : Store}
    (hr : look V "r" = some rW) (hs : "s" ∈ V.map Prod.fst) (l : List A)
    (h : ∀ x ∈ l, ∀ W, (f x).1.toAExpr.eval env W σ = wd (u x) ∧
      (f x).2.toAExpr.eval env W σ = wd (v x)) :
    semL C env ω (toACodeL (dotPC (l.map f))) V σ =
      .next (if l = [] then V else vset V "s" (wd (l.map fun x => u x * v x).sum)) σ := by
  -- Strategy: the first term by itself; then induction with the sum so far in `s`.
  have go : ∀ (l : List A) (n : Nat) (acc : Scal), (∀ x ∈ l, ∀ W,
      (f x).1.toAExpr.eval env W σ = wd (u x) ∧ (f x).2.toAExpr.eval env W σ = wd (v x)) →
      semL C env ω (toACodeL (((l.map f).zipIdx (n + 1)).map fun t =>
        let m := pmulmod t.1.1 t.1.2 (pv "r")
        .assign "s" (if t.2 = 0 then m else Qvm.paddmod (pv "s") m (pv "r"))))
          (vset V "s" (wd acc)) σ =
        .next (vset V "s" (wd (acc + (l.map fun x => u x * v x).sum))) σ := by
    intro l
    induction l with
    | nil => intro n acc _; simp [toACodeL, semL]
    | cons x l ih =>
        intro n acc h
        obtain ⟨h1, h2⟩ := h x (by simp) (vset V "s" (wd acc))
        have e : (PCode.assign "s" (Qvm.paddmod (pv "s") (pmulmod (f x).1 (f x).2 (pv "r"))
          (pv "r"))).toACode.sem C env ω (vset V "s" (wd acc)) σ =
            .next (vset V "s" (wd (acc + u x * v x))) σ := by
          simp only [PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, h1, h2,
            look_vset_same V "s" _ hs, look_vset_ne V "s" "r" _ (by decide), hr, Option.getD_some,
            wd_mul, wd_add, vset_vset_same]
        simp only [List.map_cons, List.zipIdx_cons, Nat.succ_ne_zero, ite_false, toACodeL]
        rw [semL_cons_next _ e]
        refine (ih (n + 1) _ fun y hy => h y (by simp [hy])).trans ?_
        rw [List.sum_cons, add_assoc]
  cases l with
  | nil => simp [dotPC, toACodeL, semL]
  | cons x l =>
      obtain ⟨h1, h2⟩ := h x (by simp) V
      have e : (PCode.assign "s" (pmulmod (f x).1 (f x).2 (pv "r"))).toACode.sem C env ω V σ =
          .next (vset V "s" (wd (u x * v x))) σ := by
        simp only [PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, h1, h2, hr,
          Option.getD_some, wd_mul]
      simp only [dotPC, List.map_cons, List.zipIdx_cons, ite_true, toACodeL]
      rw [semL_cons_next _ e]
      refine (go l 0 _ fun y hy => h y (by simp [hy])).trans ?_
      simp

/-! ### The helpers that return a value -/

/-- How `sum_exprs` is declared. -/
theorem sumPF_sig (n : Nat) : ∃ b, (sumPF D n).sig.2 = ⟨["coeffs", "exprs"], ["s"], b⟩ := ⟨_, rfl⟩

/-- How `sum_exprs_by_degree` is declared. -/
theorem degreePF_sig (n : Nat) : ∃ b, (degreePF D n).sig.2 = ⟨["coeffs", "t"], ["s"], b⟩ := ⟨_, rfl⟩

/-- How `pair_wise_prod_by_degree` is declared. -/
theorem productPF_sig (n : Nat × Nat) :
    ∃ b, (productPF D n).sig.2 = ⟨["t", "xs", "ys"], [], b⟩ := ⟨_, rfl⟩

/-- **The body of `sum_exprs` returns `∑ cs[i] · v i`**, for a vector whose limb `i` has the value
    `v i` and is the word `at i`. It writes nothing.

    `a₁` and `a₂` are the operands. Only that `a₁` is not 0 matters: the words that are read are
    given with the loads. -/
theorem sumBody_sem {cs : List Scal} {at' : Nat → RegionName × Nat} {v : Nat → Scal} {σ : Store}
    (hr : σ (.mem "msm" 1) = rW)
    (hv : ∀ i < cs.length, σ (.mem (at' i).1 (at' i).2) = wd (v i)) {a₁ a₂ : U256} (h : a₁ ≠ 0) :
    let V := [("coeffs", a₁), ("exprs", a₂), ("s", 0)]
    blockRes V (semL C env ω (toACodeL (sumBody D cs at')) V σ) =
      .next [("coeffs", a₁), ("exprs", a₂), ("s", wd (cs.zipIdx.map fun c => c.1 * v c.2).sum)]
        σ := by
  dsimp only
  rw [sumBody, barrier_sem _ _ _ (w := a₁) (by simp [look_cons]) h, loadR_sem _ _ hr,
    dot_sem (fun c => (romPX "coeffs" c.2 c.1.val,
      wordPX "exprs" c.2 (at' c.2).1 (at' c.2).2)) (·.1) (fun c => v c.2) (by simp [look_cons])
      (by simp) cs.zipIdx fun c hc W => ⟨romPX_eval .., by
        rw [wordPX_eval]; exact hv _ (by have := (List.mem_zipIdx hc).2.1; omega)⟩]
  cases cs with
  | nil => simp [restoreV]; simp [wd]
  | cons c cs => simp [restoreV, vset]

/-- **The body of `sum_exprs_by_degree` returns `∑ cs[t] · v t`**, for a table whose entry `t` has
    the value `v t` and is the word `msm[at t]`. It writes nothing. -/
theorem degreeBody_sem {cs : List Scal} {at' : Nat → Nat} {v : Nat → Scal} {σ : Store}
    (hr : σ (.mem "msm" 1) = rW) (hv : ∀ i < cs.length, σ (.mem "msm" (at' i)) = wd (v i))
    {a₁ a₂ : U256} (h : a₁ ≠ 0) :
    let V := [("coeffs", a₁), ("t", a₂), ("s", 0)]
    blockRes V (semL C env ω (toACodeL (degreeBody D cs at')) V σ) =
      .next [("coeffs", a₁), ("t", a₂), ("s", wd (cs.zipIdx.map fun c => c.1 * v c.2).sum)]
        σ := by
  dsimp only
  rw [degreeBody, barrier_sem _ _ _ (w := a₁) (by simp [look_cons]) h, loadR_sem _ _ hr,
    dot_sem (fun c => (romPX "coeffs" c.2 c.1.val, wordPX "t" c.2 "msm" (at' c.2))) (·.1)
      (fun c => v c.2) (by simp [look_cons])
      (by simp) cs.zipIdx fun c hc W => ⟨romPX_eval .., by
        rw [wordPX_eval]; exact hv _ (by have := (List.mem_zipIdx hc).2.1; omega)⟩]
  cases cs with
  | nil => simp [restoreV]; simp [wd]
  | cons c cs => simp [restoreV, vset]

/-! ### The table of products -/

/-- **Entry `k` of the table of products** of two vectors with the values `a` and `b`. -/
def entry (a b : Nat → Scal) (nx ny k : Nat) : Scal :=
  ((pairsAt nx ny k).map fun q => a q.1 * b q.2).sum

/-- It is the entry of the program's table. -/
theorem entry_tableDen (ρ : Read → Scal) (x y : Limbs Scal) (k : Nat) :
    entry (x.den ρ) (y.den ρ) x.len y.len k = tableDen ρ x y k := by
  simp [entry, pairsAt, tableDen, List.map_map, Function.comp_def]

/-- Only a table with an empty vector has an entry without products. -/
theorem pairsAt_ne_nil {nx ny k : Nat} (h : k < nx + ny - 1) (hx : nx ≠ 0) (hy : ny ≠ 0) :
    pairsAt nx ny k ≠ [] := by
  have : (min k (nx - 1), k - min k (nx - 1)) ∈ pairsAt nx ny k := by
    simp only [pairsAt, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨_, ⟨by omega, by omega⟩, rfl⟩
  exact List.ne_nil_of_mem this

/-- **The body of `pair_wise_prod_by_degree` writes the table of products.**

    In words: let the two vectors have the values `a` and `b` in the words `xs` and `ys`, and let no
    word of the table be one of theirs or `msm[1]`, where the modulus is. Then the body ends
    normally, entry `k` of the table is `∑ a i · b j` over `i + j = k`, and no other word has
    changed. -/
theorem productBody_sem {nx ny : Nat} {ts : Nat → Nat} {xs ys : Nat → RegionName × Nat}
    {a b : Nat → Scal} {σ : Store} (hr : σ (.mem "msm" 1) = rW)
    (hx : ∀ i < nx, σ (.mem (xs i).1 (xs i).2) = wd (a i))
    (hy : ∀ i < ny, σ (.mem (ys i).1 (ys i).2) = wd (b i))
    (hi : ∀ j k, ts j = ts k → j = k)
    (dx : ∀ k < nx + ny - 1, ∀ i < nx, xs i ≠ ("msm", ts k))
    (dy : ∀ k < nx + ny - 1, ∀ i < ny, ys i ≠ ("msm", ts k)) {a₁ a₂ a₃ : U256} (h : a₁ ≠ 0) :
    ∃ σ', let V := [("t", a₁), ("xs", a₂), ("ys", a₃)]
      blockRes V (semL C env ω (toACodeL (productBody D nx ny ts xs ys)) V σ) = .next V σ' ∧
      (∀ k < nx + ny - 1, σ' (.mem "msm" (ts k)) = wd (entry a b nx ny k)) ∧
      ∀ s, (∀ k < nx + ny - 1, s ≠ .mem "msm" (ts k)) → σ' s = σ s := by
  -- Strategy: the invariant of `semL_up`: `s` has some value, 0 if a vector is empty; the first
  -- `k` entries are written; no other word has changed, the words of the vectors among them.
  dsimp only
  rw [productBody, barrier_sem _ _ _ (w := a₁) (by simp [look_cons]) h, loadR_sem _ _ hr,
    toACodeL, semL_cons_next _ (V' := ("s", 0) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)])
      (σ' := σ) (by simp [PCode.toACode, ACode.sem]), toACodeL_flatMap]
  obtain ⟨V', σ', e, ⟨w, rfl, -⟩, h1, h2⟩ := semL_up (C := C) (env := env) (ω := ω)
    (fun k => toACodeL
      (let ps := pairsAt nx ny k
      let sum := dotPC (ps.map fun q => (wordPX "xs" q.1 (xs q.1).1 (xs q.1).2,
        wordPX "ys" q.2 (ys q.2).1 (ys q.2).2))
      Qvm.prePC [c' s!"T[{k}] = {" + ".intercalate (ps.map fun q => s!"xs[{q.1}]*ys[{q.2}]")}"] sum
        ++ [.store (if k = 0 then pv "t" else padd (pv "t") (pm (32 * k))) "msm" (ts k) (pv "s")]))
    (fun k V τ => (∃ w, V = ("s", w) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)] ∧
        (nx = 0 ∨ ny = 0 → w = 0)) ∧
      (∀ j < k, τ (.mem "msm" (ts j)) = wd (entry a b nx ny j)) ∧
      ∀ s, (∀ j < k, s ≠ .mem "msm" (ts j)) → τ s = σ s)
    (nx + ny - 1) (fun k hk V τ ⟨⟨w, hV, hw⟩, h1, h2⟩ => by
      subst hV
      have e := dot_sem (C := C) (env := env) (ω := ω)
        (V := ("s", w) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)]) (σ := τ)
        (fun q : Nat × Nat => (wordPX "xs" q.1 (xs q.1).1 (xs q.1).2,
          wordPX "ys" q.2 (ys q.2).1 (ys q.2).2)) (fun q => a q.1) (fun q => b q.2)
        (by simp [look_cons]) (by simp) (pairsAt nx ny k) fun q hq W => by
          simp only [pairsAt, List.mem_map, List.mem_filter, List.mem_range,
            decide_eq_true_eq] at hq
          obtain ⟨i, ⟨h3, h4, h5⟩, rfl⟩ := hq
          refine ⟨?_, ?_⟩
          · rw [wordPX_eval, h2 _ fun j hj he => dx j (by omega) i h3 (by
              simp only [Slot.mem.injEq] at he; exact Prod.ext he.1 he.2), hx i h3]
          · rw [wordPX_eval, h2 _ fun j hj he => dy j (by omega) (k - i) h5 (by
              simp only [Slot.mem.injEq] at he; exact Prod.ext he.1 he.2), hy _ h5]
      refine ⟨("s", wd (entry a b nx ny k)) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)],
        τ.set (.mem "msm" (ts k)) (wd (entry a b nx ny k)), ?_, ⟨_, rfl, fun h0 => ?_⟩,
        fun j hj => ?_, fun s hs => ?_⟩
      · dsimp only
        rw [toACodeL_append, Qvm.toACodeL_prePC, semL_append_next _ e]
        have h3 : (if pairsAt nx ny k = [] then
            ("s", w) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)]
            else vset (("s", w) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)]) "s"
              (wd ((pairsAt nx ny k).map fun q => a q.1 * b q.2).sum)) =
            ("s", wd (entry a b nx ny k)) :: ("r", rW) :: [("t", a₁), ("xs", a₂), ("ys", a₃)] := by
          split
          · next h3 =>
              have h0 : nx = 0 ∨ ny = 0 := by
                by_contra hc
                exact pairsAt_ne_nil hk (fun h => hc (.inl h)) (fun h => hc (.inr h)) h3
              rw [hw h0, entry, h3]; simp [wd]
          · simp [vset, entry]
        rw [h3]
        simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons]
      · have h3 : pairsAt nx ny k = [] := by
          simp only [pairsAt, List.map_eq_nil_iff, List.filter_eq_nil_iff, List.mem_range,
            decide_eq_true_eq]
          omega
        simp [entry, h3, wd]
      · by_cases hjk : j = k
        · subst hjk; simp [Store.set]
        · have : ts j ≠ ts k := fun h => hjk (hi j k h)
          simpa [Store.set, this] using h1 j (by omega)
      · simpa [Store.set, hs k (by omega)] using h2 s fun j hj => hs j (by omega))
    _ σ ⟨⟨0, rfl, fun _ => rfl⟩, fun j hj => absurd hj (by omega), fun _ _ => rfl⟩
  exact ⟨σ', by rw [e]; simp [restoreV], h1, h2⟩

end

end Midfall.Proofs.Algebra.Stages.Direct
