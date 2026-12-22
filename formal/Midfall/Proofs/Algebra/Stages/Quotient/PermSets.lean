import Midfall.Proofs.Algebra.Local
import Midfall.Proofs.Algebra.Stages.Quotient.PermLoops

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.PermSets: the product identities

## Purpose
The last kind of identities of the permutation argument, one for each set of columns: the step of
the set's product from row to row. The contract computes them with a loop over the sets around a
loop over the set's columns (`permSetsPC`). This file proves that the loops add these identities.
Layer: algebra (SPEC §10).

## Main definitions
* `permSetW`: the variables of a set, with any words for the three that hold no value.
* `setHeadPC`, `setEvalPC`, `setNextPC`: the lines of a set before and after its columns; `setPC`:
  all its lines.

## Main statements
* `deltaChunk_wd`: the constant of the planner is `δ` to the size of a set.
* `cols_spec`: the columns of a set, by number.
* `permCols_gen`: the loop over the columns.
* `permSet_adds`: one set. `permSets_adds`: **all sets.**

## Proof strategy
The loop over the columns has the invariant that the two products are over the columns so far and
that the running power is that of the next column. The statement is proved for any words in
`q_perm_start`, `q_perm_end` and `q_perm_set` (`permCols_gen`): they are used in addresses and in
the test of the loop, which the meaning does not evaluate. So the line that cuts `q_perm_end` to
the number of columns needs no reasoning about the comparison: both branches give some word.

The loop over the sets is `Adds.loop`. Its invariant: word `kDelta` of the stack region is
`β·x·δ^(chunk·s)`, and otherwise only the main accumulator has changed. The tables end below word
`kDelta`, so they are still there (`permTabs_of_eq`).

## Assumptions
None.

## Not covered
That the printed tests stop the loops after the annotated numbers of iterations, which needs the
comparison above, and that the printed addresses are those of the slots: the coverage layer.

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust: `lowering/quotient.rs:1494-1530`; the
Reference: `Midfall/Reference/Exec/Permutation.lean`, `plonk/permutation.rs:235-281`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan ThetaSlot)
open Midfall.Gen.Quotient hiding frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-- **The planner's constant is `δ` to the size of a set.** `PermPlan.deltaChunk` multiplies modulo
    the scalar field's prime; its word is the word of the field element. Used by `permSet_adds`. -/
theorem deltaChunk_wd {pp : PermPlan} {d : Fr r} (h : pp.delta = d.val) :
    BitVec.ofNat 256 pp.deltaChunk = wd (d ^ pp.chunk) := by
  unfold PermPlan.deltaChunk
  rw [wd]
  congr 1
  induction pp.chunk with
  | zero => rw [pow_zero, ZMod.val_one]; rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, ih, pow_succ, ZMod.val_mul, h]
    exact congrArg (ZMod.val (d ^ k) * ZMod.val d % ·) r_frMod.symm

/-- **The columns of a set, by their numbers.** Set `s` has the columns from `s·chunk` up to the
    next set or to the last column, and column `t` of the set is column `s·chunk + t` of the
    argument. The default `d` is not used. Used by `permCols_gen`. -/
theorem cols_spec {F : Type} (A : PermArg F) {n s : Nat} (h1 : A.vals.length = n)
    (h2 : A.sigmas.length = n) :
    (A.cols s).length = min (s * A.chunk + A.chunk) n - s * A.chunk ∧
      ∀ t (h : t < (A.cols s).length) (d : F), (A.cols s)[t] =
        ((A.vals.getD (s * A.chunk + t) d, A.sigmas.getD (s * A.chunk + t) d),
          s * A.chunk + t) := by
  have hl : (A.cols s).length = min (s * A.chunk + A.chunk) n - s * A.chunk := by
    simp [PermArg.cols, h1, h2]; omega
  refine ⟨hl, fun t h d => ?_⟩
  have h3 : s * A.chunk + t < n := by omega
  simp [PermArg.cols, h1, h2, h3]

/-- **The variables of a set**, in front of `V`: the two products `l`, `e` and the factor `d` of the
    next column's coset, and any words for the first column, the end and the set's
    number. -/
def permSetW (st en se : U256) (l e d : Fr r) (V : Vars) : Vars :=
  [("q_perm_delta_pow", wd d), ("q_perm_right", wd e), ("q_perm_left", wd l), ("q_perm_end", en),
    ("q_perm_start", st), ("q_perm_set", se)] ++ V

section Body
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {vk : VerifyingKey (Fr r) G}
  {F : Folding} {pp : PermPlan} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block, in the store. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- What the emitters are given: the addresses, and the way to fold. -/
local notation "natP" => famPlan p F

/-- **One column.** In words: with the column's value `v` and its permutation evaluation `g` in the
    tables, the lines multiply the left product by `v + β·g + γ`, the right one by `v + d + γ`, and
    `d` by `δ`. They declare three variables (`X`) and change no slot. `hd`: the variable `delta` is
    `δ`. Used by `permCols_gen`. -/
theorem permCol_sem {V0 V : Vars} (hr : look V0 "r" = some rW) (hV : PermV natP pp V0 V)
    (hd : BitVec.ofNat 256 pp.delta = wd frDelta) {σ : Store} (h : inputs σ) {j : Nat}
    {v g : Fr r} (h1 : σ (.mem "stack" j) = wd v) (h2 : σ (.mem "stack" (pp.n + j)) = wd g)
    (jw st en se : U256) (l e d : Fr r) :
    ∃ X, X.length = 3 ∧ semL C env ω (toACodeL (permColPC natP pp j))
        (("q_perm_j", jw) :: permSetW st en se l e d V) σ =
      .next (X ++ ("q_perm_j", jw) :: permSetW st en se (l * (v + rd.beta * g + rd.gamma))
        (e * (v + d + rd.gamma)) (d * frDelta) V) σ := by
  obtain ⟨r1, -, d1, -⟩ := hV.looks
  rw [hr] at r1
  rw [hd] at d1
  refine ⟨[("q_perm_s", wd g), ("q_perm_v", wd v), ("q_perm_off", Op2.shl.eval 5 jw)], rfl, ?_⟩
  simp [permColPC, permSetW, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval,
    look_cons, vset, r1, d1, named_words h, h1, h2, wd_add, wd_mul]

/-- **The loop over the columns of a set, with any words where the meaning reads no value.**

    In words: for set `s`, from any two products `a` and `b` and the power of the set's first
    column, the inner loop ends normally with the left product times every column's left factor, the
    right product times every column's right factor, and the power after the last column.

    It holds for any `st`, `en` and `se`, and for any `s`: past the last set there is no column. The
    last power is written as the number of columns done. Used by `permSet_adds`.

    Invariant (`forIter_inv`): before iteration `t` the products `L t` and `R t` are over the first
    `t` columns of the set, and the power is that of column `lo + t`. -/
theorem permCols_gen (hz : PermSizes pp permA) {V0 V : Vars}
    (hr : look V0 "r" = some rW) (hV : PermV natP pp V0 V) {σ : Store} (h : inputs σ)
    (ht : PermTabs pp permA σ) {s : Nat} (a b : Fr r) (st en se : U256) :
    let lo := s * pp.chunk
    let hi := min (lo + pp.chunk) pp.n
    let base := (vals).beta * (vals).x
    let cols := (permA).cols s
    (permColsPC natP pp s).toACode.sem C env ω
        (permSetW st en se a b (base * frDelta ^ lo) V) σ =
      .next (permSetW st en se
        (a * (cols.map fun c => c.1.1 + (vals).beta * c.1.2 + (vals).gamma).prod)
        (b * (cols.map fun c => c.1.1 + base * frDelta ^ c.2 + (vals).gamma).prod)
        (base * frDelta ^ (lo + (hi - lo))) V) σ := by
  intro lo hi base cols
  obtain ⟨hl, hc⟩ := cols_spec permA (s := s) hz.n hz.sigmas
  rw [hz.chunk] at hl hc
  have hd : BitVec.ofNat 256 pp.delta = wd frDelta := by rw [hz.delta]; rfl
  have hl' : cols.length = hi - lo := hl
  have hn : hi ≤ pp.n := Nat.min_le_right _ _
  let L : Nat → Fr r := fun t =>
    a * ((cols.take t).map fun c => c.1.1 + rd.beta * c.1.2 + rd.gamma).prod
  let R : Nat → Fr r := fun t =>
    b * ((cols.take t).map fun c => c.1.1 + base * frDelta ^ c.2 + rd.gamma).prod
  obtain ⟨V', σ', h1, ⟨w, h2⟩, h3⟩ := forIter_inv (iterStep
      (fun t W τ => blockRes W (semL C env ω (toACodeL (permColPC natP pp (lo + t))) W τ))
      (fun _ W τ => blockRes W
        (semL C env ω (toACodeL [.assign "q_perm_j" (padd (pv "q_perm_j") (pd 1))]) W τ)))
    (fun t V' σ' => (∃ w, V' = ("q_perm_j", w) ::
      permSetW st en se (L t) (R t) (base * frDelta ^ (lo + t)) V) ∧ σ' = σ) (hi - lo) 0
    (fun t _ ht' V' σ' h' => by
      obtain ⟨⟨w, rfl⟩, rfl⟩ := h'
      have h4 : t < cols.length := by omega
      have h5 : lo + t < pp.n := by omega
      obtain ⟨X, hX, e⟩ := permCol_sem (C := C) (env := env) (ω := ω) hr hV hd h
        (ht.vals _ h5) (ht.sigmas _ h5) w st en se (L t) (R t) (base * frDelta ^ (lo + t))
      refine ⟨_, _, ?_, ⟨w + 1, rfl⟩, rfl⟩
      have h6 : cols[t] = _ := hc t h4 0
      have hL : L (t + 1) = L t * ((permA).vals.getD (lo + t) 0 +
          rd.beta * (permA).sigmas.getD (lo + t) 0 + rd.gamma) := by
        simp only [L, List.take_succ_eq_append_getElem h4, h6, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, ← mul_assoc]
        rfl
      have hR : R (t + 1) = R t * ((permA).vals.getD (lo + t) 0 + base * frDelta ^ (lo + t) +
          rd.gamma) := by
        simp only [R, List.take_succ_eq_append_getElem h4, h6, List.map_append, List.prod_append,
          List.map_singleton, List.prod_singleton, ← mul_assoc]
        rfl
      rw [hL, hR, ← Nat.add_assoc, pow_succ, ← mul_assoc]
      simp only [iterStep, e, blockRes_next]
      rw [restoreV_own _ _ _ (by simp [permSetW])]
      simp [permSetW, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval,
        look_cons, vset, restoreV, Op2.eval])
    (("q_perm_j", st) :: permSetW st en se a b (base * frDelta ^ lo) V) σ
    ⟨⟨st, by simp [L, R]⟩, rfl⟩
  rw [Nat.zero_add] at h2
  subst h2 h3
  have hi' : semL C env ω (toACodeL [.letE "q_perm_j" (pv "q_perm_start")])
      (permSetW st en se a b (base * frDelta ^ lo) V) σ' =
    .next (("q_perm_j", st) :: permSetW st en se a b (base * frDelta ^ lo) V) σ' := by
    simp [permSetW, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons]
  rw [permColsPC, PCode.toACode, ACode.sem, hi']
  dsimp only
  rw [h1, blockRes_next, restoreV_cons _ _ _ (by simp [permSetW])]
  simp only [L, R, ← hl', List.take_length]
  rfl

/-- **The tables end below word `kDelta`**: a store with the same words there has the same tables.
    Used by `permSets_adds`. -/
theorem permTabs_of_eq {pp : PermPlan} {A : PermArg (Fr r)} {σ σ' : Store}
    (h : ∀ i < pp.kDelta, σ' (.mem "stack" i) = σ (.mem "stack" i)) (ht : PermTabs pp A σ) :
    PermTabs pp A σ' := by
  have k1 : pp.kCur = 2 * pp.n := rfl
  have k2 : pp.kNext = pp.kCur + pp.m := rfl
  have k3 : pp.kLast = pp.kNext + pp.m := rfl
  have k4 : pp.kDelta = pp.kLast + (pp.m - 1) := rfl
  exact ⟨fun j hj => (h _ (by omega)).trans (ht.vals j hj),
    fun j hj => (h _ (by omega)).trans (ht.sigmas j hj),
    fun j hj => (h _ (by omega)).trans (ht.cur j hj),
    fun j hj => (h _ (by omega)).trans (ht.next j hj),
    fun j hj => (h _ (by omega)).trans (ht.last j hj)⟩

/-- The lines of a set before its columns: the first column, the end, the products at `ωx` and at
    `x`, the factor of the first column's coset. Part of `permSetsPC` (`permSetsPC_parts`). -/
def setHeadPC (pp : PermPlan) (s : Nat) : List PCode :=
  [.letE "q_perm_start" (.op2 .mul (pv "q_perm_set") (pv "q_perm_chunk_len")),
   .letE "q_perm_end" (padd (pv "q_perm_start") (pv "q_perm_chunk_len")),
   .ifNZ (.op2 .gt (pv "q_perm_end") (pv "q_perm_num_cols"))
     [.assign "q_perm_end" (pv "q_perm_num_cols")] true,
   .letE "q_perm_left" (.load (tabAt "q_perm_z_next" (pv "q_perm_set")) "stack" (pp.kNext + s)),
   .letE "q_perm_right" (.load (tabAt "q_perm_z_cur" (pv "q_perm_set")) "stack" (pp.kCur + s)),
   .letE "q_perm_delta_pow" (.load (pv "q_perm_delta_base_ptr") "stack" pp.kDelta)]

/-- The identity of a set, from its two products. Part of `permSetsPC`. -/
def setEvalPC (P : NativePlan) : PCode :=
  .assign "q_perm_eval" (pmulmod
    (.op3 .addmod (pd 1) (.op2 .sub (pv "r") (.op3 .addmod (P.named "L_LAST_MPTR" P.lLast)
      (P.named "L_BLIND_MPTR" P.lBlind) (pv "r"))) (pv "r"))
    (.op3 .addmod (pv "q_perm_left") (.op2 .sub (pv "r") (pv "q_perm_right")) (pv "r"))
    (pv "r"))

/-- The factor of the next set's first column, into word `kDelta`. Part of `permSetsPC`. -/
def setNextPC (pp : PermPlan) : PCode :=
  .store (pv "q_perm_delta_base_ptr") "stack" pp.kDelta
    (pmulmod (.load (pv "q_perm_delta_base_ptr") "stack" pp.kDelta) (pv "q_perm_delta_chunk")
      (pv "r"))

/-- The lines of one set: its head, the loop over its columns, its identity, the lines that add it,
    and the factor of the next set. Part of `permSetsPC`. -/
def setPC (P : NativePlan) (pp : PermPlan) (s : Nat) : List PCode :=
  setHeadPC pp s ++ (permColsPC P pp s :: setEvalPC P ::
    (foldPC P ⟨pp.first + 1 + pp.m, some ("q_perm_set", s)⟩ "q_perm_eval" ++ [setNextPC pp]))

/-- **The loop over the sets, in named parts.** Used by `permSets_adds`. -/
theorem permSetsPC_parts (P : NativePlan) (pp : PermPlan) : permSetsPC P pp =
    [.store (pv "q_perm_delta_base_ptr") "stack" pp.kDelta
      (pmulmod (P.named "BETA_MPTR" P.beta) (P.named "X_MPTR" P.x) (pv "r")),
     cloopPC pp.m "q_perm_set" (pd pp.m) (setPC P pp)] := rfl

/-- **The lines before the columns** declare the variables of the set, with the two products and the
    factor from the tables. The first column and the end get some words; the `if` that cuts the end
    is a case distinction without a condition on the numbers. Used by `permSet_adds`. -/
theorem setHead_sem (pp : PermPlan) (C : Ctx) (env : ExecEnv) (ω : Oracle) {s : Nat} {σ : Store}
    {l e d : Fr r} (h1 : σ (.mem "stack" (pp.kNext + s)) = wd l)
    (h2 : σ (.mem "stack" (pp.kCur + s)) = wd e) (h3 : σ (.mem "stack" pp.kDelta) = wd d)
    (w : U256) (V : Vars) : ∃ st en, semL C env ω (toACodeL (setHeadPC pp s))
      (("q_perm_set", w) :: V) σ = .next (permSetW st en w l e d V) σ := by
  let V1 : Vars := ("q_perm_set", w) :: V
  let st := (PExpr.op2 .mul (pv "q_perm_set") (pv "q_perm_chunk_len")).toAExpr.eval env V1 σ
  let V2 : Vars := ("q_perm_start", st) :: V1
  let en := (padd (pv "q_perm_start") (pv "q_perm_chunk_len")).toAExpr.eval env V2 σ
  let c := PExpr.op2 .gt (pv "q_perm_end") (pv "q_perm_num_cols")
  let nc := (pv "q_perm_num_cols").toAExpr.eval env (("q_perm_end", en) :: V2) σ
  have hif : ∃ en', (PCode.ifNZ c [.assign "q_perm_end" (pv "q_perm_num_cols")] true).toACode.sem
      C env ω (("q_perm_end", en) :: V2) σ = .next (("q_perm_end", en') :: V2) σ := by
    rw [PCode.toACode, ACode.sem]
    split
    · refine ⟨nc, ?_⟩
      rw [toACodeL, toACodeL, semL_single, PCode.toACode, ACode.sem, vset, ite_eq_left rfl,
        blockRes_next, restoreV_same _ _ (by simp)]
    · exact ⟨en, rfl⟩
  obtain ⟨en', hif⟩ := hif
  refine ⟨st, en', ?_⟩
  rw [setHeadPC, toACodeL, semL_cons_next (V' := V2) (σ' := σ) _ rfl, toACodeL,
    semL_cons_next (V' := ("q_perm_end", en) :: V2) (σ' := σ) _ rfl, toACodeL,
    semL_cons_next _ hif]
  simp [permSetW, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, h1, h2, h3,
    V1, V2]

/-- **One set**, for both ways to fold. In words: with the inputs, the tables, and the factor
    `β·x·δ^(chunk·s)` in word `kDelta`, one iteration of the loop over the sets ends normally, adds
    the identity of set `s` (`setVal`) to the main sum, as number `first + 1 + m + s`, and leaves
    the factor of set `s + 1`. Only these two words change. `X`: the five variables that the
    iteration declares. Used by `permSets_adds`.

    After the last, shorter set the running power `dd` is not that of the next set; the lines do not
    use it, they multiply word `kDelta` by `δ^chunk`. -/
theorem permSet_adds (hz : PermSizes pp permA) {V0 : Vars} (hr : look V0 "r" = some rW)
    (hy : FoldScope F rd.y V0) {s : Nat} (hs : s < pp.m)
    (hn : Fits F (pp.first + 1 + pp.m + s + 1)) (w : U256) {x : Fr r}
    {V : Vars} {σ : Store} (hV : PermV natP pp V0 V) (hi : inputs σ) (ht : PermTabs pp permA σ)
    (hd : σ (.mem "stack" pp.kDelta) = wd (rd.beta * rd.x * frDelta ^ (s * pp.chunk)))
    (ha : SumAt F rd.y (pp.first + 1 + pp.m + s) x σ) :
    ∃ X V' σ', semL C env ω (toACodeL (setPC natP pp s)) (("q_perm_set", w) :: V) σ =
        .next (X ++ ("q_perm_set", w) :: V') σ' ∧
      PermV natP pp V0 V' ∧
      σ' (.mem "stack" pp.kDelta) = wd (rd.beta * rd.x * frDelta ^ ((s + 1) * pp.chunk)) ∧
      SumAt F rd.y (pp.first + 1 + pp.m + s + 1)
        (x * rd.y + (permA).setVal ((permA).zs.getD s (0, 0, none)) s) σ' ∧
      ∀ k, ¬ (numerW k ∨ k = .mem "stack" pp.kDelta) → σ' k = σ k := by
  -- Strategy: five parts in a row: the lines before the columns (`e₁`), the columns (`e₂`), the
  -- value (`e₃`), the fold (`e₄`), the next factor (`e₅`).
  let z := (permA).zs.getD s (0, 0, none)
  let v := (permA).setVal z s
  let L := ((permA).cols s).map fun c => c.1.1 + rd.beta * c.1.2 + rd.gamma
  let R := ((permA).cols s).map fun c => c.1.1 + rd.beta * rd.x * frDelta ^ c.2 + rd.gamma
  obtain ⟨st, en, e₁⟩ := setHead_sem pp C env ω (ht.next s hs) (ht.cur s hs) hd w V
  have e₂ := permCols_gen (C := C) (env := env) (ω := ω) hz hr hV hi ht (s := s) z.2.1 z.1 st en
    w
  dsimp only at e₂
  generalize frDelta ^ (s * pp.chunk + (min (s * pp.chunk + pp.chunk) pp.n -
    s * pp.chunk)) = dd at e₂
  let W := permSetW st en w (z.2.1 * L.prod) (z.1 * R.prod) (rd.beta * rd.x * dd)
  obtain ⟨r1, -, -, -⟩ := hV.looks
  have hV' := hV.set_eval (wd v)
  obtain ⟨r2, y2, -, d2⟩ := hV'.looks
  rw [hr] at r1 r2
  rw [deltaChunk_wd hz.delta, show (permA).delta = frDelta from rfl] at d2
  have e₃ : (setEvalPC natP).toACode.sem C env ω (W V) σ =
      .next (W (vset V "q_perm_eval" (wd v))) σ := by
    have hv : v = (1 - (lg.lLast + lg.lBlind)) * (z.2.1 * L.prod - z.1 * R.prod) := rfl
    simp [W, permSetW, setEvalPC, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons,
      vset, r1, named_words hi, one_wd, wd_sub, wd_add, wd_mul, hv]
  obtain ⟨σ₁, e₄, a₁, f₁⟩ := familyFold_adds C env ω (natP).toMainMap
    (s := ⟨pp.first + 1 + pp.m, some ("q_perm_set", s)⟩) (n := pp.first + 1 + pp.m + s)
    (V := W (vset V "q_perm_eval" (wd v))) (v := "q_perm_eval") (y := rd.y) (e := v)
    (by simpa [W, permSetW, look_cons] using r2)
    (hy.of_look (by simpa [W, permSetW, look_cons] using y2))
    (by simp [W, permSetW, look_cons, hV.look_eval]) (.refl ..) hn ha
  have hd₁ := (f₁ (.mem "stack" pp.kDelta) (by simp)).trans hd
  have e₅ : (setNextPC pp).toACode.sem C env ω (W (vset V "q_perm_eval" (wd v))) σ₁ =
      .next (W (vset V "q_perm_eval" (wd v))) (σ₁.set (.mem "stack" pp.kDelta)
        (wd (rd.beta * rd.x * frDelta ^ ((s + 1) * pp.chunk)))) := by
    simp [W, permSetW, setNextPC, PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons,
      r2, d2, hd₁, wd_mul, Nat.succ_mul, pow_add, mul_assoc]
  refine ⟨[("q_perm_delta_pow", wd (rd.beta * rd.x * dd)), ("q_perm_right", wd (z.1 * R.prod)),
    ("q_perm_left", wd (z.2.1 * L.prod)), ("q_perm_end", en), ("q_perm_start", st)],
    vset V "q_perm_eval" (wd v), σ₁.set (.mem "stack" pp.kDelta)
      (wd (rd.beta * rd.x * frDelta ^ ((s + 1) * pp.chunk))), ?_, hV', ite_eq_left rfl,
    a₁.scratch fun k hk => ite_eq_right (hk _), fun k hk => ?_⟩
  · rw [setPC, toACodeL_append, semL_append, e₁]
    dsimp only
    refine (semL_cons_next _ e₂).trans ((semL_cons_next _ e₃).trans ?_)
    rw [toACodeL_append, foldPC, semL_append, e₄]
    exact semL_cons_next [] e₅
  · rw [not_or] at hk
    exact (ite_eq_right hk.2).trans (f₁ k hk.1)

/-- **The product identities**, one for each set, for both ways to fold.

    In words: from the variables after the boundary, and a store with the inputs and the five
    tables, the lines end normally and add `setVal` for every set, in the order of the sets, as
    identities `first + 1 + m + s`. Beside the main accumulator only word `kDelta` of the stack
    region changes. Used by `permBody_folds`.

    Strategy: the first line gives the invariant for set 0; then `Adds.loop` with `permSet_adds`. -/
theorem permSets_adds (hz : PermSizes pp permA) (hn : Fits F (pp.first + 1 + pp.m + pp.m))
    {V0 : Vars} (hr : look V0 "r" = some rW) (hy : FoldScope F rd.y V0) :
    Folds F rd.y (fun k => numerW k ∨ k = .mem "stack" pp.kDelta)
      (fun σ => inputs σ ∧ PermTabs pp permA σ) (fun _ => True) (pp.first + 1 + pp.m)
      ((permA).zs.zipIdx.map fun z => (permA).setVal z.1 z.2)
      (PermV natP pp V0) (PermV natP pp V0)
      (semL C env ω (toACodeL (permSetsPC natP pp))) := by
  intro x V σ hV hi ha
  obtain ⟨hi, ht⟩ := hi
  let W : Slot → Prop := fun k => numerW k ∨ k = .mem "stack" pp.kDelta
  let v : Nat → Fr r := fun s => (permA).setVal ((permA).zs.getD s (0, 0, none)) s
  obtain ⟨r1, -, -, -⟩ := hV.looks
  rw [hr] at r1
  let σ₀ := σ.set (.mem "stack" pp.kDelta) (wd (rd.beta * rd.x))
  have e₀ : (PCode.store (pv "q_perm_delta_base_ptr") "stack" pp.kDelta
      (pmulmod ((natP).named "BETA_MPTR" (natP).beta) ((natP).named "X_MPTR" (natP).x)
        (pv "r"))).toACode.sem C env ω V σ = .next V σ₀ := by
    simp [PCode.toACode, ACode.sem, PExpr.toAExpr, AExpr.eval, r1, named_words hi, wd_mul, σ₀]
  have f₀ : ∀ k, ¬ W k → σ₀ k = σ k := fun k hk =>
    ite_eq_right fun h => hk (.inr h)
  have hv : ((permA).zs.zipIdx.map fun z => (permA).setVal z.1 z.2) =
      (List.range pp.m).map v := by
    rw [← hz.m]
    refine List.ext_getElem (by simp) fun t h1 h2 => ?_
    simp at h1
    simp [v, h1]
  obtain ⟨V', σ', e, h1, -, h3, h4⟩ := Adds.loop (step := fun x v : Fr r => x * rd.y + v)
    (rep := SumAt F rd.y) C env ω (W := W) (N := pp.m)
    (n₀ := pp.first + 1 + pp.m) (i := "q_perm_set") (e := pd 0)
    (c := .op2 .lt (pv "q_perm_set") (pd pp.m)) (lay := .line) (body := setPC natP pp)
    (Inv := fun s σ' => σ' (.mem "stack" pp.kDelta) =
      wd (rd.beta * rd.x * frDelta ^ (s * pp.chunk)) ∧ ∀ k, ¬ W k → σ' k = σ k)
    (v := v) (I := PermV natP pp V0) (fun V hV => hV.length)
    (fun s hs w x V σ₁ hV hf ha => by
      obtain ⟨hd, hf⟩ := hf
      have hi₁ : inputs σ₁ := quotIn_stable' p _ (W := W) (by simp [W, numerW]) σ σ₁ hf hi
      have ht₁ := permTabs_of_eq (fun i hi => hf (.mem "stack" i) (by simp [W, numerW]; omega)) ht
      obtain ⟨X, V', σ₂, e, g1, g2, g3, g4⟩ := permSet_adds (C := C) (env := env) (ω := ω) hz hr
        hy hs (hn.le (by omega)) w hV hi₁ ht₁ hd ha
      exact ⟨X, V', σ₂, e, g1, ⟨g2, fun k hk => (g4 k hk).trans (hf k hk)⟩, g3, g4⟩)
    (σ := σ₀) hV ⟨by simp [σ₀, Store.set], f₀⟩ (ha.scratch fun k hk => ite_eq_right (hk _))
  · refine ⟨V', σ', ?_, h1, trivial, ?_, fun k hk => (h4 k hk).trans (f₀ k hk)⟩
    · rw [permSetsPC_parts, toACodeL, semL_cons_next _ e₀, toACodeL, toACodeL, semL_single]
      exact e
    · rw [hv, List.length_map, List.length_range]; exact h3

end Body

end Midfall.Proofs.Algebra.Stages
