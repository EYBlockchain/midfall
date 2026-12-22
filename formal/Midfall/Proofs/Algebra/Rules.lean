import Midfall.Ir.Sem

/-!
# Midfall.Proofs.Algebra.Rules: generic rules for facts about the meaning, for every loop count

## Purpose
The meaning `sem`/`semL` (`Midfall.Ir.Sem`) is a total function; facts about a loop's meaning for
every iteration count need an induction over `forIter`, and a way to evaluate one iteration on
symbolic values. This file gives both, once.

## Main definitions
None.

## Main statements
* `forIter_inv`: the invariant rule for `forIter` (no rejection, leave or return inside the loop).
* `forIter_exact`: the exact rule: if iteration `j` takes the state `F j` to `F (j + 1)` when `P j`,
  and rejects otherwise, then `k` iterations from `F i` end in `F (i + k)` when `P` holds on all of
  them, and reject otherwise.
* Variable-list lemmas in normal form: `vset_vset_same`, `vset_comm`, `vset_vset_vset`,
  `vset_vset4`, `vset_length`, `vset_self`, `look_vset`.
* `restoreV_cons`, `restoreV_same`, `blockRes_next`: scope exits of the meaning.
* `semL_append`, `semL_append_next`, `semL_cons_next`, `semL_single`: sequencing of the meaning.
* `semL_rangeMap`, `semL_rangeFlat`: **the meaning of an unrolled block**, for every length.
* `forCursor_sem`: **the meaning rule for a cursor loop**, from one iteration at a symbolic `j`.
* `sem_switch`, `selSw_eq`: the meaning of a `switch` is its selected arm, and which arm that is.

## Proof strategy
Induction on the number of remaining iterations; list inductions for the variable lemmas and the
unrolled blocks; `forCursor_sem` is `forIter_exact` after the loop's `init` block.

## Assumptions
None.

## References
SPEC §5.6, §18.7. Transcribed from prototype round 4b, `Proto/Code/MeanGen.lean` (which replaced
round 3's unrolling of the meaning); the sequencing, unrolled-block and cursor rules from the slice
(SPEC §18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-! ### Loops -/

/-- **Invariant rule for `forIter`** (a loop whose iterations do not reject or leave). If every
    iteration `j` in `[i, i + k)` takes a state satisfying `I j` to a normal end satisfying
    `I (j + 1)`, then `k` iterations from a state satisfying `I i` end normally in one satisfying
    `I (i + k)`. -/
theorem forIter_inv (step : Nat → Vars → Store → Res) (I : Nat → Vars → Store → Prop) :
    ∀ (k i : Nat), (∀ j, i ≤ j → j < i + k → ∀ V σ, I j V σ →
      ∃ V' σ', step j V σ = .next V' σ' ∧ I (j + 1) V' σ') →
    ∀ V σ, I i V σ → ∃ V' σ', forIter step k i V σ = .next V' σ' ∧ I (i + k) V' σ' := by
  intro k
  induction k with
  | zero => intro i _ V σ h; exact ⟨V, σ, rfl, h⟩
  | succ k ih =>
      intro i hs V σ h
      obtain ⟨V1, σ1, h1, hI1⟩ := hs i (Nat.le_refl _) (by omega) V σ h
      obtain ⟨V2, σ2, h2, hI2⟩ := ih (i + 1) (fun j hj1 hj2 => hs j (by omega) (by omega)) V1 σ1 hI1
      refine ⟨V2, σ2, ?_, by rw [show i + (k + 1) = i + 1 + k by omega]; exact hI2⟩
      simp only [forIter, h1]
      exact h2

open Classical in
/-- **Exact rule for `forIter`, with rejection.** If, for every `j` in `[i, i + k)`, iteration `j`
    from the state `(FV j, Fσ j)` ends normally at `(FV (j+1), Fσ (j+1))` when `P j` holds and
    rejects when it does not, then the `k` iterations from `(FV i, Fσ i)` end at
    `(FV (i+k), Fσ (i+k))` when `P` holds at every `j` in `[i, i + k)`, and reject otherwise. -/
theorem forIter_exact (step : Nat → Vars → Store → Res) (FV : Nat → Vars) (Fσ : Nat → Store)
    (P : Nat → Prop) [DecidablePred P] :
    ∀ (k i : Nat), (∀ j, i ≤ j → j < i + k →
      step j (FV j) (Fσ j) = if P j then Res.next (FV (j + 1)) (Fσ (j + 1)) else Res.reject) →
    forIter step k i (FV i) (Fσ i) =
      if (∀ j, i ≤ j → j < i + k → P j) then Res.next (FV (i + k)) (Fσ (i + k)) else Res.reject :=
          by
  intro k
  induction k with
  | zero =>
      intro i _
      rw [ite_eq_left (fun j h1 h2 => absurd h2 (by omega))]
      rfl
  | succ k ih =>
      intro i hs
      have h1 := hs i (Nat.le_refl _) (by omega)
      simp only [forIter, h1]
      by_cases hp : P i
      · rw [ite_eq_left hp]
        dsimp only
        rw [ih (i + 1) (fun j hj1 hj2 => hs j (by omega) (by omega))]
        by_cases hall : ∀ j, i + 1 ≤ j → j < i + 1 + k → P j
        · rw [ite_eq_left hall, ite_eq_left, show i + 1 + k = i + (k + 1) by omega]
          intro j hj1 hj2
          by_cases hji : j = i
          · subst hji; exact hp
          · exact hall j (by omega) (by omega)
        · rw [ite_eq_right hall, ite_eq_right]
          intro h
          exact hall (fun j hj1 hj2 => h j (by omega) (by omega))
      · rw [ite_eq_right hp, ite_eq_right]
        intro h
        exact hp (h i (Nat.le_refl _) (by omega))

/-! ### Variable lists in normal form -/

/-- Setting the same variable twice keeps the last value. -/
theorem vset_vset_same (V : Vars) (x : String) (a b : U256) : vset (vset V x a) x b = vset V x b :=
    by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      by_cases h : y = x
      · subst h; simp [vset]
      · simp [vset, h, ih]

/-- Setting two different variables commutes. -/
theorem vset_comm (V : Vars) (x y : String) (a b : U256) (h : x ≠ y) :
    vset (vset V x a) y b = vset (vset V y b) x a := by
  -- Strategy: (1) induction on `k`; (2) one step: if `P i` the iteration ends at `F (i+1)` and the
  -- rest is
  -- the induction hypothesis; otherwise it rejects, and so does the loop.
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      by_cases hx : z = x
      · subst hx; simp [vset, h]
      · by_cases hy : z = y
        · subst hy; simp [vset, Ne.symm h]
        · simp [vset, hx, hy, ih]

/-- **Normal form, two variables**: re-setting the inner one moves it back inside. -/
theorem vset_vset_vset (V : Vars) (x y : String) (a b c : U256) (h : x ≠ y) :
    vset (vset (vset V x a) y b) x c = vset (vset V x c) y b := by
  rw [vset_comm _ _ _ _ _ (Ne.symm h), vset_vset_same]

/-- **Normal form, three variables**: re-setting the innermost one moves it back inside. -/
theorem vset_vset4 (V : Vars) (x y z : String) (a b d c : U256) (hy : x ≠ y) (hz : x ≠ z) :
    vset (vset (vset (vset V x a) y b) z d) x c = vset (vset (vset V x c) y b) z d := by
  rw [vset_comm _ _ _ _ _ (Ne.symm hz), vset_vset_vset _ _ _ _ _ _ hy]

/-- `vset` keeps the length. -/
theorem vset_length (V : Vars) (x : String) (v : U256) : (vset V x v).length = V.length := by
  have := congrArg List.length (vset_names V x v)
  simpa using this

/-- Setting a variable to the value it has changes nothing. -/
theorem vset_self (V : Vars) (x : String) (v : U256) (h : look V x = some v) : vset V x v = V := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      rw [look_cons] at h
      by_cases hy : y = x
      · subst hy; simp at h; subst h; simp [vset]
      · simp only [hy, ite_false] at h; simp [vset, hy, ih h]

/-- Lookup after `vset`, for a bound variable. -/
theorem look_vset (V : Vars) (x y : String) (v : U256) (hx : x ∈ V.map Prod.fst) :
    look (vset V x v) y = if x = y then some v else look V y := by
  by_cases h : x = y
  · subst h; rw [ite_eq_left rfl]; exact look_vset_same V x v hx
  · rw [ite_eq_right h]; exact look_vset_ne V x y v h

/-- A bound variable's name is in the list. -/
theorem mem_of_look {V : Vars} {x : String} {v : U256} (h : look V x = some v) : x ∈ V.map
    Prod.fst :=
  List.mem_map.mpr ⟨_, look_mem h, rfl⟩

/-! ### Scope exits of the meaning -/

/-- Leaving a scope opened at `V` from `p :: W` with `W` as long as `V` drops `p`. -/
theorem restoreV_cons (V W : Vars) (p : String × U256) (h : W.length = V.length) :
    restoreV V (p :: W) = W := by
  simp [restoreV, h]

/-- `blockRes` on a normal end. -/
@[simp] theorem blockRes_next (V V' : Vars) (σ : Store) :
    blockRes V (.next V' σ) = .next (restoreV V V') σ := rfl

/-- `blockRes` on a rejection. -/
@[simp] theorem blockRes_reject (V : Vars) : blockRes V .reject = .reject := rfl

/-- Leaving a scope that added nothing. -/
theorem restoreV_same (V W : Vars) (h : W.length = V.length) : restoreV V W = W := by
  simp [restoreV, h]

/-! ### Sequencing and unrolled blocks -/

/-- **Sequencing of the meaning**: a concatenation means the first part, then, after a normal end,
    the second. Used by `semL_append_next`. -/
theorem semL_append {C : Ctx} {env : ExecEnv} {ω : Oracle} :
    ∀ (a b : List ACode) (V : Vars) (σ : Store), semL C env ω (a ++ b) V σ =
      match semL C env ω a V σ with
      | .next V' σ' => semL C env ω b V' σ'
      | r => r
  | [], b, V, σ => by simp only [List.nil_append, semL]
  | x :: a, b, V, σ => by
      simp only [List.cons_append, semL]
      cases x.sem C env ω V σ with
      | next V' σ' => exact semL_append a b V' σ'
      | «leave» => rfl
      | reject => rfl
      | returned => rfl

/-- Sequencing after a normal end of the first part. Used by every composition of meanings. -/
theorem semL_append_next {C : Ctx} {env : ExecEnv} {ω : Oracle}
    {a : List ACode} (b : List ACode)
    {V V' : Vars} {σ σ' : Store} (h : semL C env ω a V σ = .next V' σ') :
    semL C env ω (a ++ b) V σ = semL C env ω b V' σ' := by
  rw [semL_append, h]

/-- One statement with a normal end, then a list. -/
theorem semL_cons_next {C : Ctx} {env : ExecEnv} {ω : Oracle}
    {x : ACode} (cs : List ACode)
    {V V' : Vars} {σ σ' : Store} (h : x.sem C env ω V σ = .next V' σ') :
    semL C env ω (x :: cs) V σ = semL C env ω cs V' σ' := by
  simp only [semL, h]

/-- A one-statement list means what the statement means. -/
theorem semL_single {C : Ctx} {env : ExecEnv} {ω : Oracle}
    (x : ACode) (V : Vars) (σ : Store) :
    semL C env ω [x] V σ = x.sem C env ω V σ := by
  simp only [semL]; cases x.sem C env ω V σ <;> rfl

/-- **The meaning of an unrolled block** (one statement per index): if statement `k` takes the
    state `k` to the state `k+1` for every `k < m`, the `m` statements take state 0 to state `m`.
    Proved once for every `m`; used by the `x4` block's meaning. -/
theorem semL_rangeMap {C : Ctx} {env : ExecEnv} {ω : Oracle}
    (g : Nat → ACode) (FV : Nat → Vars)
    (Fσ : Nat → Store) : ∀ m,
      (∀ k < m, (g k).sem C env ω (FV k) (Fσ k) = .next (FV (k + 1)) (Fσ (k + 1))) →
      semL C env ω ((List.range m).map g) (FV 0) (Fσ 0) = .next (FV m) (Fσ m)
  | 0, _ => rfl
  | m + 1, h => by
      rw [List.range_succ, List.map_append,
        semL_append_next _ (semL_rangeMap g FV Fσ m fun k hk => h k (by omega))]
      simp only [List.map_cons, List.map_nil, semL, h m (by omega)]

/-- **The meaning of an unrolled block of groups** (several statements per index), as
    `semL_rangeMap`. Used by the truncated variant of the `x4` block. -/
theorem semL_rangeFlat {C : Ctx} {env : ExecEnv} {ω : Oracle}
    (g : Nat → List ACode)
    (FV : Nat → Vars) (Fσ : Nat → Store) : ∀ m,
      (∀ k < m, semL C env ω (g k) (FV k) (Fσ k) = .next (FV (k + 1)) (Fσ (k + 1))) →
      semL C env ω ((List.range m).flatMap g) (FV 0) (Fσ 0) = .next (FV m) (Fσ m)
  | 0, _ => rfl
  | m + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton,
        semL_append_next _ (semL_rangeFlat g FV Fσ m fun k hk => h k (by omega))]
      exact h m (by omega)

/-- `vset` past a prefix that does not bind the name. Used by the `x4` block's meaning. -/
theorem vset_append_cons (A V : Vars) (x : String) (a b : U256) (hA : ∀ p ∈ A, p.1 ≠ x) :
    vset (A ++ (x, a) :: V) x b = A ++ (x, b) :: V := by
  induction A with
  | nil => simp [vset]
  | cons p A ih =>
      obtain ⟨y, w⟩ := p
      have hy : y ≠ x := hA (y, w) (by simp)
      simp only [List.cons_append, vset, hy, ite_false]
      rw [ih (fun q hq => hA q (by simp [hq]))]

/-! ### Cursor loops -/

open Classical in
/-- **The meaning rule for a cursor loop**, the shape the coverage rule
    `Midfall.Proofs.Coverage.Acc1.forCursorF` covers:
    `for { let e := add(c, d·n) } lt(c, e) {} { body }`.

    In words: if one iteration `j < n`, from the variables `FV j` (with the loop's own bound `e`
    in front) and the store `Fσ j`, ends at the variables and store of iteration `j + 1` when
    `P j` holds and rejects otherwise, then the loop ends at `(FV n, Fσ n)` when `P` holds below
    `n`, and rejects otherwise.

    Hypotheses: `hc` (the cursor's start value), `h0V`, `h0σ` (state 0 is the start), `hlen` (no
    iteration adds a variable), `hstep` (the one iteration, at a symbolic `j`).

    What it does not say: anything about the comparison `lt(c, e)`: `hstep` is stated for the
    iteration step `iterStep`, which evaluates the condition from the variables, so `FV j` must
    hold the cursor at `p0 + d·j` with no wrap.

    Used by the advice loop's meaning (`advLoopP_sem`). -/
theorem forCursor_sem (C : Ctx) (env : ExecEnv) (ω : Oracle)
    (n d p0 : Nat) (c e : String)
    (body : Nat → List ACode) (V : Vars) (σ : Store) (FV : Nat → Vars) (Fσ : Nat → Store)
    (P : Nat → Prop) [DecidablePred P] (hc : look V c = some (BitVec.ofNat 256 p0))
    (h0V : FV 0 = V) (h0σ : Fσ 0 = σ) (hlen : ∀ j, (FV j).length = V.length)
    (hstep : ∀ j < n, iterStep (fun i W τ => blockRes W (semL C env ω (body i) W τ))
      (fun i W τ => blockRes W (semL C env ω ((fun _ => ([] : List ACode)) i) W τ)) j
      ((e, BitVec.ofNat 256 p0 + BitVec.ofNat 256 (d * n)) :: FV j) (Fσ j) =
      if P j then .next ((e, BitVec.ofNat 256 p0 + BitVec.ofNat 256 (d * n)) :: FV (j + 1))
        (Fσ (j + 1)) else .reject) :
    (ACode.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))] (.op2 .lt (.var c) (.var e))
      (fun _ => []) body).sem C env ω V σ =
      if ∀ j < n, P j then .next (FV n) (Fσ n) else .reject := by
  -- Strategy: evaluate `init`; `forIter_exact` from iteration 0; the scope exit drops `e`.
  have hl := forIter_exact _ (fun j => (e, BitVec.ofNat 256 p0 + BitVec.ofNat 256 (d * n)) :: FV j)
    Fσ P n 0 (fun j _ hj => hstep j (by omega))
  simp only [h0V, h0σ, Nat.zero_add, Nat.zero_le, true_implies, semL] at hl
  simp only [ACode.sem, semL, AExpr.eval, Op2.eval, hc, Option.getD]
  rw [hl]
  by_cases h : ∀ j < n, P j
  · rw [ite_eq_left h, ite_eq_left h]
    simp [blockRes, restoreV, hlen]
  · rw [ite_eq_right h, ite_eq_right h]
    rfl

/-! ### `switch` -/

/-- **The meaning of a `switch` whose value is `v`** is the block of the arm `v` selects. -/
theorem sem_switch (C : Ctx) (env : ExecEnv) (ω : Oracle) (e : AExpr)
    (n : Nat) (key : Nat → Nat) (arm : Nat → List ACode) (V : Vars) (σ : Store) (v : U256)
    (hv : e.eval env V σ = v) :
    (ACode.switch e n key arm).sem C env ω V σ =
      blockRes V (semL C env ω (arm (selSw n key v)) V σ) := by
  simp only [ACode.sem, hv]

/-- `selSw` picks case `j` when its key is the value and no earlier key is. -/
theorem selSw_eq (n : Nat) (key : Nat → Nat) (v : U256) (j : Nat) (hj : j < n)
    (hk : BitVec.ofNat 256 (key j) = v) (hne : ∀ i < j, BitVec.ofNat 256 (key i) ≠ v) :
    selSw n key v = j := by
  unfold selSw
  rw [List.find?_eq_some_iff_getElem.mpr]
  · rfl
  · refine ⟨by simpa using hk, j, by simpa using hj, by simp, fun i hi => ?_⟩
    simp only [List.getElem_range, Bool.not_eq_true', decide_eq_false_iff_not]
    exact hne i hi

end Midfall.Proofs.Algebra
