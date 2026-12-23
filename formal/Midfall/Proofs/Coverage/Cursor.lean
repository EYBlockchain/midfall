import Midfall.Proofs.Coverage.Frame

/-!
# Midfall.Proofs.Coverage.Cursor: the rule for cursor loops

## Purpose
Most loops of the generated verifier have one shape: a cursor `c` advances by a fixed stride `d`
until it reaches a bound `e := add(c, d·n)` computed once in the loop's `init` block,

```yul
for { let e := add(c, d·n) } lt(c, e) { post } { body }
```

This file proves, once, the parts of a coverage triple (SPEC §5.8) that every such loop shares: the
start of the loop, the condition at every iteration and at the exit, and the names the body does
not assign. What is left per loop is one exact evaluation of the check of the body (and of the
post block) at a symbolic iteration `j`, the values of the cursors after it, and the slot set.
The rule carries a flag list `F`: names that are flags at every loop head (a failure flag that
the body updates, `success := and(success, …)`), so that a loop can keep a failure flag as its
invariant and be followed by the test of that flag and by `return` (PLAN §3, decision 46: one
loop rule, the flag-free case an instance). Layer: coverage (SPEC §3, §11).

## Main definitions
* `cursorQ S c e p0 d n N E Dj F j`: the lower bound at the head of iteration `j`, with the flags
  `F`.

## Main statements
* `lt_eval_ofNat`: `lt` on two literals below `2^256` is the comparison of the numbers.
* `look_entries_keepK`: a value read from "the entries `E`, then what `S` keeps outside `N`" is
  one `S` knows, when every entry of `E` is.
* `Acc1.forCursorPostF`: **the cursor-loop rule**, with a post block and the flag list `F`.
* `Acc1.forCursorF`: the same with an empty post block.
* `Acc1.forCursorPost`, `Acc1.forCursor`: the two at `F = []`, from any state above `S`, with no
  flag obligation.

## Proof strategy
`Acc1.forN` with the head bounds `T j := cursorQ … F j` and, after the body, the exact state the
check reaches (chosen from the hypothesis `hstep`). The start is one evaluation of the `let`,
which keeps the flags `F` because they are names of `S`'s scope and the bound's name is fresh;
the condition is `lt` on the two known words `p0 + d·j` and `p0 + d·n`, which is `j < n` because
`p0 + d·n < 2^256` and `0 < d`. The step from the exact state after the post block back to
`cursorQ … (j+1)` takes the cursor, the entries and the flags from `hstep`, and every other name
from the frame lemma (`check_frame`) applied to the body and the post block in turn. The exit
restricts the flags to `S`'s scope, which keeps them all.

## Assumptions
None.

## References
SPEC §5.8 ("Making a triple cheaper"), §11, §18.8; PLAN §3 decision 46. Used by
`Midfall.Proofs.Coverage.adv_loop`, `Midfall.Examples.inst_loop` and `Midfall.Examples.fl_loop`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering
open YulSemantics.SyntaxEq

/-- **The lower bound at the head of iteration `j` of a cursor loop.** The scope has the bound's
    name `e`; the tested cursor `c` is known to be `p0 + d·j`, the bound `p0 + d·n`; the other
    loop names are known as `E j` says; every name outside `N` keeps what `S` knows; the
    meaningful slots are `Dj j`; not clean, with the flags `F`. -/
@[st_simp] def cursorQ (S : SState) (c e : String) (p0 d n : Nat) (N : List String)
    (E : Nat → List (String × U256)) (Dj : Nat → DSet) (F : List String) (j : Nat) : SState :=
  { ns := e :: S.ns,
    K := (c, BitVec.ofNat 256 (p0 + d * j)) :: (e, BitVec.ofNat 256
      (p0 + d * n)) :: E j ++ keepK N S, D := Dj j, clean := false, flags := F }

/-- `lt` on two literals below `2^256` is the comparison of the numbers. Used by
    `Acc1.forCursorPost` for the loop condition, and by `Midfall.Examples.ParamInst`. -/
theorem lt_eval_ofNat (a b : Nat) (ha : a < 2 ^ 256) (hb : b < 2 ^ 256) :
    Op2.lt.eval (BitVec.ofNat 256 a) (BitVec.ofNat 256 b) = b2w (decide (a < b)) := by
  simp [Op2.eval, BitVec.ult_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
      Nat.mod_eq_of_lt hb]

/-- `lt` of two known numbers. -/
theorem stat_lt {K : List (String × U256)} {a b : AExpr} {x y : Nat}
    (ha : a.stat K = some (BitVec.ofNat 256 x))
    (hb : b.stat K = some (BitVec.ofNat 256 y)) (hx : x < 2 ^ 256) (hy : y < 2 ^ 256) :
    (AExpr.op2 .lt a b).stat K = some (b2w (decide (x < y))) := by
  simp only [AExpr.stat, ha, hb, lt_eval_ofNat _ _ hx hy]

/-- A value read from "entries `E`, then what `S` keeps outside `N`" is a value `S` knows of a
    name in its scope, provided every entry of `E` is one. Used by `Acc1.forCursorPost` for the
    start of the loop. -/
theorem look_entries_keepK {E : List (String × U256)} {N : List String} {S : SState} {y : String}
    {v : U256} (hE : ∀ p ∈ E, p.1 ∈ S.ns ∧ look S.K p.1 = some p.2)
    (h : look (E ++ keepK N S) y = some v) : y ∈ S.ns ∧ look S.K y = some v := by
  cases hy : look E y with
  | none =>
      rw [Lowering.look_append_none hy, look_keepK] at h
      split at h
      · exact ⟨‹_ ∧ _›.2, h⟩
      · cases h
  | some w =>
      rw [Lowering.look_append_some hy] at h
      cases h
      exact hE _ (look_mem hy)

/-- **The cursor-loop rule, with a post block and a flag list.**
    `for { let e := add(c, d·n) } lt(c, e) { post j } { body j }` is accepted from every state
    above `S` made unclean with the flags `F`, and ends above the bound of iteration `n`
    restricted to `S`'s scope, still with the flags `F`, provided that, for each iteration
    `j < n`, the check of the body from the bound `j` and then of the post block succeed without
    a leave exit and end in a state with the loop's scope that knows `c` advanced by `d`, knows
    the entries `E (j+1)`, holds the slots `Dj (j+1)` meaningful, and still has every name of `F`
    as a flag (or is clean).

    Hypotheses: `herase` (every iteration erases to the same Yul); `hc`, `he`, `hKc` (the cursor
    is in scope with known value `p0`, the bound's name is fresh); `hov`, `hd` (the comparison
    `p0 + d·j < p0 + d·n` is exact and means `j < n`); `hEN`, `hE0`, `hD0` (the entries are for
    loop names in scope and hold at the start, as do the slots `Dj 0`); `hA` (the body and post
    block assign only loop names, never the bound); `hFs` (the flags are names of `S`'s scope:
    the `let` of the bound would drop a flag of its own name, and the exit drops flags outside
    the scope); `hstep` (the one exact evaluation per iteration, whose last conjunct is the flag
    invariant). "Every other name keeps its value" is discharged once, by `check_frame`.

    Why `0 < d`: with a zero stride the condition is false at the first iteration whatever `n`
    is, so the loop would not run `n` times.

    What it does not say: anything about a body or post block with a leave exit; anything about
    a loop whose bound is not computed from the cursor in the `init` block; anything about a
    start state that is clean (a clean start is above an unclean one with any flags, so the rule
    applies, but it promises only an unclean end).

    At `F = []` it is `Acc1.forCursorPost`. Used by `Acc1.forCursorF`, `Acc1.forCursorPost` and
    `Midfall.Examples.fl_loop`. -/
theorem Acc1.forCursorPostF {C : Ctx}
    {fs : Option (List String)} {S : SState} {n : Nat} (c e : String) (p0 d : Nat)
    (N : List String) (E : Nat → List (String × U256)) (Dj : Nat → DSet) (F : List String)
    (body post : Nat → List ACode)
    (herase : ∀ i, (stmtsBeq (emitL (body i)) (emitL (body 0)) &&
      stmtsBeq (emitL (post i)) (emitL (post 0))) = true)
    (hc : c ∈ S.ns) (he : e ∉ S.ns) (hfe : C.L.varFree e = true)
    (hKc : look S.K c = some (BitVec.ofNat 256 p0))
    (hov : p0 + d * n < 2 ^ 256) (hd : 0 < d)
    (hEN : ∀ j, ∀ p ∈ E j, p.1 ∈ N ∧ p.1 ∈ S.ns)
    (hE0 : ∀ p ∈ E 0, look S.K p.1 = some p.2) (hD0 : DLe C.L (Dj 0) S.D)
    (hA : ∀ j, ∀ y ∈ assignsL (body j) ++ assignsL (post j), y ∈ N ∧ y ≠ e)
    (hFs : ∀ y ∈ F, y ∈ S.ns)
    (hstep : ∀ j, j < n → ∃ T1 T2,
      (ACode.block (body j)).check C fs (cursorQ S c e p0 d n N E Dj F j) =
        .ok ⟨some T1, none⟩ ∧
      (ACode.block (post j)).check C fs T1 = .ok ⟨some T2, none⟩ ∧
        T2.ns = e :: S.ns ∧ look T2.K c = some (BitVec.ofNat 256 (p0 + d * (j + 1))) ∧
        (∀ p ∈ E (j + 1), look T2.K p.1 = some p.2) ∧ DLe C.L (Dj (j + 1)) T2.D ∧
        FLe { ns := T2.ns, K := T2.K, D := T2.D, clean := false, flags := F } T2) :
    Acc1 C fs { S with clean := false, flags := F }
      (.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))] (.op2 .lt (.var c) (.var e)) post
        body)
      { ns := S.ns, K := scopeK S.ns (cursorQ S c e p0 d n N E Dj F n).K, D := Dj n, clean := false,
        flags := F } := by
  -- Strategy: `Acc1.forN` with `T j := cursorQ … F j` and `U j :=` the exact state after the body
  -- (chosen from `hstep`); the post block's triple compares `cursorQ … (j+1)` with the exact
  -- state after it, carrying names outside `N` through both blocks by the frame lemma.
  -- (1) the condition at every head; (2) the rule, up to the exit's restriction of `F`;
  -- (3) the start; (4) the body; (5) the post block.
  have hce : c ≠ e := fun h => he (h ▸ hc)
  -- (1)
  have hlt : ∀ j, j ≤ n → (AExpr.op2 .lt (.var c) (.var e)).ok C.L
      (cursorQ S c e p0 d n N E Dj F j) = true ∧ (AExpr.op2 .lt (.var c) (.var e)).stat
        (cursorQ S c e p0 d n N E Dj F j).K = some (b2w (decide (j < n))) := by
    intro j hj
    have h1 : p0 + d * j < 2 ^ 256 := by
      have := Nat.mul_le_mul_left d hj; omega
    refine ⟨by simp [cursorQ, AExpr.ok, hc], ?_⟩
    simp [cursorQ, AExpr.stat, look_cons, hce, lt_eval_ofNat _ _ h1 hov,
      Nat.mul_lt_mul_left hd]
  -- (2)
  have hsF : scopeF S.ns F = F := List.filter_eq_self.mpr fun y hy => by simpa using hFs y hy
  refine Acc1.weaken
    (T :=
      { ns := S.ns, K := scopeK S.ns (cursorQ S c e p0 d n N E Dj F n).K, D := Dj n, clean := false,
        flags := scopeF S.ns F }) ?_ (by rw [hsF]; exact SLe.refl _ _)
  refine Acc1.forN (fun j => cursorQ S c e p0 d n N E Dj F j)
    (fun j => if h : j < n then Classical.choose (hstep j h) else S) herase ?_
    (fun j hj => ⟨(hlt j (Nat.le_of_lt hj)).1, _, (hlt j (Nat.le_of_lt hj)).2,
      by simp [hj, b2w]⟩)
    ⟨(hlt n (Nat.le_refl n)).1, by rw [(hlt n (Nat.le_refl n)).2]; simp [b2w]⟩ ?_ ?_
    (exitTo_cons (xs := [e]) rfl)
  · -- (3)
    apply Acc.of_check
    rw
      [checkL_cons_ok
        (check_letE_ok (S := { ns := S.ns, K := S.K, D := S.D, clean := false, flags := F })
        (by simp [AExpr.ok, hc])
      he hfe), checkL_nil_eq]
    refine ⟨_, rfl, rfl, rfl, fun y v hy => ?_, hD0, Or.inr ⟨rfl, fun y hy => ?_⟩⟩
    · simp only [cursorQ, List.cons_append, look_cons] at hy
      rw [look_kset]
      split at hy
      · rename_i h1; subst h1; cases hy; simp [Ne.symm hce, hKc]
      split at hy
      · rename_i h2; subst h2; cases hy; simp [AExpr.stat, hKc, Op2.eval, BitVec.ofNat_add_ofNat]
      · have := look_entries_keepK (fun p hp => ⟨(hEN 0 p hp).2, hE0 p hp⟩) hy
        simp [show e ≠ y from fun h => he (h ▸ this.1), this.2]
    · have hyF : y ∈ F := hy
      have hye : y ≠ e := fun h => he (h ▸ hFs y hyF)
      unfold setFlag
      split <;> simp [hyF, hye]
  · -- (4)
    intro j hj
    obtain ⟨_, h1, -⟩ := Classical.choose_spec (hstep j hj)
    simp only [hj, ↓reduceDIte]
    exact Acc1.of_check ⟨_, h1, rfl, OLe.refl _ _⟩
  · -- (5)
    intro j hj
    obtain ⟨T2, h1, h2, hns, hc2, hE2, hD2, hfl⟩ := Classical.choose_spec (hstep j hj)
    simp only [hj, ↓reduceDIte]
    refine Acc1.of_check ⟨_, h2, rfl, hns, fun y v hy => ?_, hD2, hfl⟩
    have fr1 := check_frame C _ fs _ _ h1 _ rfl
    have fr2 := check_frame C _ fs _ _ h2 T2 rfl
    -- a name the body and the post block do not assign keeps its head value
    have hkeep : ∀ y, y ∉ assignsL (body j) ++ assignsL (post j) → y ∈ e :: S.ns →
        look T2.K y = look (cursorQ S c e p0 d n N E Dj F j).K y := fun y hy hs => by
      rw [fr2.2 y (fun h => hy (List.mem_append_right _ h)) (fr1.1 y hs),
        fr1.2 y (fun h => hy (List.mem_append_left _ h)) hs]
    simp only [cursorQ, List.cons_append, look_cons] at hy
    split at hy
    · rename_i h; subst h; exact hy ▸ hc2
    split at hy
    · rename_i h; subst h; cases hy
      rw [hkeep e (fun h => (hA j e h).2 rfl) List.mem_cons_self]
      simp [cursorQ, look_cons, hce]
    cases hl : look (E (j + 1)) y with
    | some w => rw [Lowering.look_append_some hl] at hy; cases hy; exact hE2 _ (look_mem hl)
    | none =>
      rw [Lowering.look_append_none hl, look_keepK] at hy
      split at hy
      · rename_i hk
        rw [hkeep y (fun h => hk.1 (hA j y h).1) (List.mem_cons_of_mem _ hk.2)]
        simp only [cursorQ, List.cons_append, look_cons]
        rw [ite_eq_right ‹¬c = y›, ite_eq_right ‹¬e = y›,
          look_frameK (fun p hp => (hEN j p hp).1) hk.1, look_keepK, ite_eq_left hk]
        exact hy
      · cases hy

/-- **The cursor-loop rule with a post block, no flags** (`Acc1.forCursorPostF` at `F = []`):
    the loop is accepted from every state above `S`, with no flag obligation, and ends above the
    bound of iteration `n` restricted to `S`'s scope.

    Hypotheses: as `Acc1.forCursorPostF`, without `hFs` and without the flag conjunct of `hstep`
    (both hold trivially for no flags).

    What it does not say: as `Acc1.forCursorPostF`; and nothing about flags at the end.

    Used by `Midfall.Examples.inst_loop`. -/
theorem Acc1.forCursorPost {C : Ctx}
    {fs : Option (List String)} {S : SState} {n : Nat} (c e : String) (p0 d : Nat)
    (N : List String) (E : Nat → List (String × U256)) (Dj : Nat → DSet)
    (body post : Nat → List ACode)
    (herase : ∀ i, (stmtsBeq (emitL (body i)) (emitL (body 0)) &&
      stmtsBeq (emitL (post i)) (emitL (post 0))) = true)
    (hc : c ∈ S.ns) (he : e ∉ S.ns) (hfe : C.L.varFree e = true)
    (hKc : look S.K c = some (BitVec.ofNat 256 p0))
    (hov : p0 + d * n < 2 ^ 256) (hd : 0 < d)
    (hEN : ∀ j, ∀ p ∈ E j, p.1 ∈ N ∧ p.1 ∈ S.ns)
    (hE0 : ∀ p ∈ E 0, look S.K p.1 = some p.2) (hD0 : DLe C.L (Dj 0) S.D)
    (hA : ∀ j, ∀ y ∈ assignsL (body j) ++ assignsL (post j), y ∈ N ∧ y ≠ e)
    (hstep : ∀ j, j < n → ∃ T1 T2,
      (ACode.block (body j)).check C fs (cursorQ S c e p0 d n N E Dj [] j) =
        .ok ⟨some T1, none⟩ ∧
      (ACode.block (post j)).check C fs T1 = .ok ⟨some T2, none⟩ ∧
        T2.ns = e :: S.ns ∧ look T2.K c = some (BitVec.ofNat 256 (p0 + d * (j + 1))) ∧
        (∀ p ∈ E (j + 1), look T2.K p.1 = some p.2) ∧ DLe C.L (Dj (j + 1)) T2.D) :
    Acc1 C fs S
      (.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))] (.op2 .lt (.var c) (.var e)) post
        body)
      { ns := S.ns, K := scopeK S.ns (cursorQ S c e p0 d n N E Dj [] n).K, D := Dj n,
        clean := false, flags := [] } :=
  Acc1.strengthen (Acc1.forCursorPostF c e p0 d N E Dj [] body post herase hc he hfe hKc hov hd
    hEN hE0 hD0 hA (fun _ h => by cases h) fun j hj =>
      let ⟨T1, T2, h1, h2, h3, h4, h5, h6⟩ := hstep j hj
      ⟨T1, T2, h1, h2, h3, h4, h5, h6, FLe.of_bot rfl rfl⟩) (SLe.botF _ S)

/-- **The cursor-loop rule with a flag list, no post block.**
    `for { let e := add(c, d·n) } lt(c, e) {} { body j }` is accepted from every state above `S`
    made unclean with the flags `F`, and ends above the bound of iteration `n` restricted to
    `S`'s scope, with the flags `F`, provided the body of iteration `j`, checked from the bound
    `j`, reaches a state that knows `c` advanced by `d`, knows the entries `E (j+1)`, holds the
    slots `Dj (j+1)` meaningful, and still has every name of `F` as a flag (or is clean).

    Hypotheses: as `Acc1.forCursorPostF`, with the post block empty; `hbody` is the one exact
    evaluation of the body per iteration.

    What it does not say: as `Acc1.forCursorPostF`.

    Proof: the empty post block of `Acc1.forCursorPostF`, whose check only restricts the body's
    exit state to the same scope, which keeps the flags `F` (names of `S`'s scope).

    Used by `Acc1.forCursor` and `Midfall.Examples.fl_loop`. -/
theorem Acc1.forCursorF {C : Ctx}
    {fs : Option (List String)} {S : SState} {n : Nat} (c e : String) (p0 d : Nat)
    (N : List String) (E : Nat → List (String × U256)) (Dj : Nat → DSet) (F : List String)
    (body : Nat → List ACode)
    (herase : ∀ i, stmtsBeq (emitL (body i)) (emitL (body 0)) = true)
    (hc : c ∈ S.ns) (he : e ∉ S.ns) (hfe : C.L.varFree e = true)
    (hKc : look S.K c = some (BitVec.ofNat 256 p0))
    (hov : p0 + d * n < 2 ^ 256) (hd : 0 < d)
    (hEN : ∀ j, ∀ p ∈ E j, p.1 ∈ N ∧ p.1 ∈ S.ns)
    (hE0 : ∀ p ∈ E 0, look S.K p.1 = some p.2) (hD0 : DLe C.L (Dj 0) S.D)
    (hA : ∀ j, ∀ y ∈ assignsL (body j), y ∈ N ∧ y ≠ e)
    (hFs : ∀ y ∈ F, y ∈ S.ns)
    (hbody : ∀ j, j < n → ∃ T1,
      (ACode.block (body j)).check C fs (cursorQ S c e p0 d n N E Dj F j) =
        .ok ⟨some T1, none⟩ ∧
        T1.ns = e :: S.ns ∧ look T1.K c = some (BitVec.ofNat 256 (p0 + d * (j + 1))) ∧
        (∀ p ∈ E (j + 1), look T1.K p.1 = some p.2) ∧ DLe C.L (Dj (j + 1)) T1.D ∧
        FLe { ns := T1.ns, K := T1.K, D := T1.D, clean := false, flags := F } T1) :
    Acc1 C fs { S with clean := false, flags := F }
      (.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))] (.op2 .lt (.var c) (.var e))
        (fun _ => []) body)
      { ns := S.ns, K := scopeK S.ns (cursorQ S c e p0 d n N E Dj F n).K, D := Dj n, clean := false,
        flags := F } := by
  -- Strategy: `Acc1.forCursorPostF`; the empty post block's exit state is the body's, restricted
  -- to a scope that contains every name the obligation reads, the flags `F` included.
  refine Acc1.forCursorPostF c e p0 d N E Dj F body _
    (fun i => by simp [herase i, emitL, stmtsBeq]) hc he hfe hKc hov hd hEN hE0 hD0
    (fun j y hy => hA j y (by simpa [assignsL] using hy)) hFs (fun j hj => ?_)
  obtain ⟨T1, h1, hns, hc1, hE1, hD1, hfl⟩ := hbody j hj
  have h2 : (ACode.block []).check C fs T1 = .ok
    ⟨some
      { ns := T1.ns, K := scopeK T1.ns T1.K, D := T1.D, clean := T1.clean,
        flags := scopeF T1.ns T1.flags }, none⟩ := by
    rw [check_block_eq, checkL_nil_eq, bindE_ok_eq]
    simp only [exitBlock]
    rw [exitTo_same rfl]
    rfl
  refine ⟨T1, _, h1, h2, hns, ?_, fun p hp => ?_, hD1, ?_⟩
  · rw [look_scopeK, ite_eq_left (hns ▸ List.mem_cons_of_mem _ hc)]; exact hc1
  · rw [look_scopeK, ite_eq_left (hns ▸ List.mem_cons_of_mem _ (hEN _ p hp).2)]
    exact hE1 p hp
  · rcases hfl with h | ⟨_, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, fun y hy => List.mem_filter.mpr
        ⟨h y hy, by simp [hns, hFs y hy]⟩⟩

/-- **The cursor-loop rule, no post block, no flags** (`Acc1.forCursorF` at `F = []`): the loop
    is accepted from every state above `S`, with no flag obligation.

    Hypotheses: as `Acc1.forCursorF`, without `hFs` and the flag conjunct of `hbody`.

    What it does not say: as `Acc1.forCursorPostF`.

    Used by `Midfall.Proofs.Coverage.adv_loop`. -/
theorem Acc1.forCursor {C : Ctx}
    {fs : Option (List String)} {S : SState} {n : Nat} (c e : String) (p0 d : Nat)
    (N : List String) (E : Nat → List (String × U256)) (Dj : Nat → DSet)
    (body : Nat → List ACode)
    (herase : ∀ i, stmtsBeq (emitL (body i)) (emitL (body 0)) = true)
    (hc : c ∈ S.ns) (he : e ∉ S.ns) (hfe : C.L.varFree e = true)
    (hKc : look S.K c = some (BitVec.ofNat 256 p0))
    (hov : p0 + d * n < 2 ^ 256) (hd : 0 < d)
    (hEN : ∀ j, ∀ p ∈ E j, p.1 ∈ N ∧ p.1 ∈ S.ns)
    (hE0 : ∀ p ∈ E 0, look S.K p.1 = some p.2) (hD0 : DLe C.L (Dj 0) S.D)
    (hA : ∀ j, ∀ y ∈ assignsL (body j), y ∈ N ∧ y ≠ e)
    (hbody : ∀ j, j < n → ∃ T1,
      (ACode.block (body j)).check C fs (cursorQ S c e p0 d n N E Dj [] j) =
        .ok ⟨some T1, none⟩ ∧
        T1.ns = e :: S.ns ∧ look T1.K c = some (BitVec.ofNat 256 (p0 + d * (j + 1))) ∧
        (∀ p ∈ E (j + 1), look T1.K p.1 = some p.2) ∧ DLe C.L (Dj (j + 1)) T1.D) :
    Acc1 C fs S
      (.forN n [.letE e (.op2 .add (.var c) (.lit (d * n)))] (.op2 .lt (.var c) (.var e))
        (fun _ => []) body)
      { ns := S.ns, K := scopeK S.ns (cursorQ S c e p0 d n N E Dj [] n).K, D := Dj n,
        clean := false, flags := [] } :=
  Acc1.strengthen (Acc1.forCursorF c e p0 d N E Dj [] body herase hc he hfe hKc hov hd hEN hE0
    hD0 hA (fun _ h => by cases h) fun j hj =>
      let ⟨T1, h1, h2, h3, h4, h5⟩ := hbody j hj
      ⟨T1, h1, h2, h3, h4, h5, FLe.of_bot rfl rfl⟩) (SLe.botF _ S)

end Midfall.Proofs.Coverage
