import Midfall.Proofs.Coverage.Sections.Quotient.Wf

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.Perm.Rules: known addresses and counted loops

## Purpose
The permutation body computes the addresses of its tables' words at run time, from variables whose
values the check knows. This file has the rules for declarations of such variables, and for a loop
that counts up from a known number. Layer: coverage (SPEC §3).

## Main definitions
None.

## Main statements
* `holds_var`, `known_ok`: a variable with a known value is read, and declared.
* `cut_ok`: `if gt(x, y) { x := y }`.
* `upLoop_ok`: **a loop that counts from `a` to `a + n`.**

## Proof strategy
The loop rule is `Acc1.forN`,
as in `Acc1.cloop`.

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
What the code computes: only that the check accepts it (acceptance, not meaning). The values of
expressions: `Known.lean`; loads and stores: `Frame.lean`.

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust `quotient.rs` 1057-1140, 1358-1534.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm.Perm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

section
variable {L : Layout} {m : MainMap} {R : Room} {X : DSet} {G : Folding} {F : Fns}
  {fs : Option (List String)} {ns : List String} {K : List (String × U256)} {d : Nat}

/-- The scratch is below `2^32`: so is every number of its words. -/
theorem stack_small (E : Env L m R X G) {n : Nat} (hn : n ≤ R.nst) : 32 * n < 2 ^ 32 := by
  have := E.small
  omega

/-! ### Assignments, blocks and loops -/

/-- **A known value of the list is known to the check.** -/
theorem holds_var (hS : Around G ns K) {x : String} {n : Nat} (h : (x, BitVec.ofNat 256 n) ∈ K) :
    Holds K (.var x) n := (hS.keys _ h).2

/-- **`if gt(x, y) { x := y }`** for known values `e` of `x` and `n` of `y`: then `x` is known to be
    the smaller of the two. -/
theorem cut_ok {C : Ctx} {fs : Option (List String)} {D : DSet} {x y : String} {e n : Nat}
    (hS : Around G (x :: ns) ((x, BitVec.ofNat 256 e) :: K))
    (hK : (y, BitVec.ofNat 256 n) ∈ K) (hx : C.L.varFree x = true) (he : e < 2 ^ 256)
    (hn : n < 2 ^ 256) :
    Acc1 C fs (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D)
      (.ifNZ (.op2 .gt (.var x) (.var y)) [.assign x (.var y)])
      (lb (x :: ns) ((x, BitVec.ofNat 256 (min e n)) :: K) D) := by
  -- Strategy: the condition is known. If it is 1, the body sets `x` to the value of `y`; if 0, the
  -- state is unchanged and `e` is the minimum.
  have hky := holds_var hS (List.mem_cons_of_mem _ hK)
  have hyn : y ∈ x :: ns := (hS.keys _ (List.mem_cons_of_mem _ hK)).1
  have hst := stat_gt (holds_var hS (List.mem_cons_self ..)) hky he hn
  have hok : (AExpr.op2 .gt (.var x) (.var y)).ok C.L
      (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D) = true :=
    ok_op2 (ok_var List.mem_cons_self) (ok_var hyn)
  refine Acc1.of_check ?_
  by_cases hc : n < e
  · refine
    ⟨⟨some
      { ns := x :: ns,
        K := scopeK (x :: ns) (kset ((x, BitVec.ofNat 256 e) :: K) x
          ((AExpr.var y).stat ((x, BitVec.ofNat 256 e) :: K))),
        D := D, clean := false, flags := [] },
      none⟩, ?_, rfl, rfl, fun z v hz => ?_,
      DLe.refl _ _, .of_bot rfl rfl⟩
    · simp only [ACode.check, hok, hst, hc, decide_true]
      rw [show bodyS (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D)
        (.op2 .gt (.var x) (.var y)) = lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D from rfl,
        checkL_cons_ok (check_assign_ok (ok_var hyn) List.mem_cons_self hx), checkL_nil_eq]
      simp only [bindE, exitBlock, exitTo_mk, Except.map, setFlag]
      simp [b2w, scopeF, isFlagE]
    · rw [Nat.min_eq_right (Nat.le_of_lt hc)] at hz
      rw [look_scopeK, look_kset, hky]
      rw [look_cons] at hz
      by_cases h : x = z
      · rw [ite_eq_left h] at hz ⊢; rw [ite_eq_left (h ▸ List.mem_cons_self)]; exact hz
      · rw [ite_eq_right h] at hz ⊢
        have := hS.keys _ (List.mem_cons_of_mem _ (look_mem hz))
        rw [ite_eq_left this.1]; exact this.2
  · refine ⟨⟨some (lb (x :: ns) ((x, BitVec.ofNat 256 e) :: K) D), none⟩, ?_, rfl, ?_⟩
    · simp only [ACode.check, hok, hst, hc, decide_false]
      rfl
    · rw [Nat.min_eq_left (Nat.le_of_not_lt hc)]; exact SLe.refl _ _

/-- **`let x := e`** for a fresh name whose value is known to be `n`. -/
theorem known_ok {C : Ctx} {fs : Option (List String)} {D : DSet} {x : String} {e : AExpr} {n : Nat}
    (he : e.ok C.L (lb ns K D) = true) (hs : Holds K e n) (hx : x ∉ ns)
    (hv : C.L.varFree x = true) :
    Acc1 C fs (lb ns K D) (.letE x e) (lb (x :: ns) ((x, BitVec.ofNat 256 n) :: K) D) :=
  Acc1.letE_low he hx hv (by rw [hs]; exact kle_front rfl)

open YulSemantics.SyntaxEq in
/-- **The rule for a loop that counts from `a` to `a + n`** by 1:
    `for { let i := init } lt(i, bound) { i := add(i, 1) } { … }`.

    Hypotheses: the values of `init` and `bound` are known, `i` is a fresh name; before iteration
    `j`, `i` is known to be `a + j` and `d j` scratch words are meaningful; every iteration erases
    to the same Yul. -/
theorem upLoop_ok (E : Env L m R X G) (hS : Around G ns K) {i : String} {init bound : PExpr}
    {body : Nat → List PCode} {n a : Nat} (d : Nat → Nat) (hi : i ∉ ns) (hvk : i ≠ "vk")
    (hio : init.toAExpr.ok L (GS L R X ns K (d 0)) = true) (his : Holds K init.toAExpr a)
    (hbo : ∀ j ≤ n, bound.toAExpr.ok L
      (GS L R X (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j)) = true)
    (hbs : ∀ j ≤ n, Holds ((i, BitVec.ofNat 256 (a + j)) :: K) bound.toAExpr (a + n))
    (hlt : a + n < 2 ^ 256)
    (herase : ∀ j, stmtsBeq (emitL (toACodeL (body j))) (emitL (toACodeL (body 0))) = true)
    (hbody : ∀ j < n, Acc1 (qC L F) fs
      (GS L R X (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j))
      (.block (toACodeL (body j)))
      (GS L R X (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d (j + 1)))) :
    Acc1 (qC L F) fs (GS L R X ns K (d 0))
      (PCode.forN n [.letE i init] (.op2 .lt (pv i) bound)
        (fun _ => [.assign i (padd (pv i) (pd 1))]) body .line).toACode
      (GS L R X ns K (d n)) := by
  -- Strategy: `Acc1.forN`; at iteration `j` the condition compares the known numbers `a + j` and
  -- `a + n`; the post block adds 1 to the counter; the exit drops the counter.
  have hv : L.varFree i = true := E.free hvk
  have hl : ∀ j, look ((i, BitVec.ofNat 256 (a + j)) :: K) i = some (BitVec.ofNat 256 (a + j)) :=
    fun j => by simp [look_cons]
  have hc : ∀ j ≤ n, (AExpr.op2 .lt (.var i) bound.toAExpr).ok L
      (GS L R X (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j)) = true ∧
      (AExpr.op2 .lt (.var i) bound.toAExpr).stat ((i, BitVec.ofNat 256 (a + j)) :: K) =
        some (b2w (decide (a + j < a + n))) := fun j hj =>
    ⟨by simp only [AExpr.ok, hbo j hj, Bool.and_true]; simp,
      stat_lt (stat_var (hl j)) (hbs j hj) (by omega) hlt⟩
  refine Acc1.weaken (Acc1.forN
    (fun j => GS L R X (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d j))
    (fun j => GS L R X (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K) (d (j + 1)))
    ?_ ?_ ?_ ?_ hbody ?_ (exitTo_cons (xs := [i]) rfl)) ?_
  · intro j
    simp only [herase j, Bool.true_and]
    exact stmtsBeq_refl _
  · exact Acc.cons (known_ok hio his hi hv) (Acc.nil (SLe.refl _ _))
  · intro j hj
    obtain ⟨h1, h2⟩ := hc j (Nat.le_of_lt hj)
    exact ⟨h1, _, h2, by simp [hj, b2w]⟩
  · obtain ⟨h1, h2⟩ := hc n (Nat.le_refl n)
    exact ⟨h1, h2.trans (by simp [b2w])⟩
  · intro j _
    refine Acc1.weaken (Acc1.block (Acc.cons (Acc1.assign_low
      (K' := (i, BitVec.ofNat 256 (a + (j + 1))) :: K) ?_ List.mem_cons_self hv ?_)
      (Acc.nil (SLe.refl _ _))) (exitTo_same rfl)) ?_
    · simp [PExpr.toAExpr, AExpr.ok]
    · have hs := stat_add' (stat_var (hl j)) (stat_lit (K := (i, BitVec.ofNat 256 (a + j)) :: K) 1)
      intro y v hy
      rw [look_kset]
      rw [look_cons] at hy
      by_cases e : i = y
      · rw [ite_eq_left e] at hy ⊢; exact hs.trans hy
      · rw [ite_eq_right e] at hy ⊢; rwa [look_cons, ite_eq_right e]
    · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, .of_bot rfl rfl⟩
      rw [look_scopeK, ite_eq_left ?_]
      · exact hy
      · rw [look_cons] at hy
        by_cases e : i = y
        · exact e ▸ List.mem_cons_self
        · rw [ite_eq_right e] at hy
          exact List.mem_cons_of_mem _ (hS.keys _ (look_mem hy)).1
  · refine ⟨rfl, fun y v hy => ?_, DLe.refl _ _, .of_bot rfl rfl⟩
    have hy' := (hS.keys _ (look_mem hy)).1
    rw [look_scopeK, ite_eq_left hy', look_cons, ite_eq_right fun e : i = y => hi (e ▸ hy')]
    exact hy

end

end Midfall.Proofs.Coverage.Qvm.Perm
