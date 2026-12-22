import Midfall.Proofs.Coverage.Blocks.Quotient.Arms
import Midfall.Proofs.Coverage.Cursor

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.CLoop: the rule for counted loops

## Purpose
`modarith7`'s five block groups and their limb loops are all one shape,
`for { let i := 0 } lt(i, bound) { i := add(i, 1) } { body }` (`cloopPC`), where `bound` is known
at check time and the body advances other names (the program counter). This file proves, once,
the acceptance of such a loop from a family of lower bounds `B j` at the head of each iteration
(without the counter), given the body's triple from `B j` to `B (j + 1)` with the counter known.

## Main definitions
* `cnt i j T`: the bound `T` with the counter `i` declared and known to be `j`.
* `stmtsBeq_refl` (and its mutual companions): the structural comparators are reflexive.

## Main statements
* `Acc1.cloop`: the counted-loop rule.

## Proof strategy
`Acc1.forN` with `T j = cnt i j (B j)`, `U j = cnt i j (B (j + 1))`: the `init` block is one `let`
(`Acc1.letE_low`), the condition is `lt` of two known small words (`lt_eval_ofNat`), the post block
one assignment (`Acc1.assign_low`), the exit drops the counter (`exitTo_cons`).

## Assumptions
The per-iteration hypotheses of each rule; nothing about the interpreter's program.

## References
`Triples.lean` (`Acc1.forN`), `Cursor.lean` (the cursor-loop rule, a different shape).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-! ### Reflexivity of the structural comparators -/

section Refl
open YulSemantics.SyntaxEq
variable {Op : Type} [BEq Op] [LawfulBEq Op]

set_option linter.unusedSectionVars false in
mutual
/-- `exprBeq` is reflexive. -/
theorem exprBeq_refl : ∀ e : Expr Op, exprBeq e e = true
  | .lit _ => by simp [exprBeq]
  | .var _ => by simp [exprBeq]
  | .builtin _ as => by simp [exprBeq, exprsBeq_refl as]
  | .call _ as => by simp [exprBeq, exprsBeq_refl as]
/-- `exprsBeq` is reflexive. -/
theorem exprsBeq_refl : ∀ es : List (Expr Op), exprsBeq es es = true
  | [] => by simp [exprsBeq]
  | e :: es => by simp [exprsBeq, exprBeq_refl e, exprsBeq_refl es]
end

/-- `optionalExprBeq` is reflexive. -/
theorem optionalExprBeq_refl : ∀ e : Option (Expr Op), optionalExprBeq e e = true
  | none => rfl
  | some e => by simp [optionalExprBeq, exprBeq_refl e]

set_option linter.unusedSectionVars false in
mutual
/-- `stmtBeq` is reflexive. -/
theorem stmtBeq_refl : ∀ s : Stmt Op, stmtBeq s s = true
  | .block b => by simp [stmtBeq, stmtsBeq_refl b]
  | .funDef _ _ _ b => by simp [stmtBeq, stmtsBeq_refl b]
  | .letDecl _ e => by simp [stmtBeq, optionalExprBeq_refl e]
  | .assign _ e => by simp [stmtBeq, exprBeq_refl e]
  | .cond e b => by simp [stmtBeq, exprBeq_refl e, stmtsBeq_refl b]
  | .switch e cs d => by simp [stmtBeq, exprBeq_refl e, casesBeq_refl cs, optionalStmtsBeq_refl d]
  | .forLoop i c p b => by
      simp [stmtBeq, stmtsBeq_refl i, exprBeq_refl c, stmtsBeq_refl p, stmtsBeq_refl b]
  | .exprStmt e => by simp [stmtBeq, exprBeq_refl e]
  | .break => by simp [stmtBeq]
  | .continue => by simp [stmtBeq]
  | .leave => by simp [stmtBeq]
/-- `stmtsBeq` is reflexive. -/
theorem stmtsBeq_refl : ∀ ss : List (Stmt Op), stmtsBeq ss ss = true
  | [] => by simp [stmtsBeq]
  | s :: ss => by simp [stmtsBeq, stmtBeq_refl s, stmtsBeq_refl ss]
/-- `casesBeq` is reflexive. -/
theorem casesBeq_refl : ∀ cs : List (Literal × Block Op), casesBeq cs cs = true
  | [] => by simp [casesBeq]
  | (l, b) :: cs => by simp [casesBeq, stmtsBeq_refl b, casesBeq_refl cs]
/-- `optionalStmtsBeq` is reflexive. -/
theorem optionalStmtsBeq_refl : ∀ d : Option (Block Op), optionalStmtsBeq d d = true
  | none => by simp [optionalStmtsBeq]
  | some b => by simp [optionalStmtsBeq, stmtsBeq_refl b]
end
end Refl

open YulSemantics.SyntaxEq in
/-- Bodies that emit the same Yul compare equal (annotations never reach the text). -/
theorem erase_same {x y : List ACode} (h : emitL x = emitL y) :
    stmtsBeq (emitL x) (emitL y) = true := by
  rw [h]; exact stmtsBeq_refl _

/-- **The bound `T` with the counter `i` declared and known to be `j`.** No flag information. -/
def cnt (i : String) (j : Nat) (T : SState) : SState :=
  ⟨i :: T.ns, (i, BitVec.ofNat 256 j) :: T.K, T.D, false, []⟩

open YulSemantics.SyntaxEq in
/-- **The counted-loop rule.** Hypotheses: the bounds `B j` share the start's scope, have no flag
    information, keep only names of that scope, and `B 0` is below the start; the counter is a
    fresh name that is not the key's address variable; the loop bound is known to be `n`
    (below `2^32`) at every head; every iteration's body erases as the first's and is accepted
    from `cnt i j (B j)` into `cnt i j (B (j + 1))`. Conclusion: the loop is accepted from the
    start into `B n`. -/
theorem Acc1.cloop {C : Ctx} {fs : Option (List String)} {S : SState}
    {n : Nat} {i : String} {bound : PExpr} {body : Nat → List PCode} (B : Nat → SState)
    (hns : ∀ j, (B j).ns = S.ns) (hcl : ∀ j, (B j).clean = false) (hfl : ∀ j, (B j).flags = [])
    (hKs : ∀ j, ∀ p ∈ (B j).K, p.1 ∈ S.ns) (h0 : SLe C.L (B 0) S)
    (hi : i ∉ S.ns) (hf : C.L.varFree i = true) (hn : n < 2 ^ 32)
    (hbnd : ∀ j, j ≤ n → bound.toAExpr.ok C.L (cnt i j (B j)) = true ∧
      bound.toAExpr.stat (cnt i j (B j)).K = some (BitVec.ofNat 256 n))
    (herase : ∀ j, stmtsBeq (emitL (toACodeL (body j))) (emitL (toACodeL (body 0))) = true)
    (hbody : ∀ j, j < n →
      Acc1 C fs (cnt i j (B j)) (.block (toACodeL (body j))) (cnt i j (B (j + 1)))) :
    Acc1 C fs S (cloopPC n i bound body).toACode (B n) := by
  -- Strategy: see the module header.
  rw [cloopPC_toACode]
  have hKi : ∀ j, look (B j).K i = none := by
    intro j
    cases hl : look (B j).K i with
    | none => rfl
    | some v => exact absurd (hKs j _ (look_mem hl)) hi
  have hcond : ∀ j, j ≤ n → (AExpr.op2 .lt (av i) bound.toAExpr).ok C.L (cnt i j (B j)) = true ∧
      (AExpr.op2 .lt (av i) bound.toAExpr).stat (cnt i j (B j)).K =
        some (b2w (decide (j < n))) := by
    intro j hj
    obtain ⟨h1, h2⟩ := hbnd j hj
    refine ⟨by simp only [AExpr.ok, h1, Bool.and_true]; simp [cnt], ?_⟩
    have hv : (AExpr.var i).stat (cnt i j (B j)).K = some (BitVec.ofNat 256 j) := by
      simp [AExpr.stat, cnt, look_cons]
    simp only [AExpr.stat] at hv h2 ⊢
    rw [hv, h2]
    simp only
    rw [lt_eval_ofNat j n (by omega) (by omega)]
  refine Acc1.weaken (Acc1.forN (fun j => cnt i j (B j)) (fun j => cnt i j (B (j + 1))) ?_ ?_ ?_ ?_
    hbody ?_ (exitTo_cons (xs := [i]) (by simp [cnt, hns n]))) ?_
  · intro j
    simp only [herase j, Bool.true_and]
    exact stmtsBeq_refl _
  · refine Acc.cons (Acc1.letE_low (K' := (i, BitVec.ofNat 256 0) :: (B 0).K)
      (by simp [AExpr.ok]) hi hf ?_) (Acc.nil ?_)
    · intro x v hx
      rw [look_kset]
      simp only [look_cons] at hx
      by_cases e : i = x
      · subst e; simp [AExpr.stat] at hx ⊢; exact hx
      · rw [ite_eq_right e]; rw [ite_eq_right e] at hx; exact h0.K x v hx
    · exact ⟨by simp [cnt, hns 0], KLe.refl _, h0.D, FLe.of_bot rfl rfl⟩
  · intro j hj
    obtain ⟨h1, h2⟩ := hcond j (Nat.le_of_lt hj)
    exact ⟨h1, _, h2, by simp [hj, b2w]⟩
  · obtain ⟨h1, h2⟩ := hcond n (Nat.le_refl n)
    exact ⟨h1, by simpa [b2w] using h2⟩
  · intro j _
    refine Acc1.weaken (Acc1.block (T := cnt i (j + 1) (B (j + 1)))
      (Acc.cons (Acc1.assign_low (K' := (i, BitVec.ofNat 256 (j + 1)) ::
      (B (j + 1)).K) (by simp [AExpr.ok, cnt]) (by simp [cnt]) hf ?_) (Acc.nil ?_))
      (exitTo_mk _ _ _ _ _)) ?_
    · intro x v hx
      rw [look_kset]
      simp only [look_cons] at hx
      by_cases e : i = x
      · subst e
        simp [AExpr.stat, cnt, look_cons, Op2.eval] at hx ⊢
        rw [← hx]; simp [BitVec.ofNat_add]
      · rw [ite_eq_right e]; rw [ite_eq_right e] at hx
        simp only [cnt, look_cons]; rw [ite_eq_right e]; exact hx
    · exact SLe.refl _ _
    · refine ⟨rfl, fun x v hx => ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
      have hxs : x ∈ i :: S.ns := by
        simp only [cnt, look_cons] at hx
        by_cases e : i = x
        · exact e ▸ List.mem_cons_self
        · rw [ite_eq_right e] at hx; exact List.mem_cons_of_mem _ (hKs _ _ (look_mem hx))
      simp only [cnt, look_scopeK, hns, hxs, ite_true]
      exact hx
  · refine ⟨by simp [hns n], fun x v hx => ?_, DLe.refl _ _, FLe.of_bot (hcl n) (hfl n)⟩
    have hx' : x ∈ S.ns := hKs n _ (look_mem hx)
    have hxi : i ≠ x := fun e => hi (e ▸ hx')
    simp only [cnt, look_scopeK, hx', ite_true, look_cons, hxi, ite_false]
    exact hx

end Midfall.Proofs.Coverage.Qvm
