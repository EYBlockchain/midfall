import Midfall.Compiler.Coverage.SyntaxAgree
import Midfall.Compiler.Coverage.SyntaxSupply

/-! Any well-scoped expression, statement or block with no imported constants passes through the inliner unchanged. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}

theorem inExpr_empty (n : Nat) (e : E) : inExpr n e [] [] = e := by
  induction n generalizing e with
  | zero => rfl
  | succ n ih =>
    have he : (fun x => inExpr n x [] []) = id := funext ih
    cases e with
    | lit _ | var _ => rfl
    | builtin _ _ | call _ _ => simp only [inExpr,he,List.map_id_fun,id_eq]

theorem mapExpr_empty : mapExpr [] = id := funext (inExpr_empty _)

theorem mapStmt_empty {f : Body → Body} (h : f = id) : mapStmt f [] = id := by
  subst f
  funext s
  cases s <;> simp [mapStmt,mapExpr_empty]

theorem mapRaw_empty (d : Nat) : mapRaw d [] = id := by
  induction d with
  | zero => rfl
  | succ d ih =>
    funext b
    rw [mapRaw,mapStmt_empty ih,List.map_id,id]

theorem no_names (h : Supply a cs) : Agree [] cs [] := by
  refine ⟨h.sub (List.nil_subset _),?_,by simp⟩
  exact ⟨by simp,by simp⟩

theorem identity_inline (h : Supply a cs) (hg : Local γ.vars) (ht : seq d [] γ b = true) :
    Inline.inlineContractConstants cs b = b := by
  rw [(no_names h).inline_seq hg ht,mapSeq_eq (no_names h).right hg ht,mapRaw_empty]
  rfl

theorem identity_raw (h : Supply a cs) (hg : Local γ.vars) (ht : seq d [] γ b = true) (n : Nat) :
    mapRaw n cs b = b := by
  rw [(no_names h).map_seq ((no_names h).consistent d) hg ht n,mapRaw_empty]
  rfl

#assert_axioms mapRaw_empty [propext, Quot.sound] native []
#assert_axioms identity_inline [propext, Classical.choice, Quot.sound] native []
#assert_axioms identity_raw [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
