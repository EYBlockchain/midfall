import Midfall.Compiler.Coverage.SyntaxSpace

/-! Name substitution at a variable use and expression arity preservation, including deep local-only sums. -/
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

variable {e : E} {es : List E} {k d : Nat}

theorem zipped {α β : Type} {f : α → β} {p : α × β → Bool} (xs : List α)
    (h : ∀ x ∈ xs, p (x,f x) = true) : (xs.zip (xs.map f)).all p = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.zip_cons_cons,List.all_cons,Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self,ih fun y hy => h y (List.mem_cons_of_mem x hy)⟩

theorem erase_at_zero (es : List E) (cs : Table) (sh : Names) :
    es.map (fun e => inExpr 0 e cs sh) = es := by simp [inExpr]

theorem inline_builtin (cut : Nat) (op : YulSemantics.EVM.Op) (es : List E) (d : Nat) (cs : Table) (sh : Names) :
    inExpr (d+1-cut) (.builtin op es) cs sh =
    .builtin op (es.map (fun e => inExpr (d-cut) e cs sh)) := by
  by_cases h : cut ≤ d
  · rw [show d+1-cut = d-cut+1 by omega]; rfl
  · rw [show d+1-cut = 0 by omega,show d-cut = 0 by omega,erase_at_zero]; rfl

theorem inline_call (cut : Nat) (u : String) (es : List E) (d : Nat) (cs : Table) (sh : Names) :
    inExpr (d+1-cut) (.call u es) cs sh =
    .call u (es.map (fun e => inExpr (d-cut) e cs sh)) := by
  by_cases h : cut ≤ d
  · rw [show d+1-cut = d-cut+1 by omega]; rfl
  · rw [show d+1-cut = 0 by omega,show d-cut = 0 by omega,erase_at_zero]; rfl

theorem read {cut : Nat} (hc : cut = inlinerGap) (h : Bridge a γ δ) (hl : Local sh) (he : expr d a γ k e = true) :
    readCheck d δ k e (inExpr (d-cut) e δ.constants sh) = true := by
  induction d generalizing k e with
  | zero => cases he
  | succ d ih =>
    cases e with
    | lit l =>
      rw [expr,decide_eq_true_eq] at he
      have hi : inExpr (d+1-cut) (.lit l) δ.constants sh = .lit l := by
        cases d+1-cut <;> rfl
      rw [hi,readCheck,decide_eq_true_eq]
      exact ⟨he.1,rfl,he.2⟩
    | var x =>
      rw [expr,decide_eq_true_eq] at he
      rcases he with ⟨hk,hx|⟨hd,hx⟩⟩
      · have hv := h.vars hx
        have h0 := h.supply.none (h.locals.mem hv)
        have hi : inExpr (d+1-cut) (.var x) δ.constants sh = .var x := by
          cases d+1-cut with
          | zero => rfl
          | succ f => cases hs : Inline.shadowed sh x <;> simp [inExpr,hs,h0]
        rw [hi,readCheck,decide_eq_true_eq]
        exact ⟨hk,rfl,hv,h0⟩
      · obtain ⟨n,hn,hw⟩ := h.supply.get x hx
        have hs : Inline.shadowed sh x = false := by
          rw [Bool.eq_false_iff,Ne,Inline.shadowed_true_iff_mem]
          exact h.supply.far hx hl
        have hk' : cut ≤ d := hc.symm ▸ hd
        rw [show d+1-cut = d-cut+1 by omega]
        simp only [inExpr,hs,hn,readCheck,decide_eq_true_eq]
        exact ⟨hk,h.supply.far hx h.locals,True.intro,hw⟩
    | builtin op es =>
      rw [expr,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
      rw [inline_builtin,readCheck,Bool.and_eq_true,decide_eq_true_eq,List.length_map]
      exact ⟨⟨rfl,he.1,rfl⟩,zipped es (fun x hx => ih (he.2 x hx))⟩
    | call f es =>
      rw [expr,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at he
      rw [inline_call,readCheck,Bool.and_eq_true,decide_eq_true_eq,List.length_map]
      exact ⟨⟨rfl,(name_iff f).mp he.1.1,h.funs f _ he.1.2,rfl⟩,
        zipped es (fun x hx => ih (he.2 x hx))⟩

theorem use (h : Bridge a γ δ) (hl : Local sh) (he : expr expressionAllowance a γ k e = true) :
    exprCheck δ k e (inExpr Inline.exprFuel e δ.constants sh) = true :=
  read rfl h hl he

#assert_axioms read [propext, Classical.choice, Quot.sound] native []
#assert_axioms use [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
