import Midfall.Compiler.Coverage.SyntaxFree

/-! Precompile checks accept all abstract responses and terminate cleanly on rejection. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

theorem Exec.halt {op : Op} (ho : op = .ret ∨ op = .revert)
    (ha : Atom key lim fs xs h a (.number (word p)) n)
    (hc : Atom key lim fs xs h c (.number (word q)) n)
    (hr : Range lim (word p).toNat (word q).toNat) (hn : 1 ≤ n) :
    Exec key lim fs xs h (.exprStmt (.builtin op [a,c])) Stops (n+4) := by
  refine Exec.effect (p := fun _ _ => False)
    (Eval.operands hn (.cons ha (.cons hc .nil)) ?_ ?_) (by simp)
  · left
    rcases ho with rfl|rfl <;> simp only [operate,opHalt,hr,ite_true]
  · simp

theorem Exec.abort (hd : 7 ≤ d) :
    Exec key lim fs xs h (.block [.exprStmt (.builtin .revert [num 0,num 0])]) Stops d := by
  have hh : Exec key lim ([]::fs) xs h (.exprStmt (.builtin .revert [num 0,num 0])) Stops 5 :=
    Exec.halt (.inr rfl) (.num 0 (n := 1) (by decide)) (.num 0 (by decide)) (.inl rfl) (by decide)
  have he : Exec key lim fs xs h (.block [.exprStmt (.builtin .revert [num 0,num 0])]) Stops 7 :=
    Exec.block (hh.one (by decide)) (fun _ _ h' => h')
  exact he.cost hd

theorem Args.singleton (he : Eval key lim fs xs h e Single n) (hn : 1 ≤ n) :
    Args key lim fs xs h [e] Single (n+1) := by
  apply Args.cons (Args.nil (p := fun es k => es = [] ∧ k = h) ⟨rfl,rfl⟩ hn)
  rintro _ _ ⟨rfl,rfl⟩
  apply he.weaken _ le_rfl
  rintro _ _ ⟨v,rfl⟩
  exact ⟨v,rfl,v,rfl⟩

theorem Eval.one {op : Op} (ho : OneOp op = true) (he : Eval key lim fs xs h e Single n)
    (hn : 1 ≤ n) : Eval key lim fs xs h (.builtin op [e]) Single (n+2) := by
  apply Eval.builtin (Args.singleton he hn)
  rintro _ m ⟨v,rfl⟩
  obtain ⟨u,hv⟩ := single_op (key := key) (lim := lim) (h := m) ho v
  exact .inr ⟨_,_,hv,u,rfl⟩

theorem size_check (q : Nat) :
    Free key lim fs xs h
      (.builtin .iszero [.builtin .eq [.builtin .returndatasize [],num q]]) 10 := by
  have ha : Atom key lim fs xs h (.builtin .returndatasize []) .unknown 3 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  exact Free.one (n := 7) rfl
    (Free.two rfl ha.free (Atom.num q (by decide)).free (by decide) (by decide))
    (by decide) (by decide)

#assert_axioms Exec.halt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.abort [propext, Classical.choice, Quot.sound] native []
#assert_axioms Args.singleton [propext, Classical.choice, Quot.sound] native []
#assert_axioms Eval.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms size_check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
