import Midfall.Compiler.Coverage.SyntaxAddress

/-! Exact local-variable invariants across scoped blocks and early rejection. -/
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

def Stops (_ : Vars) (_ : Heap) : Prop := False

theorem Finishes.stops {r : Result Vars} (hr : Finishes r Stops) : r = stopped :=
  hr.elim id fun ⟨_,_,_,p⟩ => False.elim p

theorem restore_append (xs ys : Vars) : restore xs (ys ++ xs) = xs := by
  rw [restore,List.length_append,Nat.add_sub_cancel,List.drop_left]

theorem Exec.fixed (he : Atom key lim fs xs h a v n) :
    Exec key lim fs xs h (.letDecl [x] (some a)) (Keep ((x,v)::xs)) (n+1) :=
  Exec.init he fun _ _ ⟨hh,_⟩ => by rw [hh]; rfl

theorem Exec.update (he : Atom key lim fs xs h a v n) :
    Exec key lim fs xs h (.assign [x] a) (Keep (Permissions.set xs x v)) (n+1) :=
  Exec.assign he fun _ _ ⟨hh,_⟩ => by rw [hh]; rfl

theorem Exec.keep (he : Eval key lim fs xs h e ePost n) :
    Exec key lim fs xs h (.exprStmt e) (Keep xs) (n+1) :=
  Exec.effect he fun _ _ _ => rfl

theorem Exec.reject (he : Eval key lim fs xs h e Single n)
    (hb : ∀ k, Exec key lim fs xs k (.block b) Stops n) :
    Exec key lim fs xs h (.cond e b) (Keep xs) (n+1) := by
  intro m hm
  cases m with
  | zero => omega
  | succ m =>
    have hd := Nat.le_of_succ_le_succ hm
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (he m hd).bind
    rintro _ k ⟨v,rfl⟩
    dsimp only [onTrue]
    rw [(hb k m hd).stops]
    cases Permissions.test v with
    | none => exact .inr ⟨xs,k,rfl,rfl⟩
    | some v => cases v <;> first | exact .inl rfl | exact .inr ⟨xs,k,rfl,rfl⟩

theorem Exec.thenKeep {t : S} {rest : Body}
    (hs : Exec key lim fs xs h t (Keep ys) d)
    (hb : ∀ k, Runs key lim fs ys k rest post d) :
    Runs key lim fs xs h (t::rest) post (d+1) :=
  hs.cons fun _ k hh => by unfold Keep at hh; rw [hh]; exact hb k

theorem Exec.scopedBlock (hr : Runs key lim (YulSemantics.hoist evm b :: fs) xs h b (Keep ys) d) :
    Exec key lim fs xs h (.block b) (Keep (restore xs ys)) (d+1) :=
  Exec.block hr fun _ _ hy => congrArg (restore xs) hy

theorem Runs.keeping {a : Body} (ha : Runs key lim fs xs h a (Keep ys) d)
    (hb : ∀ k, Runs key lim fs ys k b post n)
    (hl : d ≤ m) (hr : a.length+n ≤ m) :
    Runs key lim fs xs h (a ++ b) post m :=
  ha.append (fun _ k hy => by unfold Keep at hy; rw [hy]; exact hb k) hl hr

#assert_axioms Finishes.stops [propext, Classical.choice, Quot.sound] native []
#assert_axioms restore_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.update [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.reject [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.thenKeep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.scopedBlock [propext, Classical.choice, Quot.sound] native []
#assert_axioms Runs.keeping [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
