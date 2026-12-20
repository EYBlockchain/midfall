import Midfall.Compiler.Coverage.SyntaxFail

/-! Unconditional calls to the standard failure routine terminate permission analysis. -/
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


theorem Fails.run (hf : Fails key fs) (err : Nat) (hd : 20 ≤ d) :
    Runs key boundary fs xs h [.exprStmt (.call "fail" [num err])] Stops d := by
  have hh : Eval key boundary fs xs h (.call "fail" [num err]) (fun _ _ => False) 18 := by
    refine Eval.call (Args.exact (n := 16) (by decide)
      (.cons (Atom.num _ (by decide)) .nil)) ?_
    rintro n hn _ _ ⟨rfl,rfl⟩
    exact .inl (hf n (by omega) _ _)
  exact ((Exec.effect (post := Stops) hh fun _ _ h' => h').one (by decide)).cost hd

#assert_axioms Fails.run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
