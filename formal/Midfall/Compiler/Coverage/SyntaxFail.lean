import Midfall.Compiler.Coverage.SyntaxResolve

/-! The exact low-memory failure routine always stops within sixteen steps. -/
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


open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)
variable {parent : Funs}

def Fails (key : Option (List UInt8)) (fs : Funs) :=
  ∀ n, 16 ≤ n → ∀ v h, applyFun (engine key boundary n) fs "fail" [v] h = stopped

theorem Fails.push (hf : Fails key fs) : Fails key ([]::fs) := by
  intro n hn v h
  exact hf n hn v h

theorem fail_body : Exec key boundary fs [("sel",v)] h (.block (failFDecl
    (c := ExternalCalls.none) (g := ExternalGas.any)).body) Stops 16 := by
  apply Exec.block (after := Stops) _ (fun _ _ hh => hh)
  apply Exec.thenKeep
  · exact Free.store (n := 9) (.num 0 (by decide)) (Free.two (n := 2) rfl
      (Atom.num 224 (by decide)).free (Atom.var (v := v) (x := "sel") rfl (by decide)).free
      (by decide) (by decide)) (by decide) (.inr (.inl (by decide))) (by decide)
  intro k
  exact Exec.one (Exec.halt (.inr rfl) (n := 9) (.num 0 (by decide)) (.num 4 (by decide))
    (.inr (.inl (by decide))) (by decide)) (by decide)

theorem Fails.of_resolve (hf : Resolves fs "fail" failFDecl parent) : Fails key fs := by
  intro n hn v h
  have hh := (fail_body (fs := parent) (v := v) (h := h) (key := key) n hn).stops
  rw [applyFun,hf]
  change ((engine key boundary n).stmt parent [("sel",v)] h _).map _ = _
  rw [hh]
  rfl

theorem Fails.block (hf : Fails key fs) (err : Nat) (hd : 22 ≤ d) :
    Exec key boundary fs xs h (.block [.exprStmt (.call "fail" [num err])]) Stops d := by
  have hh : Eval key boundary ([]::fs) xs h (.call "fail" [num err]) (fun _ _ => False) 18 := by
    refine Eval.call (Args.exact (n := 16) (by decide)
      (.cons (Atom.num _ (by decide)) .nil)) ?_
    rintro n hn _ _ ⟨rfl,rfl⟩
    exact .inl (hf.push n (by omega) _ _)
  apply Exec.cost (d := 21) _ (by omega)
  exact Exec.block ((Exec.effect (post := Stops) hh fun _ _ h' => h').one (by decide))
    (fun _ _ h' => h')

theorem Fails.cond (hf : Fails key fs) (err : Nat)
    (he : Free key boundary fs xs h e n) (hn : 22 ≤ n) :
    Exec key boundary fs xs h (.cond e [.exprStmt (.call "fail" [num err])]) (Exact xs h) (n+1) :=
  Exec.rejectPure he (hf.block _ hn)

#assert_axioms Fails.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms fail_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fails.of_resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fails.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fails.cond [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
