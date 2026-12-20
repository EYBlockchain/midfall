import Midfall.Compiler.Coverage.SyntaxPureCheck
import Midfall.Compiler.Decider.Routines

/-! Use successful routine checks directly in the memory interpreter. -/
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


open Decider (Routine.Template)
open YulSemantics (lookupFun hoist)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)
open Midfall.Yul.Bridge (Dialect)
variable {decl : Decider.Routine.Template} {parent : Funs} {whole : Body}

/-- Calls are resolved lexically, even when the caller introduces a new scope. -/
def Resolves (fs : Funs) (x : String) (decl : Decider.Routine.Template) (parent : Funs) :=
  lookupFun fs x = some (⟨decl.params,decl.rets,decl.body⟩,parent)

theorem Resolves.push (hh : Resolves fs x decl parent) : Resolves ([]::fs) x decl parent := hh

theorem Resolves.checked (hh : Decider.Routine.check whole x decl = true) :
    Resolves [hoist evm whole] x decl [hoist evm whole] := by
  let impl := (Dialect ExternalCalls.none ExternalGas.any).Builtin
  have found := Decider.Routine.checked (c := ExternalCalls.none) (gas := ExternalGas.any) hh
  have hv : lookupFun (liftF impl [hoist evm whole]) x =
      some (⟨decl.params,decl.rets,decl.body⟩,liftF impl [hoist evm whole]) := by
    rw [lift_block]
    exact found
  obtain ⟨fd,tail,he,hd,_⟩ := Permissions.resolve hv
  have he' : tail = [hoist evm whole] := by
    rw [lookupFun] at he
    split at he
    · exact (Prod.mk.inj (Option.some.inj he)).2.symm
    · contradiction
  cases fd
  exact he.trans (by cases hd; rw [he'])

theorem Resolves.run {pr : Vars → Heap → Prop} (hh : Resolves fs x decl parent)
    (ht : Exec key lim parent (decl.params.zip vs ++ zeros decl.rets) h (.block decl.body) pr d)
    (hp : ∀ ys k, pr ys k → ePost (decl.rets.map (fun x =>
      (get ys x).getD (.number 0))) k)
    (hd : d ≤ n) : Finishes (applyFun (engine key lim n) fs x vs h) ePost := by
  rw [applyFun,hh]
  change Finishes (((engine key lim n).stmt parent (decl.params.zip vs ++ zeros decl.rets) h
    (.block decl.body)).map (recover decl.rets)) _
  rcases ht n hd with ht | ⟨ys,k,ht,hk⟩
  · rw [ht]; exact .inl rfl
  · rw [ht]; exact .inr ⟨_,_,rfl,hp _ _ hk⟩

#assert_axioms Resolves.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolves.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Resolves.run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
