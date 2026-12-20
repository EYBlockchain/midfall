import Midfall.Compiler.Coverage.Vm.CarryGuard

/-! The actual public accumulator guard passes the memory checker for every generated valid layout and routine set. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage.Permission.Carry

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num)
open Accumulator (shiftDecl sentinelDecl packingDecl coordDecl pointDecl validateDecl)
open Midfall.Lowering.GenAst (yvar yop ylit ycall ylet yset yexpr yif yblock)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {i d p q n m : Nat} {xs ys : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {src : U256} {cell : Cell} {s : S} {e : E}
  {x : String} {post : Vars → Heap → Prop}
  {ns : List String} {es : List E} {ws : Values} {zs : Vars}
  {P : Heap → Prop} {α : Type}
open Accumulator (first lhs rhs scratch sites leftBlock rightBlock validation msm)
open Vm.Execution (vkBase modulus)

theorem Book.invoke (hp : Book l i fs fs) (hg : Arena l cell)
    (ha : Keys.Active xs) (hs : Saved cell h) :
    Exec key boundary fs (locals xs) h
      (.assign ["success","acc_precompile_failed"]
        (ycall "validate_public_accumulator" [yvar "success",yvar "r"]))
      (Kept (Saved cell) (result xs)) 300 := by
  obtain ⟨v,hv⟩ := get_of_key ha.2
  have hx : Permissions.get (locals xs) "success" = some v := hv
  have hr : Permissions.get (locals xs) "r" = some (.number modulus) := ha.1
  apply Exec.assign (p := fun vs k => vs = [.unknown,.unknown] ∧ Saved cell k)
  · refine Eval.call (Args.exact (n := 296) (by decide)
      (.cons (Atom.var hx (by decide)) (.cons (Atom.var hr (by decide)) .nil))) ?_
    rintro n hn _ _ ⟨rfl,rfl⟩
    exact hp.validate_run hp hg hs (by omega)
  · rintro _ _ ⟨rfl,hk⟩
    exact ⟨rfl,hk⟩

theorem permissions (hc : Decider.Routine.carryCheck l i whole = true)
    (hf : Fails key [hoist evm whole]) (ha : Keys.Active xs)
    (hs : Saved (payload (vkBase l) l.vk.len) h)
    (hl : Accumulator.Layout l i) (hv : boundary ≤ vkBase l) :
    Runs key boundary [hoist evm whole] xs h Accumulator.guardCode
      (fun ys k => Keys.Active ys ∧ Saved (payload (vkBase l) l.vk.len) k) 20000 := by
  apply Runs.cost (m := 302) _ (by decide)
  apply Exec.thenExact (Exec.introOne (Atom.num _ (by decide)))
  apply Exec.cons ((Book.checked hc).invoke (arena hl hv) ha hs)
  rintro _ k ⟨rfl,hk⟩
  exact final_guard hf ha hk

#assert_axioms Book.invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms permissions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
