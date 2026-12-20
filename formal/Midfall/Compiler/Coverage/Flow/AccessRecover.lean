import Midfall.Compiler.Coverage.Flow.AccessLeave

/-! Recover one result after a helper returns, including paths taken through an early leave. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open YulSemantics (hoist)
open Permissions Syntax.Access
open Direct (num word)

set_option maxRecDepth 16384
set_option maxHeartbeats 650000

namespace ClosingAccess

variable {key : Option (List UInt8)} {fs parent : Funs} {xs ys : Vars} {h k : Heap}
    {x : String} {a c e : E} {b whole : Body} {v u : Value} {p q i j n m d : Nat}
    {post : Vars → Heap → Prop} {l : Final.Layout} {z : Batch.Layout}
    {plan : Vm.Plan}

theorem Allowed.block (ha : Allowed key (hoist evm b :: fs) xs h b d) (hd : d+1 ≤ n) :
    ((engine key boundary n).stmt fs xs h (.block b)).isSome = true := by
  cases n with
  | zero => omega
  | succ n =>
    rw [stage_succ]
    simp only [stage,evalStmt,trim]
    exact next_ok (ha n (by omega)) (fun _ _ _ _ _ => rfl)

theorem one_return (z : Permissions.Flow Vars) :
    Finishes (some (recover [x] z)) Single := by
  rcases z with ⟨more,returned⟩
  rcases more with _|⟨xs,h⟩ <;> cases returned <;>
    first | exact .inl rfl | exact .inr ⟨_,_,rfl,_,rfl⟩

theorem call_allowed {decl : Decider.Routine.Template} {name : String} {vs : Values}
    (hr : Resolves fs name decl parent) (hx : decl.rets = [x])
    (ha : Allowed key (hoist evm decl.body :: parent)
      (decl.params.zip vs ++ zeros decl.rets) h decl.body d)
    (hd : d+1 ≤ n) :
    Finishes (applyFun (engine key boundary n) fs name vs h) Single := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp (ha.block hd)
  rw [applyFun,hr]
  change Finishes (((engine key boundary n).stmt parent
    (decl.params.zip vs ++ zeros decl.rets) h (.block decl.body)).map (recover decl.rets)) _
  rw [hz,hx,Option.map_some]
  exact one_return z

#assert_axioms Allowed.block [propext, Classical.choice, Quot.sound] native []
#assert_axioms one_return [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_allowed [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
