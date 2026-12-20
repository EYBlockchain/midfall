import Midfall.Compiler.Coverage.Vm.CarrySteps

/-! Compose checked lexical helpers with exact argument lists and restored return slots. -/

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

theorem Call.assign (hc : Call P key fs x vs ws d)
    (ha : ∀ m h, (engine key boundary (m+d)).args fs xs h es = done vs h)
    (hr : setMany xs ns ws = ys) : One P key fs xs (.assign ns (.call x es)) ys (d+2) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k,hk,hsk⟩ := hc (m+d) (by omega) hh
  refine ⟨k,?_,hsk⟩
  change (engine key boundary (m+d+1+1)).stmt _ _ _ _ = _
  rw [stage_succ,stage_succ]
  simp only [stage,evalStmt,evalExpr,ha,next_done,hk,hr]

theorem Call.init (hc : Call P key fs x vs ws d)
    (ha : ∀ m h, (engine key boundary (m+d)).args fs xs h es = done vs h)
    (hr : ns.zip ws ++ xs = ys) :
    One P key fs xs (.letDecl ns (some (.call x es))) ys (d+2) := by
  intro n hn h hh
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k,hk,hsk⟩ := hc (m+d) (by omega) hh
  refine ⟨k,?_,hsk⟩
  change (engine key boundary (m+d+1+1)).stmt _ _ _ _ = _
  rw [stage_succ,stage_succ]
  simp only [stage,evalStmt,evalExpr,ha,next_done,hk,hr]

theorem Call.resolved {decl : Decider.Routine.Template} (hr : Resolves fs x decl parent)
    (hb : One P key parent (decl.params.zip vs ++ zeros decl.rets) (.block decl.body) ys n)
    (hw : decl.rets.map (fun x => (Permissions.get ys x).getD (.number 0)) = ws) :
    Call P key fs x vs ws n := by
  intro m hm h hh
  obtain ⟨k,hk,hsk⟩ := hb m hm hh
  refine ⟨k,?_,hsk⟩
  rw [applyFun,hr]
  change ((engine key boundary m).stmt parent _ _ (.block decl.body)).map (recover decl.rets) = _
  rw [hk,←hw]
  rfl

#assert_axioms Call.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Call.init [propext, Classical.choice, Quot.sound] native []
#assert_axioms Call.resolved [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
