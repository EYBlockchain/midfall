import Midfall.Compiler.Coverage.Vm.CarryLeft
import Midfall.Compiler.Coverage.Vm.CarryRight

/-! Both scalar checks and both point decoders run in the actual validation declaration with one preserved key image. -/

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

def Kept (P : Heap → Prop) (xs ys : Vars) (h : Heap) : Prop := ys = xs ∧ P h

theorem Many.runs (hb : Many P key fs xs b ys d) (hh : P h) :
    Runs key boundary fs xs h b (Kept P ys) d := by
  intro n hn
  obtain ⟨k,hk,hsk⟩ := hb n hn hh
  exact .inr ⟨_,_,hk,rfl,hsk⟩

theorem validation_body (hp : Book l i parent parent) (ha : Arena l cell) (hh : Saved cell h) :
    Runs key boundary ([]::parent) (initial v (.number 0) (.number 0)) h
      (validation (scratch l) i (sites l)) (Kept (Saved cell) (rhsFinal l i v)) 280 := by
  rw [validation,List.append_assoc]
  apply Runs.append (lead.runs hh) _ (m := 260) (by decide)
    (by change 9 + 260 ≤ 280; decide)
  rintro _ k ⟨rfl,hk⟩
  apply Runs.append ((left hp ha).runs hk) _ (m := 240) (by decide)
    (by change 4 + 240 ≤ 260; decide)
  rintro _ t ⟨rfl,ht⟩
  exact (right hp ha).runs ht

theorem Book.validate_run (hb : Book l i fs parent) (hp : Book l i parent parent)
    (ha : Arena l cell) (hh : Saved cell h) (hd : 281 ≤ d) :
    Finishes (applyFun (engine key boundary d) fs "validate_public_accumulator"
      [v,.number modulus] h) (fun vs k => vs = [.unknown,.unknown] ∧ Saved cell k) := by
  apply Resolves.run (pr := Kept (Saved cell) (initial v .unknown .unknown))
    hb.validate _ _ hd
  · apply Exec.block (after := Kept (Saved cell) (rhsFinal l i v)) (validation_body hp ha hh)
    rintro _ k ⟨rfl,hk⟩
    exact ⟨rfl,hk⟩
  · rintro _ k ⟨rfl,hk⟩
    exact ⟨rfl,hk⟩

#assert_axioms Many.runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms validation_body [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.validate_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
