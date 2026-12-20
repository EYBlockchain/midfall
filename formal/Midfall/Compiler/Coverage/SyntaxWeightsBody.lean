import Midfall.Compiler.Coverage.SyntaxWeightsSave

/-! Compose memory checks for both weight sweeps, inversion and extraction. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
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

open Weights.Config (omega first weight count stop zero limit publicStop start square squareTest
  squarePost squareBody sweep sweepInit sweepTest sweepBody sweepPost denomExpr weightExpr
  batchArgs conditional invert blind blindTest blindInit blindPost blindBody instanceInit
  instanceTest instancePost instanceBody evaluateInstance save failure)
open Keys (Active)
variable {cell : Cell} {W : Weights.Config} {gp xx xn root common flag suc base : Value}
  {cs : Source.Table} {zs : Vars}

variable {second : Bool}


theorem body_run (hw : Valid cell W) (hb : Batch.Book fs) (hh : Saved cell h)
    (ha : Active xs) :
    Runs key boundary fs (outer xs flag) h W.body (Final cell W xs) (W.count+300) := by
  have hn : W.n ≤ W.count ∧ W.m ≤ W.count := by
    unfold Weights.Config.count Weights.nodeCount
    omega
  unfold Weights.Config.body
  simp only [List.append_assoc,List.singleton_append]
  apply Runs.append (start_run hw (xs := outer xs flag) (by exact ha.1)) (m := W.count+288)
    _ (by omega) (by rw [show W.start.length = 7 by rfl]; omega)
  rintro _ _ ⟨⟨xx,xn,root,rfl⟩,rfl⟩
  apply Exec.cons ((sweep_run hw hh (xx := xx) (second := false) rfl
    (by exact ha.1)).cost (by omega))
  rintro _ k ⟨rfl,hk⟩
  apply Runs.append (invert_run hw hb hk ha) (m := W.count+264)
    _ (by omega) (by rw [show W.invert.length = 5 by rfl]; omega)
  rintro _ m ⟨⟨zs,bad,rfl,hz,hkz⟩,hm⟩
  apply Exec.cons ((sweep_run hw hm (xx := xx) (second := true) rfl
    (by exact hz.1)).cost (by omega))
  rintro _ g ⟨rfl,hg⟩
  apply Runs.append (blind_run hw (by exact hz.1)) (m := W.count+196)
    _ (by omega) (by rw [show W.blind.length = 3 by rfl]; omega)
  rintro _ _ ⟨⟨w,rfl⟩,rfl⟩
  apply Runs.append (instance_run hw (by exact hz.1)) (m := 64)
    _ (by omega) (by rw [show W.evaluateInstance.length = 2 by rfl]; omega)
  rintro _ _ ⟨⟨v,rfl⟩,rfl⟩
  exact save_run hw hg hz hkz

def Done (cell : Cell) (ys : Vars) (k : Heap) : Prop :=
  (∃ zs bad, ys = outer zs bad ∧ Active zs) ∧ Saved cell k

theorem block_run (hw : Valid cell W) (hb : Batch.Book ([] :: fs)) (hh : Saved cell h)
    (ha : Active xs) :
    Exec key boundary fs (outer xs flag) h (.block W.body) (Done cell) (W.count+301) := by
  apply Exec.block (body_run hw hb hh ha)
  rintro _ _ ⟨⟨zs,xx,xn,root,bad,w,v,top,bot,middle,rfl,hz,hk⟩,hs⟩
  have he : zs.length = xs.length := by simpa [keys] using congrArg List.length hk
  refine ⟨⟨zs,bad,?_,hz⟩,hs⟩
  simp [restore,locals,evaluated,baseVars,row,prefixVars,values,outer,he]

#assert_axioms body_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms block_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
