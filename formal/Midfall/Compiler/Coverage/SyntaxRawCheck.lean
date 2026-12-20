import Midfall.Compiler.Coverage.SyntaxRawPoint
import Midfall.Compiler.Coverage.SyntaxStride

/-! All preflight point checks with an input-derived loop budget. -/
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


open Midfall.Lowering (PlanView)
open PointCheck

theorem point_loop (hp : boundary ≤ p) (hu : p + 160 ≤ 2^256) (hn : i + n*128 < 2^256) :
    Exec key boundary fs xs h (loop p i (i+n*128)) (Keep xs) (25+n+2) := by
  apply stride (by decide) hn (by decide)
  intro j hj k
  apply Exec.block (after := Keep (Access.cursor PointCheck.cursor i 128 j xs))
  · exact point_ok hp hu (cursor_var (by decide))
  · rintro _ m (rfl : _ = _)
    rw [restore,Nat.sub_self,List.drop_zero]
    rfl

theorem inner_points {pv : PlanView} (sh : PointCheck.Shape pv) (hi : boundary ≤ scratch pv) :
    Runs key boundary fs xs h (inner pv) (Keep xs) (32+(plan pv).prefixG1Count) := by
  obtain ⟨_,_,_,_,_,_,hl,_,hu,_⟩ := sh
  have hn : stop pv < 2^256 := by unfold limit piPos fPos at hl; omega
  rw [PointCheck.inner,List.append_assoc,List.cons_append,List.cons_append,List.nil_append]
  apply Runs.cost (m := (plan pv).prefixG1Count + 32) _ (by omega)
  apply Exec.thenKeep ((enough _).cost (by omega))
  intro k
  apply Exec.thenKeep ((point_loop hi hu hn).cost (by omega))
  intro m
  exact (point_ok hi hu (.num _ (by decide))).keeping
    (fun _ => point_ok hi hu (.num _ (by decide))) (by omega)
    (by change 3+24 ≤ _; omega)

theorem raw_points {pv : PlanView} (sh : PointCheck.Shape pv) (hi : boundary ≤ scratch pv) :
    Runs key boundary fs xs h (body pv) (Keep xs) (32+(plan pv).prefixG1Count+2) := by
  have hh : Exec key boundary fs xs h (.block (inner pv)) (Keep xs)
      (32+(plan pv).prefixG1Count+1) := by
    apply Exec.block (inner_points sh hi)
    rintro _ m (rfl : _ = _)
    rw [restore,Nat.sub_self,List.drop_zero]
    rfl
  exact hh.one (by omega)

#assert_axioms point_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms inner_points [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_points [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
