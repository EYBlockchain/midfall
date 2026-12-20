import Midfall.Compiler.Coverage.SyntaxFrontGuard
import Midfall.Compiler.PointCheck.Program

/-! The preflight point checks use exactly one scratch pair. -/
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


open PointCheck

theorem point_test (hp : boundary ≤ p) (hu : p + 160 ≤ 2^256) :
    Exec key boundary fs xs h (test p) (Keep xs) 19 := by
  have hh : Eval key boundary fs xs h (call p) Single 16 :=
    Eval.weaken
      (Eval.staticcall (Atom.num _ (n := 5) (by decide)) (.num _ (by decide))
        (.num p (by decide)) (.num 160 (by decide))
        (.num 0 (by decide)) (.num 0 (by decide)) (by decide)
        (word_range (.inr (.inr ⟨hp,hu⟩)) (by omega) (by decide))
        (.inl rfl) (d := 16) (by decide)) (fun _ _ h' => ⟨_,h'.1⟩) le_rfl
  exact Exec.reject (Eval.one rfl hh (by decide)) (fun _ => Exec.abort (by decide))

theorem point_ok (hp : boundary ≤ p) (hu : p + 160 ≤ 2^256)
    (he : Atom key boundary fs xs h e v 2) :
    Runs key boundary fs xs h (point p e) (Keep xs) 24 := by
  apply Exec.thenKeep
  · exact Exec.keep (Eval.callData (.num p (by decide)) he (.num 128 (by decide))
      (by decide) (word_range (.inr (.inr ⟨hp,by omega⟩)) (by omega) (by decide)) (by decide))
  intro k
  apply Exec.thenKeep
  · exact Exec.keep (Eval.store (n := 2) (.num (p+128) (by decide)) (.num 0 (by decide))
      (by decide) (word_address (by omega) (by omega)) (by decide))
  intro k'
  exact ((point_test hp hu).one (by decide)).cost (by decide)

theorem enough (q : Nat) :
    Exec key boundary fs xs h (longEnough q) (Keep xs) 13 := by
  have ha : Atom key boundary fs xs h (.builtin .calldatasize []) .unknown 3 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  exact Exec.reject (Free.single (Free.two rfl ha.free (Atom.num q (by decide)).free
    (by decide) (by decide))) (fun _ => Exec.abort (by decide))

#assert_axioms point_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms enough [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
