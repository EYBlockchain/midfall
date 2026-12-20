import Midfall.Compiler.Coverage.SyntaxCtorFixed
import Midfall.Compiler.Coverage.SyntaxClear
import Midfall.Compiler.Coverage.SyntaxStop

/-! All dynamic constructor addresses are bounded, including each wide MSM input word. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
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

open Constructor
open Direct (num word)
variable {l : Constructor.Layout}
def ready (l : Constructor.Layout) := ("msm_scratch",Value.number (word l.wide))::vars

theorem wide_size (hl : l.Fits) : 32*l.words < 2^256 := by
  obtain ⟨_,h₁,h₂,_⟩ := hl
  change 4096+800 ≤ l.wide at h₁
  change l.wide + 32*l.words ≤ _ at h₂
  omega

theorem wide_clear (hl : l.Fits) :
    Exec key boundary fs (ready l) h (clear "msm_scratch" l.words)
      (Keep (ready l)) (24+l.words+2) :=
  clear_range (x := "off") (dst := "msm_scratch") (p := l.wide) (e := num (32*l.words))
    (by decide) rfl (le_trans (show boundary ≤ 4096+800 by decide) hl.2.1)
    hl.2.2.1 (wide_size hl) (fun _ _ _ => Atom.num _ (by decide))

theorem first_read :
    Free key boundary fs (ready l) h (Test.read none).emit 10 :=
  (Atom.load (p := 4096) (n := 2) (Atom.var (x := "scratch") rfl (by decide))
    (by decide) (by decide) (by decide)).free

theorem later_read (i : Nat) (hi : i ≤ 96) :
    Free key boundary fs (ready l) h (Test.read (some i)).emit 10 := by
  have ha : Atom key boundary fs (ready l) h (addr (some i)) (.number (word (4096+i))) 7 :=
    Atom.plus (n := 2) (.var (v := .number (word 4096)) rfl (by decide))
      (.num i (by decide)) (by decide) (by decide)
  exact (ha.load (by decide) (.inr (word_address (by unfold boundary; omega) (by omega)))
    (d := 10) (by decide)).free

theorem wide_result : Free key boundary fs (ready l) h zero4.emit 20 :=
  Free.two (n := 15) rfl
    (Free.two rfl first_read (later_read 32 (by decide)) (by decide) (by decide))
    (Free.two rfl (later_read 64 (by decide)) (later_read 96 (by decide)) (by decide) (by decide))
    (by decide) (by decide)

theorem identity_result :
    Free key boundary fs (ready l) h (Test.iszero (.eq (.read none) (.lit 1))).emit 20 :=
  Free.one (n := 15) rfl
    (Free.two rfl first_read (Atom.num 1 (by decide)).free (by decide) (by decide))
    (by decide) (by decide)

#assert_axioms wide_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide_clear [propext, Classical.choice, Quot.sound] native []
#assert_axioms first_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms later_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms wide_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms identity_result [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Ctor
