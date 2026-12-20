import Midfall.Compiler.Coverage.Flow.AccessRecover

/-! Prove the pairing helper can read both G1 inputs and G2 key points and read back its result. -/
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

/-- Keep the argument order of the generated call: the helper reads the verifier's
right-hand pairing slot through its first parameter. -/
def params (l : Final.Layout) (s r : Value) : Vars :=
  [("success",s),("lhs_mptr",.number (word l.rhs)),("rhs_mptr",.number (word l.lhs)),("ret",r)]

def frame (l : Final.Layout) (s r : Value) : Vars :=
  ("scratch",.number (word l.scratch)) :: params l s r

theorem ret_mem : "ret" ∈ keys (frame l v u) := by
  simp [keys,frame,params]

theorem scratch (hd : 1 ≤ d) :
    Atom key boundary fs (frame l v u) h (.var "scratch") (.number (word l.scratch)) d :=
  Atom.var rfl hd

theorem add (i : Nat) :
    Atom key boundary fs (frame l v u) h (Final.addOffset i) (.number (word (l.scratch+i))) 6 :=
  Atom.plus (n := 2) (scratch (by decide)) (.num _ (by decide)) (by decide) (by decide)

theorem moves (hw : Pair l) :
    Runs key boundary fs (frame l v u) h (Final.moves l) (Keep (frame l v u)) 22 := by
  rw [Final.moves]
  apply Exec.thenKeep (move (scratch (by decide)) (.var rfl (by decide))
    (hw.scratch.prefix (by decide)) hw.rhs (by decide) (by decide))
  intro k
  apply Exec.thenKeep (move (add 128) (.num _ (by decide))
    (hw.scratch.inside (by decide)) hw.g2 (by decide) (by decide))
  intro k
  apply Exec.thenKeep (move (add 384) (.var rfl (by decide))
    (hw.scratch.inside (by decide)) hw.lhs (by decide) (by decide))
  intro k
  exact (move (add 512) (.num _ (by decide))
    (hw.scratch.inside (by decide)) hw.neg (by decide) (d := 18) (by decide)).one (by decide)

theorem answerFlag (hw : Pair l) (hd : 10 ≤ d) :
    Free key boundary fs (frame l v u) h Final.answerOK d := by
  have hp := hw.scratch.prefix (m := 32) (by decide)
  exact Free.two (n := 7) rfl (.var ret_mem (by decide))
    (Free.two (n := 4) rfl
      (Atom.load (scratch (d := 1) (by decide)) (by decide) hp.load (by decide)).free
      (Atom.num 1 (by decide)).free (by decide) (by decide)) (by decide) hd

#assert_axioms ret_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms add [propext, Classical.choice, Quot.sound] native []
#assert_axioms moves [propext, Classical.choice, Quot.sound] native []
#assert_axioms answerFlag [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
