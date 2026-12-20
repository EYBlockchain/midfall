import Midfall.Compiler.Coverage.SyntaxBatchLocals

/-! One forward iteration writes exactly one partial product, including all early exits. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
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

open Weights.Batch (beginBody forward forwardTest forwardBody bridgeBody stores
  invertBody backward backwardTest backwardBody endBody)
open Early
variable {cell : Cell} {count gasN : Nat} {suc gp last modVal : Value} {single : Body}


theorem compare (hf : Fits cell p q count) (hi : i ≤ count) :
    Atom key boundary fs (walk p q count i suc modVal gp) h forwardTest
      (.number (if i < count then 1 else 0)) 16 := by
  have hh := hf.high
  have he : Atom key boundary fs (walk p q count i suc modVal gp) h
      (.builtin .sub [.var "mptr_end",num 32]) (.number (word (p+32*(count+1)))) 9 := by
    rw [show p + 32*(count+1) = p + 32*(count+2)-32 by omega]
    exact Atom.minus (n := 2) (.var (v := .number (word (p+32*(count+2)))) rfl (by decide))
      (.num _ (by decide)) (by decide) (by omega) hh (by decide)
  rw [show (if i < count then (1 : U256) else 0) =
    (if p+32*(i+1) < p+32*(count+1) then 1 else 0) by split <;> split <;> first | rfl | omega]
  exact Atom.lt (.var (v := .number (word (p+32*(i+1)))) rfl (by decide))
    he (by decide) (by omega) (by omega) (by decide)

theorem step (hf : Fits cell p q count) (hi : i < count) (hs : Saved cell h) :
    Act cell key fs (walk p q count i suc modVal gp) h (.block forwardBody)
      (At cell p q count (i+1) suc modVal) 96 := by
  let addr := p + 32*(i+1)
  let src := read key h addr
  let heap := forget h (q+32*i) 32
  have hh := hf.high
  obtain ⟨hl,hu,_⟩ := hf.input (i := i+1) (by omega)
  obtain ⟨hl',hu',ha⟩ := hf.scratch hi.le
  let dest := ("x",src)::walk p q count (i+1) suc modVal .unknown
  apply Act.block (post := Exact dest heap)
  · apply thenExec (Exec.introOne (Atom.wordLoad (n := 2)
      (.var (v := .number (word addr)) rfl (by decide)) hl hu (by decide) (by decide)))
    apply Act.thenExact (Act.reject hs (Free.one (n := 8) rfl
      (Free.two (n := 2) rfl (Atom.var (v := src) rfl (by decide)).free
        (Atom.var (v := modVal) rfl (by decide)).free (by decide) (by decide))
          (by decide) (by decide)) (by decide))
    apply thenExec (Exec.setOne (Free.modular (.inl rfl) (n := 2)
      (Atom.var (v := gp) rfl (by decide)).free (Atom.var (v := src) rfl (by decide)).free
      (Atom.var (v := modVal) rfl (by decide)).free (by decide) (by decide)))
    apply thenExec (Exec.store (n := 2)
      (.var (v := .number (word (q+32*i))) rfl (by decide))
      (.var (v := .unknown) rfl (by decide)) hl' (by omega) (by decide) (by decide))
    apply thenExec (Exec.setOne (Atom.plus (n := 2)
      (.var (v := .number (word addr)) rfl (by decide)) (.num 32 (by decide))
      (by decide) (by decide)))
    apply thenExec (Exec.setOne (Atom.plus (n := 2)
      (.var (v := .number (word (q+32*i))) rfl (by decide)) (.num 32 (by decide))
      (by decide) (by decide)))
    apply Steps.of_runs
    apply Runs.cost (m := 1) _ (by decide)
    apply Runs.nil
    dsimp only [dest,walk,cursor]
    rw [show p+32*(i+1+1) = addr+32 by unfold addr; omega,
      show q+32*(i+1) = q+32*i+32 by omega]
    exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    exact ⟨⟨.unknown,rfl⟩,hs.forget (ha.sub le_rfl (by omega))⟩

#assert_axioms compare [propext, Classical.choice, Quot.sound] native []
#assert_axioms step [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
