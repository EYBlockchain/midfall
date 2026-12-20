import Midfall.Compiler.Coverage.SyntaxBatchFrame

/-! Batch inversion leaves on precompile failure and continues with exact backward pointers. -/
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


theorem response (hh : get xs "ret" = some .unknown) (hd : 16 ≤ d) :
    Atom key boundary fs xs h
      (.builtin .and [.var "ret",.builtin .eq [.builtin .returndatasize [],num 32]]) .unknown d :=
  Atom.binary (n := 12) (.var hh (by decide))
    (Atom.binary (n := 5) (v := .unknown)
      (Atom.builtin (n := 1) (v := .unknown) (by decide) .nil rfl (by decide))
      (.num _ (by decide)) (by decide) rfl (by decide)) (by decide) rfl (by omega)

theorem read_back (hf : Fits cell p q count)
    (hv : get xs "gp_mptr" = some (.number (word (q+32*count)))) (hd : 8 ≤ d) :
    Atom key boundary fs xs (forget h (q+32*count) 32)
      (.builtin .mload [.var "gp_mptr"]) .unknown d := by
  obtain ⟨hl,hu,_⟩ := hf.scratch (i := count) le_rfl
  have hh := Atom.wordLoad (key := key) (fs := fs) (h := forget h (q+32*count) 32)
    (Atom.var hv (n := 2) (by decide)) hl (by omega) (by decide) (d := d) (by omega)
  rwa [read_after_call] at hh

theorem invert (hf : Fits cell p q count) (hs : Saved cell h) (hd : 40 ≤ d)
    (hb : ∀ k, Saved cell k → Steps cell key fs (back p q count count suc modVal last) k b post d) :
    Steps cell key fs (loaded p q count suc modVal last) h
      (invertBody (num gasN) ++ b) post (d+8) := by
  obtain ⟨hl,hu,ha⟩ := hf.scratch (i := count) le_rfl
  have low : 32 ≤ q+32*count := le_trans (by decide : 32 ≤ boundary) hl
  have hk := hs.forget (ha.sub (i := q+32*count) (j := 32) le_rfl (by omega))
  apply thenExec ((call hf).cost (by omega))
  apply thenExec (Exec.setOne (response rfl (by omega)))
  apply thenExec (Exec.setOne (Atom.unary (n := 2) (v := .unknown)
    (.var (v := .unknown) rfl (by decide)) (by decide) rfl (by omega)))
  apply Act.thenExact (Act.leave hk (Free.one (n := 2) rfl
    (Atom.var (v := .unknown) rfl (by decide)).free (by decide) (by omega)) (by omega))
  apply thenExec (Exec.introOne (read_back hf rfl (by omega)))
  apply thenExec (Exec.introOne (Atom.var (v := .number (word p)) rfl (by omega)))
  apply thenExec (Exec.introOne (Atom.plus (n := 2)
    (.var (v := .number (word p)) rfl (by decide)) (.num 32 (by decide))
    (by decide) (by omega)))
  apply thenExec ((Exec.setOne (Atom.minus (n := 2) (d := 8)
    (.var (v := .number (word (q+32*count))) rfl (by decide)) (.num 32 (by decide))
    (by decide) low (by omega) (by decide))).cost (by omega))
  exact hb _ hk

#assert_axioms response [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_back [propext, Classical.choice, Quot.sound] native []
#assert_axioms invert [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
