import Midfall.Compiler.Coverage.SyntaxBatchLoop

/-! The batch has at least two words, so the single-word branch is unreachable. -/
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


theorem in_order (ha : Atom key boundary fs xs h a (.number (word p)) n)
    (hc : Atom key boundary fs xs h c (.number (word q)) n) (hn : 1 ≤ n)
    (hl : q ≤ p) (hu : p < 2^256) (hd : n+3 ≤ d) :
    Atom key boundary fs xs h (.builtin .lt [a,c]) (.number 0) d := by
  have hh := Atom.lt ha hc hn hu (hl.trans_lt hu) hd
  rwa [ite_eq_right (not_lt.mpr hl)] at hh

theorem prepared (hf : Fits cell p q count) (hs : Saved cell h) (hd : 40 ≤ d)
    (hb : Steps cell key fs (walk p q count 0 suc modVal (read key h p)) h b post d) :
    Steps cell key fs (params p q count suc modVal (.number 0) (.number 0)) h
      (beginBody single ++ b) post (d+10) := by
  have hh := hf.high
  have lo : boundary ≤ p := by have := hf.low; have := hf.space; omega
  have hi : p+32 ≤ 2^256 := by omega
  apply thenExec (Exec.setOne (Atom.var (x := "success") (v := suc) rfl (by omega)))
  apply Act.thenExact (Act.leave hs (Free.one (n := 2) rfl
    (Atom.var (x := "ret") (v := suc) rfl (by decide)).free (by decide) (by omega)) (by omega))
  apply thenExec (skip (in_order (n := 2)
    (.var (v := .number (word (p+32*(count+2)))) rfl (by decide))
    (.var (v := .number (word p)) rfl (by decide)) (by decide) (by omega) hh (by omega)))
  apply thenExec (Exec.introOne (Atom.minus (n := 2)
    (.var (v := .number (word (p+32*(count+2)))) rfl (by decide))
    (.var (v := .number (word p)) rfl (by decide)) (by decide) (by omega) hh (by omega)))
  rw [Nat.add_sub_cancel_left]
  apply Act.thenExact (Act.leave hs (Free.one (n := 2) rfl
    (Atom.var (x := "count_bytes") (v := .number (word (32*(count+2)))) rfl
      (by decide)).free (by decide) (by omega)) (by omega))
  apply thenExec (skip (Atom.falseEq (n := 2)
    (.var (v := .number (word (32*(count+2)))) rfl (by decide))
    (.num 32 (by decide)) (by decide) (by omega) (by omega) (by decide) (by omega)))
  apply thenExec (Exec.introOne (Atom.var (x := "scratch_mptr") (v := .number (word q))
    rfl (by omega)))
  apply thenExec (Exec.introOne (Atom.wordLoad (n := 2)
    (.var (v := .number (word p)) rfl (by decide)) lo hi (by decide) (by omega)))
  apply Act.thenExact (Act.reject hs (Free.one (n := 8) rfl
    (Free.two (n := 2) rfl (Atom.var (v := read key h p) rfl (by decide)).free
      (Atom.var (v := modVal) rfl (by decide)).free (by decide) (by decide))
      (by decide) (by omega)) (by omega))
  apply thenExec ((Exec.introOne (Atom.plus (n := 2) (d := 8)
    (.var (v := .number (word p)) rfl (by decide)) (.num 32 (by decide))
    (by decide) (by decide))).cost (by omega))
  exact hb

#assert_axioms in_order [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Batch
