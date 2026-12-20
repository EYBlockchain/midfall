import Midfall.Compiler.Coverage.Flow.AccessPairHelper

/-! The unbatched final pairing safely reaches a return or rejection, with no fall-through path. -/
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

def Checked (fs : Funs) (l : Final.Layout) :=
  Resolves fs "ec_pairing" (Final.declaration l ExternalCalls.none ExternalGas.any) fs

theorem invoke (hw : Pair l) (hf : Fails key fs) (hc : Checked fs l)
    (hs : "success" ∈ keys xs) :
    Eval key boundary fs xs h (Final.invoke l) Single 80 := by
  obtain ⟨v,hv⟩ := get_of_key hs
  have ha := Args.exact (key := key) (lim := boundary) (fs := fs) (h := h)
    (n := 76) (by decide)
    (.cons (Atom.var hv (by decide))
      (.cons (Atom.num l.rhs (by decide)) (.cons (Atom.num l.lhs (by decide)) .nil)))
  apply Eval.call ha
  rintro d hd _ _ ⟨rfl,rfl⟩
  exact resolved hw hf ((show 69 ≤ 76 + 3 by decide).trans hd) hc

theorem pairing (hw : Pair l) (hf : Fails key fs) (hc : Checked fs l)
    (hs : "success" ∈ keys xs) :
    Runs key boundary fs xs h (Final.pairing l) (Same xs) 83 := by
  rw [Final.pairing]
  apply Exec.thenExact (guardFlag hf hs _ (by decide))
  exact (Exec.assign (invoke hw hf hc hs) (fun _ _ _ => keys_setMany ..)).one (by decide)

theorem finish (hw : Pair l) (hf : Fails key fs) (hs : "success" ∈ keys xs) :
    Runs key boundary fs xs h (Final.finish l) Stops 30 := by
  rw [Final.finish]
  apply Exec.thenExact (guardFlag hf hs _ (by decide))
  apply Exec.thenKeep (Free.store (n := 4) (.num _ (by decide)) (Atom.num 1 (by decide)).free
    (by decide) (word_address hw.result.1 hw.result.2) (by decide))
  intro k
  exact (Exec.halt (.inl rfl) (n := 23) (.num _ (by decide)) (.num _ (by decide))
    (hw.result.range (by decide)) (by decide)).one (by decide)

theorem plain (hw : Pair l) (hf : Fails key fs) (hc : Checked fs l)
    (hs : "success" ∈ keys xs) (hd : 83 ≤ d) :
    Runs key boundary fs xs h (Final.pairing l ++ Final.finish l) Stops d := by
  apply Runs.append (pairing hw hf hc hs) (m := 30) _ hd (by change 2 + 30 ≤ d; omega)
  intro ys k hy
  exact finish hw hf (by rw [show keys ys = keys xs from hy]; exact hs)

#assert_axioms invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairing [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms plain [propext, Classical.choice, Quot.sound] native []
end ClosingAccess

end Midfall.CheckedGenerator.Coverage
