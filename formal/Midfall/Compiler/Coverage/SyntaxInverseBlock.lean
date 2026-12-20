import Midfall.Compiler.Coverage.SyntaxInverseCall

/-! End-to-end permission analysis of scalar inversion, including both failure branches. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Inverse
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

open Midfall.Lowering.GenAst (modexpFrameStores)
open Midfall.Generator (templateConstantsDefault)
open Midfall.LoweringV3.ScalarInvSummary (scalarBodyLit)
variable {P : Heap → Prop} {gasN selN selP : Nat} {parent : Funs}


theorem body_run (hf : Frame P p 192) (hh : P h) (ff : Fails key fs) (q : Nat) :
    Runs key boundary fs (initial v) h (scalarBodyLit p q gasN selN selP)
      (fun ys k => ys = reply p v ∧ P k) 64 := by
  rw [scalarBodyLit,List.append_assoc,List.cons_append,List.cons_append,List.cons_append,
    List.nil_append]
  apply Exec.thenExact (ff.cond _ (Free.one (n := 12) rfl (Free.two (n := 2) rfl
    (Atom.var (x := "x") (v := v) rfl (by decide)).free (Atom.num q (by decide)).free
    (by decide) (by decide)) (by decide) (by decide)) (by decide))
  apply Exec.thenExact (ff.cond _ (Free.one (n := 2) rfl
    (Atom.var (x := "x") (v := v) rfl (by decide)).free (by decide) (by decide)) (by decide))
  apply Exec.thenExact (Exec.introOne (Atom.num p (by decide)))
  apply Runs.append (frame hf hh q (v := v)) (m := 48) _ (by decide)
    (by change 6+48 ≤ _; decide)
  rintro _ _ ⟨rfl,hk⟩
  exact finish_run hf hk ff

theorem block (hf : Frame P p 192) (hh : P h) (ff : Fails key fs) (q : Nat) :
    Exec key boundary fs (initial v) h (.block (scalarBodyLit p q gasN selN selP))
      (fun ys k => ys = [("x",v),("inv",.unknown)] ∧ P k) 65 := by
  apply Exec.block (body_run (v := v) hf hh ff.push q)
  rintro _ _ ⟨rfl,hk⟩
  exact ⟨rfl,hk⟩

theorem run (hf : Frame P p 192) (hh : P h) (ff : Fails key parent) (hd : 65 ≤ d)
    (hr : Resolves fs "scalar_inv" (Opening.inverseDecl p gasN selN selP) parent) :
    Finishes (applyFun (engine key boundary d) fs "scalar_inv" [v] h)
      (fun vs k => vs = [.unknown] ∧ P k) := by
  apply hr.run (block (v := v) hf hh ff Midfall.Assumptions.r) _ hd
  rintro _ _ ⟨rfl,hk⟩
  exact ⟨rfl,hk⟩

#assert_axioms body_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms block [propext, Classical.choice, Quot.sound] native []
#assert_axioms run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Inverse
