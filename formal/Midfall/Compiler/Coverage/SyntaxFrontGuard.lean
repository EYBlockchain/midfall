import Midfall.Compiler.Coverage.SyntaxStop
import Midfall.Compiler.Permissions.Spill

/-! The ABI and free-memory guards use only scratch and the initial free-memory word. -/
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


open Midfall.LoweringV2 (pfxAbiCondNum pfxMemCondNum pfxRevertBody)

theorem pfx_error (err : Nat) (hd : 16 ≤ d) :
    Exec key lim fs xs h (.block (pfxRevertBody err)) Stops d := by
  apply Exec.cost (d := 16) _ hd
  apply Exec.block (after := Stops) _ (fun _ _ hh => hh)
  apply Exec.thenKeep
  · exact Free.store (n := 9) (.num 0 (by decide)) (Free.two (n := 2) rfl
      (Atom.num 224 (by decide)).free (Atom.num err (by decide)).free
      (by decide) (by decide)) (by decide) (.inr (.inl (by decide))) (by decide)
  intro k
  exact Exec.one (Exec.halt (.inr rfl) (n := 9) (.num 0 (by decide)) (.num 4 (by decide))
    (.inr (.inl (by decide))) (by decide)) (by decide)

theorem abi_guard (q : Nat) : Free key lim fs xs h (pfxAbiCondNum q) 24 :=
  Free.one (n := 20) rfl (Free.two (n := 15) rfl
    (Free.two (n := 10) rfl
      (Free.one (n := 2) rfl (Atom.num 4 (by decide)).free (by decide) (by decide))
      (Atom.num 64 (by decide)).free (by decide) (by decide))
    (Free.two (n := 10) rfl
      (Free.one (n := 2) rfl (Atom.num 36 (by decide)).free (by decide) (by decide))
      (Free.two (n := 2) rfl (Atom.num q (by decide)).free
        (Atom.num 4 (by decide)).free (by decide) (by decide)) (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)

theorem abi_ok (q : Nat) (hd : 26 ≤ d) :
    analyze none (2^256) d [] [.cond (pfxAbiCondNum q) (pfxRevertBody 0x1b99e37c)] = true := by
  have hh : Runs none (2^256) [[]] [] []
      [.cond (pfxAbiCondNum q) (pfxRevertBody 0x1b99e37c)] (Keep []) 26 :=
    Exec.one (Exec.reject (abi_guard q).single (fun _ => pfx_error _ (by decide))) (by decide)
  exact (hh d hd).ok

theorem spill_ok : Exec key lim fs xs h spillGuard (Keep xs) 17 :=
  Exec.reject (Free.single (Free.two (n := 10) rfl
    ((Atom.num 64 (n := 2) (by decide)).load (by decide) (.inl rfl) (by decide)).free
    (Atom.num boundary (by decide)).free (by decide) (by decide)))
    (fun _ => pfx_error _ (by decide))

#assert_axioms pfx_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms abi_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms abi_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms spill_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access
