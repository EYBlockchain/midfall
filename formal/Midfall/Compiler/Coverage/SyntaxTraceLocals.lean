import Midfall.Compiler.Coverage.SyntaxTracePut

/-! Restore the transcript translator's locals across nested scopes. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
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

open Midfall.Assumptions (r)
open Midfall.LoweringV3.TranscriptRows
open Vm.Execution (Code)
variable {σ τ ρ : Parser.Vars} {atom atom' : Parser.Atom} {value : Parser.Val}
  {tm fuel : Nat} {cell : Cell} {env : Funs} {code : Code}
  {res : Parser.Result} {events : List Parser.Effect} {es : List E}


theorem Locals.set (hs : Locals m σ xs) (ha : Fits atom v) (ht : Parser.put x atom σ = some τ) :
    Locals m τ (Permissions.set xs x v) := by
  induction hs generalizing τ with
  | @base σ xs hσ hx hag =>
    have hl := congrArg List.length (keys_set xs x v)
    simp only [keys,List.length_map] at hl
    exact .base ((put_info ht).1.trans hσ) (hl.trans hx) (hag.set ha ht)
  | @push σ xs z a u hu hs ih =>
    rw [Parser.put] at ht
    rw [Permissions.set]
    split <;> rename_i hh
    · rw [ite_eq_left hh] at ht
      cases ht
      exact .push ha hs
    · rw [ite_eq_right hh] at ht
      obtain ⟨ρ,hr,rfl⟩ := Option.map_eq_some_iff.mp ht
      exact .push hu (ih hr)

theorem Locals.drop (hs : Locals m σ xs) (hd : d+2 ≤ σ.length) :
    Locals m (σ.drop d) (xs.drop d) := by
  induction d generalizing σ xs with
  | zero => simpa only [List.drop_zero] using hs
  | succ d ih =>
    cases hs with
    | base hσ => omega
    | push _ hs =>
      simp only [List.length_cons] at hd
      rw [List.drop_succ_cons,List.drop_succ_cons]
      exact ih hs (by omega)

theorem Locals.pop (hs : Locals m σ xs) (ht : Locals m τ ys) :
    Locals m (Parser.pop σ τ) (restore xs ys) := by
  have := hs.bound
  have := ht.bound
  unfold Parser.pop restore
  rw [show ys.length-xs.length = τ.length-σ.length by omega]
  exact ht.drop (by omega)

#assert_axioms Locals.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Locals.drop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Locals.pop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
