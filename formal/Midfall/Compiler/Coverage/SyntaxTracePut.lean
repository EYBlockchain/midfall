import Midfall.Compiler.Coverage.SyntaxTraceSlots

/-! Successful assignments preserve agreement with the abstract locals. -/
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


theorem put_info (h : Parser.put x atom σ = some τ) :
    τ.length = σ.length ∧ (∃ a, Parser.get x σ = some a) ∧
      ∀ y, Parser.get y τ = if x = y then some atom else Parser.get y σ := by
  induction σ generalizing τ with
  | nil => contradiction
  | cons hd σ ih =>
    obtain ⟨y,u⟩ := hd
    rw [Parser.put] at h
    split at h
    · rename_i he
      subst y
      cases h
      refine ⟨rfl,⟨u,by rw [Parser.get,ite_eq_left rfl]⟩,?_⟩
      intro z
      by_cases hx : x = z <;> simp [Parser.get,hx]
    · rename_i ne
      obtain ⟨ρ,hr,rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨hl,⟨a,ha⟩,hg⟩ := ih hr
      refine ⟨by simp [hl],⟨a,by rw [Parser.get,ite_eq_right ne]; exact ha⟩,?_⟩
      intro z
      by_cases hx : x = z
      · subst z
        simp [Parser.get,ne,hg]
      · simp [Parser.get,hx,hg]

theorem set_info (h : get xs x = some v) (w : Value) (z : String) :
    get (Permissions.set xs x w) z = if x = z then some w else get xs z := by
  induction xs with
  | nil => contradiction
  | cons hd xs ih =>
    obtain ⟨y,u⟩ := hd
    rw [get_cons] at h
    rw [Permissions.set]
    split <;> rename_i hh
    · subst y
      by_cases hx : x = z <;> simp only [get_cons,hx,if_true,if_false]
    · rw [ite_eq_right hh] at h
      by_cases hx : x = z
      · subst z
        simp [get_cons,hh,ih h]
      · simp [get_cons,hx,ih h]

theorem Agrees.set (hs : Agrees σ xs) (ha : Fits atom v) (ht : Parser.put x atom σ = some τ) :
    Agrees τ (Permissions.set xs x v) := by
  obtain ⟨_,⟨a,hx⟩,hg⟩ := put_info ht
  obtain ⟨u,hu,_⟩ := hs x a hx
  intro y b hb
  rw [hg] at hb
  by_cases he : x = y
  · rw [ite_eq_left he] at hb
    cases hb
    exact ⟨_,by rw [set_info hu,ite_eq_left he],ha⟩
  · rw [ite_eq_right he] at hb
    obtain ⟨w,hw,hv⟩ := hs y b hb
    exact ⟨w,by rw [set_info hu,ite_eq_right he]; exact hw,hv⟩

#assert_axioms put_info [propext, Classical.choice, Quot.sound] native []
#assert_axioms set_info [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agrees.set [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
