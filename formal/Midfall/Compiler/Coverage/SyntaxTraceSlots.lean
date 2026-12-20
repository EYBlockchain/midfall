import Midfall.Compiler.Coverage.SyntaxExternal
import Midfall.Compiler.Coverage.SyntaxKeyPreload
import Midfall.Compiler.Coverage.Flow.Transcript

/-! The transcript translator and memory interpreter agree on all literal locals. -/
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


def Fits : Parser.Atom → Value → Prop
  | .lit w,v => v = .number w
  | _,_ => True

def Agrees (σ : Parser.Vars) (xs : Vars) :=
  ∀ x a, Parser.get x σ = some a → ∃ v, get xs x = some v ∧ Fits a v

/-- Only the two bottom names are observed. Extra surrounding locals include
the key address and, when selected, the evaluator and accumulator status. -/
inductive Locals (m : Nat) : Parser.Vars → Vars → Prop
  | base {σ : Parser.Vars} {xs : Vars} (hσ : σ.length = 2) (hx : xs.length = m) (ha : Agrees σ xs) :
      Locals m σ xs
  | push {σ : Parser.Vars} {xs : Vars} {x : String} {a : Parser.Atom} {v : Value} (hv : Fits a v) (hs : Locals m σ xs) :
      Locals m ((x,a)::σ) ((x,v)::xs)

theorem Locals.bound (hs : Locals m σ xs) :
    2 ≤ σ.length ∧ xs.length+2 = σ.length+m := by
  induction hs <;> (try simp only [List.length_cons]) <;> omega

theorem Locals.agree (hs : Locals m σ xs) : Agrees σ xs := by
  induction hs with
  | base _ _ ha => exact ha
  | @push σ xs z a v hv hs ih =>
    intro x u hu
    rw [Parser.get] at hu
    rw [get_cons]
    split <;> rename_i hh
    · rw [ite_eq_left hh] at hu
      cases hu
      exact ⟨_,rfl,hv⟩
    · rw [ite_eq_right hh] at hu
      exact ih _ _ hu

theorem Locals.initial (ha : Keys.Active xs) : Locals xs.length Parser.initial xs := by
  refine .base rfl rfl ?_
  intro x a h
  simp only [Parser.initial,Parser.get] at h
  split at h
  · rename_i hx
    cases h
    obtain ⟨v,hv⟩ := get_of_key ha.2
    exact ⟨v,by rw [← hx]; exact hv,trivial⟩
  · split at h
    · rename_i hx
      cases h
      exact ⟨_,by rw [← hx]; exact ha.1,rfl⟩
    · contradiction

theorem Locals.active {xs : Vars} {σ : Parser.Vars} (hs : Locals m σ xs)
    (hr : Parser.get "r" σ = some (.lit Vm.Execution.modulus))
    {ps : List Nat} (hf : Parser.get "success" σ = some (.flag ps)) :
    Keys.Active xs := by
  obtain ⟨v,hv,he⟩ := hs.agree _ _ hr
  obtain ⟨w,hw,_⟩ := hs.agree _ _ hf
  refine ⟨hv.trans (congrArg some he),?_⟩
  obtain ⟨⟨k,_⟩,hh,_⟩ := Option.map_eq_some_iff.mp hw
  have hx := List.find?_some hh
  exact List.mem_map.mpr ⟨_,List.mem_of_find?_eq_some hh,of_decide_eq_true hx⟩

#assert_axioms Locals.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Locals.agree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Locals.initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Locals.active [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
