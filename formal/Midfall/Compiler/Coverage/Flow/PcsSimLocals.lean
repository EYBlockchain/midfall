import Midfall.Compiler.Coverage.Flow.PcsSimState

/-! Projection of paired locals through declaration, update and block exit. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def R : Reading := .free (.lit Vm.Execution.modulus)

def get (x : String) : Locals → Option Reading
  | [] => if x = "r" then some R else none
  | (y,v)::ls => if y = x then some v else get x ls

def set (x : String) (v : Reading) : Locals → Option Locals
  | [] => none
  | (y,w)::ls => if y = x then some ((x,v)::ls) else (set x v ls).map ((y,w)::·)

theorem get_erase (x : String) (ls : Locals) :
    Vm.Execution.get x (erase ls) = (get x ls).map Reading.value := by
  induction ls with
  | nil => simp only [erase,List.map_nil,Vm.Execution.get,get]; split <;> rfl
  | cons a ls ih =>
    obtain ⟨y,v⟩ := a
    rw [get]
    change Vm.Execution.get x ((y,v.value) :: erase ls) = _
    rw [Vm.Execution.get,ih]
    split <;> rfl

theorem set_erase (x : String) (v : Reading) (ls : Locals) :
    Vm.Execution.update x v.value (erase ls) = (set x v ls).map erase := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨y,w⟩ := a
    rw [set]
    change Vm.Execution.update x _ ((y,w.value) :: erase ls) = _
    rw [Vm.Execution.update,ih]
    split
    · rfl
    · rw [Option.map_map,Option.map_map]; rfl

theorem Aligned.get (ha : Aligned base ls xs) (hr : "r" ∈ base) (hx : get x ls = some v) :
    ∃ w, Permissions.get xs x = some w ∧ v.Agrees w := by
  induction ha with
  | @nil xs h =>
    rw [PcsSim.get] at hx
    split at hx
    next he =>
      subst x
      cases hx
      obtain ⟨w,hw⟩ := Access.get_of_key (xs := xs) (by rwa [h])
      exact ⟨w,hw,trivial⟩
    contradiction
  | cons h hs ih =>
    rw [PcsSim.get] at hx
    rw [Access.get_cons]
    split
    next he =>
      rw [ite_eq_left he] at hx
      cases hx
      exact ⟨_,rfl,h⟩
    next he => exact ih (by rwa [ite_eq_right he] at hx)

theorem Aligned.set (ha : Aligned base ls xs) (hv : v.Agrees v₀)
    (hx : set x v ls = some ks) : Aligned base ks (Permissions.set xs x v₀) := by
  induction ha generalizing ks with
  | nil => cases hx
  | cons h hs ih =>
    rw [PcsSim.set] at hx
    rw [Permissions.set]
    split
    next he =>
      rw [ite_eq_left he] at hx
      cases hx
      exact .cons hv hs
    next he =>
      rw [ite_eq_right he] at hx
      obtain ⟨_,hx',rfl⟩ := Option.map_eq_some_iff.mp hx
      exact .cons h (ih hx')

def Loose (ls : Locals) : Prop :=
  ∀ x v, (x,v) ∈ ls → ∀ w, v.Agrees w

theorem loose {x : String} {u : Vm.Execution.Value} (h : Loose ls) :
    Loose ((x,.free u)::ls) := by
  intro y v hv
  rcases List.mem_cons.mp hv with hv|hv
  · cases hv; intro; trivial
  · exact h _ _ hv

theorem loose_aligned (hh : Loose ls) (hk : Access.keys xs = ls.map Prod.fst ++ base) :
    Aligned base ls xs := by
  induction ls generalizing xs with
  | nil => exact .nil hk
  | cons a ls ih =>
    obtain ⟨x,v⟩ := a
    cases xs with
    | nil => cases hk
    | cons b xs =>
      obtain ⟨y,w⟩ := b
      obtain ⟨rfl,h⟩ := List.cons.inj hk
      exact .cons (hh _ _ List.mem_cons_self _)
        (ih (fun x v hv => hh _ _ (List.mem_cons_of_mem _ hv)) h)

#assert_axioms Aligned.set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Aligned.get [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
