import Midfall.Compiler.Coverage.Flow.PcsSimWalkDone

/-! The two truncated power tables have disjoint symbolic keys except for the common constant 1. -/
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


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

open Opening (fullPower powTerm masks)
open Vm.Execution (times)
variable {a₀ b₀ : Vm.Term}

theorem lookup_eq {α β : Type} [BEq α] [LawfulBEq α]
    {xs : List (α × β)} {x : α} {v : β} (hx : (x,v) ∈ xs)
    (hf : ∀ a b, (a,b) ∈ xs → a = x → b = v) : xs.lookup x = some v := by
  cases h : xs.lookup x with
  | none =>
    have he := List.lookup_eq_none_iff.mp h _ hx
    simp at he
  | some w => exact congrArg some (hf _ _ (Opening.lookup_pair h) rfl)

theorem first_pow (p : Nat) : fullPower (wordAt p) 1 = wordAt p := rfl

theorem next_pow (p i : Nat) :
    fullPower (wordAt p) (i+2) = .mul (fullPower (wordAt p) (i+1)) (wordAt p) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [fullPower,ih]
    rfl

theorem pow_key (he : fullPower (wordAt p) i = fullPower (wordAt q) (j+1)) :
    p = q ∧ i = j+1 := by
  induction j generalizing i with
  | zero =>
    match i with
    | 0 => cases he
    | 1 => cases he; exact ⟨rfl,rfl⟩
    | i+2 => rw [next_pow] at he; cases he
  | succ j ih =>
    rw [next_pow] at he
    match i with
    | 0 => cases he
    | 1 => cases he
    | i+2 =>
      rw [next_pow] at he
      obtain ⟨he,_⟩ := Vm.Term.mul.inj he
      obtain ⟨rfl,hh⟩ := ih he
      exact ⟨rfl,by omega⟩

def Masked (ctx : Context) (x : Vm.Term) (tag n : Nat) :=
  ∀ i, i < n → ctx.masks.lookup (fullPower x (i+1)) = some (powTerm tag (i+1))

theorem mask_key (he : ctx.masks = masks (wordAt p) 2 (n+1) ++ masks (wordAt q) 3 (m+1))
    (hp : p ≠ q) :
    Masked ctx (wordAt p) 2 n ∧ Masked ctx (wordAt q) 3 m := by
  constructor
  · intro i hi
    rw [he]
    apply lookup_eq
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨i+1,List.mem_range.mpr (by omega),rfl⟩)
    · intro a b hab ha
      rcases List.mem_append.mp hab with hab|hab
      · obtain ⟨j,_,h⟩ := List.mem_map.mp hab
        cases h
        rw [(pow_key ha).2]
      · obtain ⟨j,_,h⟩ := List.mem_map.mp hab
        cases h
        exact False.elim (hp (pow_key ha).1.symm)
  · intro i hi
    rw [he]
    apply lookup_eq
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨i+1,List.mem_range.mpr (by omega),rfl⟩)
    · intro a b hab ha
      rcases List.mem_append.mp hab with hab|hab
      · obtain ⟨j,_,h⟩ := List.mem_map.mp hab
        cases h
        exact False.elim (hp (pow_key ha).1)
      · obtain ⟨j,_,h⟩ := List.mem_map.mp hab
        cases h
        rw [(pow_key ha).2]

#assert_axioms mask_key [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
