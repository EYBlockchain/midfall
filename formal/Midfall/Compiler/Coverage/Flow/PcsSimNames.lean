import Midfall.Compiler.Coverage.Flow.PcsSimPowerDone

/-! Dynamic Yul variable families are injective and commute past unrelated scopes. -/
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

open PcsText (stem stems)
variable {fn gn : Nat → Reading}

def Apart (x : String) (ls : Locals) := x ∉ ls.map Prod.fst

theorem Apart.nil : Apart x [] := by simp [Apart]

theorem Apart.cons (hx : x ≠ y) (hh : Apart x ls) : Apart x ((y,v)::ls) := by
  simpa only [Apart,List.map_cons,List.mem_cons,not_or] using And.intro hx hh

theorem Apart.append (ha : Apart x ls) (hb : Apart x ks) : Apart x (ls ++ ks) := by
  simpa only [Apart,List.map_append,List.mem_append,not_or] using And.intro ha hb

theorem Apart.get (ha : Apart x ls) : get x (ls ++ ks) = get x ks := by
  induction ls with
  | nil => rfl
  | cons a ls ih =>
    obtain ⟨y,w⟩ := a
    rw [List.cons_append,PcsSim.get,ite_eq_right]
    · exact ih (fun hx => ha (List.mem_cons_of_mem _ hx))
    · intro e; subst y; exact ha List.mem_cons_self

theorem Apart.set {ts : Locals} (ha : Apart x ls) (hv : set x v ks = some ts) :
    set x v (ls ++ ks) = some (ls ++ ts) := by
  induction ls with
  | nil => exact hv
  | cons a ls ih =>
    obtain ⟨y,w⟩ := a
    rw [List.cons_append,PcsSim.set,ite_eq_right]
    · rw [ih (fun hx => ha (List.mem_cons_of_mem _ hx))]; rfl
    · intro e; subst y; exact ha List.mem_cons_self

theorem numbered_ne (hx : x ∈ stems) (hy : y ∈ stems) (hne : x ≠ y) (i j : Nat) :
    numbered x i ≠ numbered y j := fun h => hne ((PcsText.inj hx hy).mp h).1

theorem numbered_inj (hx : x ∈ stems) (hne : i ≠ j) :
    numbered x i ≠ numbered x j := fun h => hne ((PcsText.inj hx hx).mp h).2

theorem numbered_static (hx : x ∈ stems) (hy : stem y ∉ stems) (i : Nat) :
    numbered x i ≠ y := by
  intro h
  rw [← h,numbered,PcsText.stem_eq hx] at hy
  exact hy hx

def names (x : String) (fn : Nat → Reading) : Nat → Locals
  | 0 => []
  | n+1 => (numbered x n,fn n) :: names x fn n

theorem names_length (x : String) (fn : Nat → Reading) (n : Nat) :
    (names x fn n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [names,List.length_cons,ih]

theorem names_apart (h : ∀ i < n, numbered x i ≠ y) : Apart y (names x fn n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    exact .cons (Ne.symm (h _ (Nat.lt_succ_self n)))
      (ih (fun i hi => h _ (Nat.lt_succ_of_lt hi)))

theorem names_fixed (hx : x ∈ stems) (hy : stem y ∉ stems) :
    Apart y (names x fn n) := names_apart (fun _ _ => numbered_static hx hy _)

theorem names_other (hx : x ∈ stems) (hy : y ∈ stems) (hne : x ≠ y) :
    Apart (numbered y i) (names x fn n) :=
  names_apart (fun _ _ => numbered_ne hx hy hne _ _)

theorem names_get (hx : x ∈ stems) (hi : i < n) :
    get (numbered x i) (names x fn n ++ ls) = some (fn i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [names,List.cons_append,get]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · rw [ite_eq_left rfl]
    · rw [ite_eq_right (numbered_inj hx (Ne.symm h.ne))]
      exact ih h

theorem names_set (hx : x ∈ stems) (hi : i < n) (hv : gn i = v)
    (he : ∀ j, j < n → j ≠ i → gn j = fn j) :
    set (numbered x i) v (names x fn n ++ ls) = some (names x gn n ++ ls) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [names,names,List.cons_append,List.cons_append,set]
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with h|h
    · subst i
      have h' : names x gn n = names x fn n := by
        clear ih hv hi
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [names,names,he n (by omega) (by omega)]
          congr 1
          exact ih (fun j hj _ => he j (by omega) (by omega))
      rw [ite_eq_left rfl,h',hv]
    · rw [ite_eq_right (numbered_inj hx (Ne.symm h.ne)),
        ih h (fun j hj => he _ (Nat.lt_succ_of_lt hj)),he n (Nat.lt_succ_self _) (Ne.symm h.ne)]
      rfl

#assert_axioms names_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms names_set [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
