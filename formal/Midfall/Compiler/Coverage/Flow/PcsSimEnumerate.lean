import Midfall.Compiler.Coverage.Flow.PcsSimFields

/-! Indexed emission proofs with the actual element at each generator position. -/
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

open PcsTyping (enum_append enum_length single_map)
variable {α : Type} {body : Nat × α → Body} {line : Nat × α → S}

theorem Reaches.enumDrop (inv : Nat → State → Prop) (hk : 1 ≤ k)
    (zs : List α) (hi : i ≤ zs.length) (hs : inv i s)
    (h : ∀ j, i ≤ j → ∀ a, zs[j]? = some a →
      ∀ t, inv j t → Reaches cs ctx d k t (body (j,a)) (inv (j+1))) :
    Reaches cs ctx d k s (((enumIdx zs).drop i).flatMap body) (inv zs.length) := by
  induction zs using List.reverseRecOn with
  | nil => cases Nat.eq_zero_of_le_zero hi; exact .nil hk hs
  | append_singleton zs a ih =>
    rw [List.length_append,List.length_singleton] at hi ⊢
    rcases Nat.eq_or_lt_of_le hi with rfl|hlt
    · rw [List.drop_eq_nil_of_le (by simp [enum_length])]
      exact .nil hk hs
    have hi' : i ≤ zs.length := by omega
    rw [enum_append,List.drop_append_of_le_length (by simpa only [enum_length] using hi'),
      List.flatMap_append,List.flatMap_singleton]
    exact (ih hi' (fun j hj y hy => h j hj y (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).choose]; exact hy))).append
        (h zs.length hi' _ (by simp))

theorem Reaches.enum (inv : Nat → State → Prop) (hk : 1 ≤ k)
    (zs : List α) (hs : inv 0 s)
    (h : ∀ j a, zs[j]? = some a →
      ∀ t, inv j t → Reaches cs ctx d k t (body (j,a)) (inv (j+1))) :
    Reaches cs ctx d k s ((enumIdx zs).flatMap body) (inv zs.length) :=
  enumDrop inv hk zs (Nat.zero_le _) hs (fun j _ => h j)

theorem Reaches.enumerate (inv : Nat → State → Prop) (hk : 1 ≤ k)
    (zs : List α) (hs : inv 0 s)
    (h : ∀ j a, zs[j]? = some a →
      ∀ t, inv j t → Reaches cs ctx d k t [line (j,a)] (inv (j+1))) :
    Reaches cs ctx d k s ((enumIdx zs).map line) (inv zs.length) := by
  rw [← single_map]
  exact enum inv hk zs hs h

theorem Raw.enumDrop (inv : Nat → State) (hk : 1 ≤ k)
    (zs : List α) (hi : i ≤ zs.length)
    (h : ∀ j, i ≤ j → ∀ a, zs[j]? = some a →
      Raw cs ctx d k (inv j) (body (j,a)) (inv (j+1))) :
    Raw cs ctx d k (inv i) (((enumIdx zs).drop i).flatMap body) (inv zs.length) := by
  obtain ⟨u,hr,rfl⟩ := Reaches.enumDrop (fun j t => inv j = t) (body := body) hk zs hi rfl
    (fun j hj a ha _ ht => ht ▸ (h j hj a ha).post rfl)
  exact hr

theorem Raw.enumerate (inv : Nat → State) (hk : 1 ≤ k) (zs : List α)
    (h : ∀ j a, zs[j]? = some a → Raw cs ctx d k (inv j) [line (j,a)] (inv (j+1))) :
    Raw cs ctx d k (inv 0) ((enumIdx zs).map line) (inv zs.length) := by
  rw [← single_map]
  exact enumDrop inv hk zs (Nat.zero_le _) (fun j _ => h j)

theorem Raw.map (inv : Nat → State) {stmt : Nat → S} (hk : 1 ≤ k) (n : Nat)
    (h : ∀ j, j < n → Raw cs ctx d k (inv j) [stmt j] (inv (j+1))) :
    Raw cs ctx d k (inv 0) ((List.range n).map stmt) (inv n) := by
  obtain ⟨u,hr,rfl⟩ := Reaches.map (fun j t => inv j = t) (line := stmt) hk n rfl
    (fun j hj _ ht => ht ▸ (h j hj).post rfl)
  exact hr

#assert_axioms Raw.enumerate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Raw.map [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
