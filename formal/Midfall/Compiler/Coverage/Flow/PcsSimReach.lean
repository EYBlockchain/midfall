import Midfall.Compiler.Coverage.Flow.PcsSimFootprint

/-! Existential state summaries for unrolled schedules, with both forward and reverse traversals. -/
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

variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def Reaches (cs : Source.Table) (ctx : Context) (d k : Nat) (s : State)
    (b : Body) (post : State → Prop) : Prop :=
  ∃ t, Raw cs ctx d k s b t ∧ post t

variable {P Q : State → Prop} {inv : Nat → State → Prop} {α : Type}

theorem Raw.post (ha : Raw cs ctx d k s a t) (hh : P t) :
    Reaches cs ctx d k s a P := ⟨t,ha,hh⟩

theorem Reaches.nil (hk : 1 ≤ k) (hp : P s) :
    Reaches cs ctx d k s [] P := ⟨s,.nil hk,hp⟩

theorem Reaches.weaken (ha : Reaches cs ctx d k s a P) (hw : ∀ t, P t → Q t) :
    Reaches cs ctx d k s a Q := by
  obtain ⟨t,hr,hp⟩ := ha
  exact hr.post (hw t hp)

theorem Reaches.append (ha : Reaches cs ctx d k s a P)
    (hb : ∀ t, P t → Reaches cs ctx d k t b Q) :
    Reaches cs ctx d k s (a ++ b) Q := by
  obtain ⟨t,hr,hp⟩ := ha
  obtain ⟨u,hu,hq⟩ := hb t hp
  exact (hr.append hu).post hq

theorem Reaches.cons (ha : Reaches cs ctx d k s [st] P)
    (hb : ∀ t, P t → Reaches cs ctx d k t b Q) :
    Reaches cs ctx d k s (st::b) Q := ha.append hb

theorem Reaches.range (inv : Nat → State → Prop) {body : Nat → Body}
    (hk : 1 ≤ k) (n : Nat) (hs : inv 0 s)
    (h : ∀ i, i < n → ∀ t, inv i t → Reaches cs ctx d k t (body i) (inv (i+1))) :
    Reaches cs ctx d k s ((List.range n).flatMap body) (inv n) := by
  induction n with
  | zero => exact .nil hk hs
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))).append (h n (Nat.lt_succ_self n))

theorem Reaches.map (inv : Nat → State → Prop) {line : Nat → S}
    (hk : 1 ≤ k) (n : Nat) (hs : inv 0 s)
    (h : ∀ i, i < n → ∀ t, inv i t → Reaches cs ctx d k t [line i] (inv (i+1))) :
    Reaches cs ctx d k s ((List.range n).map line) (inv n) := by
  rw [← PcsTyping.single_map]
  exact Reaches.range inv hk n hs h

theorem Reaches.drop (inv : Nat → State → Prop) {body : Nat → Body}
    (hk : 1 ≤ k) (hi : i ≤ n) (hs : inv i s)
    (h : ∀ j, i ≤ j → j < n → ∀ t, inv j t → Reaches cs ctx d k t (body j) (inv (j+1))) :
    Reaches cs ctx d k s (((List.range n).drop i).flatMap body) (inv n) := by
  induction n with
  | zero => cases Nat.eq_zero_of_le_zero hi; exact .nil hk hs
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|hlt
    · rw [List.drop_eq_nil_of_le (by simp)]
      exact .nil hk hs
    have hh : i ≤ n := by omega
    rw [List.range_succ,List.drop_append_of_le_length (by simpa using hh),List.flatMap_append,
      List.flatMap_singleton]
    exact (ih hh (fun j hj hj' => h j hj (Nat.lt_succ_of_lt hj'))).append
      (h n hh (Nat.lt_succ_self n))

theorem Reaches.reverse (inv : Nat → State → Prop) {body : Nat → Body}
    (hk : 1 ≤ k) (hi : i ≤ n) (hs : inv n s)
    (h : ∀ j, i ≤ j → j < n → ∀ t, inv (j+1) t → Reaches cs ctx d k t (body j) (inv j)) :
    Reaches cs ctx d k s (((List.range n).drop i).reverse.flatMap body) (inv i) := by
  induction n generalizing s with
  | zero => cases Nat.eq_zero_of_le_zero hi; exact .nil hk hs
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hi with rfl|hlt
    · rw [List.drop_eq_nil_of_le (by simp)]
      exact .nil hk hs
    have hh : i ≤ n := by omega
    rw [List.range_succ,List.drop_append_of_le_length (by simpa using hh),List.reverse_append,
      List.flatMap_append,List.reverse_singleton,List.flatMap_singleton]
    exact (h n hh (Nat.lt_succ_self n) s hs).append
      (fun _ ht => ih hh ht (fun j hj hj' => h j hj (Nat.lt_succ_of_lt hj')))

#assert_axioms Reaches.drop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reaches.reverse [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
