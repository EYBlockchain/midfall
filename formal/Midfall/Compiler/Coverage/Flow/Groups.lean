import Midfall.Compiler.Coverage.Flow.G1

/-! Interleaved helper and lookup-product publication, with zero-count cases. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def helpers (ns : List Nat) := ns.sum + ns.length

def lookupBody : List Nat → Block
  | [] => []
  | k :: ks =>
      ([g1WalkLoop "lookup_helper_walk" (128*k)] ++ g1WalkBody "lookup_z_walk") ++ lookupBody ks

abbrev tracks (xs : Vars) (a b : Nat) : Vars :=
  ("lookup_z_walk",lit b)::("lookup_helper_walk",lit a)::xs

variable {tm a b p n k : Nat} {x : String} {acc : Bool} {ps ns : List Nat} {xs : Vars}

theorem tracks_clear (h : Clear xs) (a b : Nat) : Clear (tracks xs a b) :=
  Clear.push (by decide) (Clear.push (by decide) h)

theorem groups (h : Clear xs) (hp : p+128*helpers ns < cap) (ht : tm+n+128*helpers ns < cap)
    (ha : a+128*ns.sum < cap) (hb : b+128*ns.length < cap) :
    Segment tm (ns.sum + 25*ns.length + 1) p n (p+128*helpers ns) (n+128*helpers ns)
      (frame tm p n acc ps (tracks xs a b)) (lookupBody ns)
      (frame tm (p+128*helpers ns) (n+128*helpers ns) acc ps
        (tracks xs (a+128*ns.sum) (b+128*ns.length))) (groupSlots a b ns) := by
  induction ns generalizing p n a b with
  | nil => exact Segment.skip ..
  | cons k ns ih =>
    have hh : helpers (k::ns) = k+1+helpers ns := by simp [helpers]; omega
    rw [hh] at hp ht ⊢
    rw [List.sum_cons] at ha ⊢
    rw [List.length_cons] at hb ⊢
    have gc := Clear.push (x := "lookup_z_walk") (u := lit b) (by decide) clear_nil
    have spec := g1_band tm acc ps (x := "lookup_helper_walk") (by decide) (by decide)
      h gc ((free.nil _).push (by decide))
    have h1 := spec.walk (p := p) (n := n) (d := a) (k := k)
      (by omega) (by omega) (by omega)
    have hc := Clear.push (x := "lookup_helper_walk") (u := lit (a+128*k)) (by decide) h
    have h2 := g1_body (tm := tm) (x := "lookup_z_walk") (ps := ps) (acc := acc)
      (p := p+128*k) (n := n+128*k) (d := b)
      (by decide) hc clear_nil (free.nil _) (by omega) (by omega) (by omega)
    have h3 := ih (p := p+128*k+128) (n := n+128*k+128) (a := a+128*k) (b := b+128)
      (by omega) (by omega) (by omega) (by omega)
    rw [show p+128*(k+1+helpers ns) = p+128*k+128+128*helpers ns by omega,
      show n+128*(k+1+helpers ns) = n+128*k+128+128*helpers ns by omega,
      show a+128*(k+ns.sum) = a+128*k+128*ns.sum by omega,
      show b+128*(ns.length+1) = b+128+128*ns.length by omega,
      groupSlots,lookupBody,List.append_assoc]
    exact (h1.join (h2.join h3)).more (by omega)

def lookups (a b : Nat) (ns : List Nat) : Block :=
  if helpers ns != 0 then
    [ ylet "lookup_helper_walk" (ylit a),ylet "lookup_z_walk" (ylit b) ] ++ lookupBody ns
  else []

theorem Phase.lookups_run (hp : p+128*helpers ns < cap) (ht : tm+n+128*helpers ns < cap)
    (ha : a+128*ns.sum < cap) (hb : b+128*ns.length < cap) :
    Phase tm (ns.sum + 25*ns.length + 4) p n (p+128*helpers ns) (n+128*helpers ns)
      (lookups a b ns) (groupSlots a b ns) := by
  rw [lookups]
  split
  · intro acc ps xs h
    have h1 := groups (ps := ps) (acc := acc) h hp ht ha hb
    have h2 := let_var tm (frame tm p n acc ps xs) "lookup_helper_walk" a
    have h3 := let_var tm (("lookup_helper_walk",lit a)::frame tm p n acc ps xs) "lookup_z_walk" b
    exact ⟨_,tracks_clear h _ _,((h1.prepend h3).prepend h2).more (by omega)⟩
  · rename_i hn
    have hz : ns = [] := by
      cases ns with
      | nil => rfl
      | cons k ns =>
        simp [helpers] at hn
    subst ns
    exact (Phase.skip tm p n).more (by decide)

def optional (x : String) (d k : Nat) : Block := if k != 0 then visit x d k else []

theorem Phase.optional_g1 (hx : available x) (hne : "end" ≠ x)
    (hp : p+128*k < cap) (ht : tm+n+128*k < cap) (ha : a+128*k < cap) :
    Phase tm (k+19) p n (p+128*k) (n+128*k) (optional x a k) (pointSlots a k) := by
  cases k with
  | zero => exact (Phase.skip tm p n).more (by decide)
  | succ k =>
    rw [optional,ite_eq_left (by simp)]
    exact Phase.g1 hx hne hp ht ha

#assert_axioms Phase.lookups_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
