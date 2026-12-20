import Midfall.Compiler.Coverage.Flow.Reserved

/-! Maximum live transcript size and exact Q spill cursors. -/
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

def agrees (p : Nat) : Slot → Prop
  | .qeval q | .cut _ _ q => p = q
  | _ => True

inductive Path (v : Nat) : Nat → Nat → Nat → Nat → List Slot → Prop
  | nil (p n : Nat) : Path v p n p n []
  | cons {p n q m : Nat} {s : Slot} {ss : List Slot}
      (room : buf + s.nextSize n ≤ v)
      (pos : agrees p s)
      (tail : Path v (s.advance p) (s.nextSize n) q m ss) :
      Path v p n q m (s::ss)

variable {a b d k v p n q m u w : Nat} {s : Slot} {ss ts : List Slot} {ns : List Nat}

theorem Path.join (h : Path v p n q m ss) (g : Path v q m u w ts) :
    Path v p n u w (ss ++ ts) := by
  induction h with
  | nil => exact g
  | cons hr hp _ ih => exact .cons hr hp (ih g)

theorem Path.points (p d : Nat) (h : buf+n+128*k ≤ v) :
    Path v p n (p+128*k) (n+128*k) (pointSlots d k) := by
  induction k generalizing d p n with
  | zero => exact .nil _ _
  | succ k ih =>
    rw [pointSlots,stride_succ,← Nat.add_assoc,← Nat.add_assoc]
    rw [stride_succ] at h
    exact .cons (by simp only [Slot.nextSize]; omega) trivial (ih _ _ (by simp only [Slot.nextSize]; omega))

theorem Path.groups (p a b : Nat) (h : buf+n+128*helpers ns ≤ v) :
    Path v p n (p+128*helpers ns) (n+128*helpers ns) (groupSlots a b ns) := by
  induction ns generalizing p a b n with
  | nil => exact .nil _ _
  | cons k ns ih =>
    have hh : helpers (k::ns) = k+1+helpers ns := by simp [helpers]; omega
    rw [hh] at h ⊢
    rw [groupSlots,show p+128*(k+1+helpers ns) = p+128*k+128+128*helpers ns by omega,
      show n+128*(k+1+helpers ns) = n+128*k+128+128*helpers ns by omega]
    refine (Path.points p a (k := k) (n := n) (v := v) (by omega)).join ?_
    exact .cons (by simp only [Slot.nextSize]; omega) trivial
      (ih (p+128*k+128) _ _ (n := n+128*k+128) (by omega))

theorem Path.fields (p d : Nat) (h : buf+n+32*k ≤ v) :
    Path v p n (p+32*k) (n+32*k) (fieldSlots .eval d k) := by
  induction k generalizing d p n with
  | zero => exact .nil _ _
  | succ k ih =>
    rw [fieldSlots,stride_succ,← Nat.add_assoc,← Nat.add_assoc]
    rw [stride_succ] at h
    exact .cons (by simp only [Slot.nextSize]; omega) trivial (ih _ _ (by simp only [Slot.nextSize]; omega))

theorem Path.spill (p : Nat) (h : buf+n+32*k ≤ v) :
    Path v p n (p+32*k) (n+32*k) (fieldSlots .qeval p k) := by
  induction k generalizing p n with
  | zero => exact .nil _ _
  | succ k ih =>
    rw [fieldSlots,stride_succ,← Nat.add_assoc,← Nat.add_assoc]
    rw [stride_succ] at h
    exact .cons (by simp only [Slot.nextSize]; omega) rfl (ih _ (by simp only [Slot.nextSize]; omega))

theorem Path.challenge (h : Path v p 32 q m ss) (d n : Nat) (hv : buf+32 ≤ v) :
    Path v p n q m (.challenge d :: ss) := .cons hv trivial h

namespace Site
variable (z : Site)

theorem trace_path : Path z.v z.pc z.beginN z.afterTrash 32 z.trace := by
  have hs := z.start_bound
  have hw := z.whole_bound
  rw [z.count] at hw
  rw [trace]
  refine (Path.points _ _ hs).join (.challenge ?_ _ _ (by omega))
  refine (Path.points _ _ (k := z.s.chunks.length) (v := z.v) (n := 32) (by omega)).join ?_
  refine .challenge (.challenge ?_ _ _ (by omega)) _ _ (by omega)
  refine (Path.points _ _ (k := z.s.sets) (v := z.v) (n := 32) (by omega)).join ?_
  refine (Path.groups _ _ _ (ns := z.s.chunks) (v := z.v) (n := 32+128*z.s.sets)
    (by omega)).join ?_
  refine .challenge ?_ _ _ (by omega)
  refine (Path.points _ _ (k := z.s.trash) (v := z.v) (n := 32) (by omega)).join ?_
  exact .challenge (.nil _ _) _ _ (by omega)

theorem algebra_path : Path z.v z.afterTrash 32 z.afterEval (32+32*z.s.evals.length) z.algebra := by
  have hw := z.whole_bound
  rw [z.count] at hw
  rw [algebra]
  refine (Path.points _ _ (k := z.s.quotient) (v := z.v) (n := 32) (by omega)).join ?_
  rw [z.afterCom_eq]
  exact .challenge (Path.fields _ _ (by omega)) _ _ (by omega)

theorem pcs_path : Path z.v z.afterEval (32+32*z.s.evals.length) z.stop 160 z.pcs := by
  have hw := z.whole_bound
  simp only [pcs,List.cons_append,List.nil_append]
  refine .challenge (.challenge ?_ _ _ (by omega)) _ _ (by omega)
  refine .cons (by simp only [Slot.nextSize]; omega) trivial ?_
  refine .cons (by simp only [Slot.nextSize]; omega) rfl ?_
  refine (Path.spill _ (n := 32) (v := z.v) (k := z.k) (by omega)).join ?_
  refine .challenge ?_ _ _ (by omega)
  exact .cons (by simp only [Slot.nextSize]; omega) trivial (.nil _ _)

theorem path : Path z.v z.pc z.beginN z.stop 160 z.all :=
  z.trace_path.join (z.algebra_path.join z.pcs_path)

end Site

#assert_axioms Site.path [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
