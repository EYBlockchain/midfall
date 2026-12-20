import Midfall.Compiler.Coverage.Flow.Middle
import Midfall.Compiler.Coverage.Vm.Reads
import Midfall.Compiler.Coverage.Direct

/-! Consecutive words in the protocol evaluation stream and their generator addresses. -/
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

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Bind

variable {α β : Type} {s : Streams} {i j n : Nat} {f : Nat → α} {g : Nat → β}

def run (f : Nat → α) (i n : Nat) := (List.range n).map (fun j => f (i+j))

theorem run_zero (f : Nat → α) (i : Nat) : run f i 0 = [] := rfl

theorem run_succ (f : Nat → α) (i n : Nat) :
    run f i (n+1) = f i :: run f (i+1) n := by
  rw [run,List.range_succ_eq_map,List.map_cons,List.map_map,run,Nat.add_zero]
  congr 1
  exact List.map_congr_left (fun j _ => congrArg f (show i+(j+1) = i+1+j by omega))

theorem run_length (f : Nat → α) (i n : Nat) : (run f i n).length = n := by simp [run]

theorem run_add (f : Nat → α) (i n k : Nat) :
    run f i (n+k) = run f i n ++ run f (i+n) k := by
  induction n generalizing i with
  | zero => simp only [Nat.zero_add,Nat.add_zero,run_zero,List.nil_append]
  | succ n ih =>
    rw [show n+1+k = n+k+1 by omega,run_succ,run_succ,ih,List.cons_append,
      show i+1+n = i+(n+1) by omega]

theorem run_map (v : α → β) (f : Nat → α) (i n : Nat) :
    (run f i n).map v = run (fun a => v (f a)) i n := by simp only [run,List.map_map,Function.comp_def]

theorem mapM_run {v : α → Option β} (hv : ∀ a, v (f a) = some (g a)) (i n : Nat) :
    (run f i n).mapM v = some (run g i n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [run_succ,run_succ,List.mapM_cons,hv,ih]
    rfl

theorem assigned [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) (f : Nat → Allocation.Cell) (i : Nat) :
    xs.map (hashMapGet (Allocation.assign f i xs)) = (run f i xs.length).map some := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih =>
    have hn := List.nodup_cons.mp h
    rw [List.length_cons,run_succ,List.map_cons,List.map_cons,Allocation.assign]
    congr 1
    · simp [hashMapGet]
    · rw [← ih hn.2]
      apply List.map_congr_left
      intro x hx
      have hax : a ≠ x := fun he => hn.1 (he.symm ▸ hx)
      simp [hashMapGet,hax]

theorem segment [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) {f : Nat → Allocation.Cell} {project : Allocation.Cell → Option β}
    (hp : ∀ a, project (f a) = some (g a)) (i : Nat) :
    xs.map (fun x => (hashMapGet (Allocation.assign f i xs) x).bind project) =
      (run g i xs.length).map some := by
  rw [show (fun x => (hashMapGet (Allocation.assign f i xs) x).bind project) =
    (fun v => Option.bind v project) ∘ hashMapGet (Allocation.assign f i xs) from rfl,
    ← List.map_map,assigned h,List.map_map]
  simp only [run,List.map_map,Function.comp_def,Option.bind_some,hp]

theorem segment_ok [BEq α] [LawfulBEq α] {xs : List α}
    (h : xs.Nodup) {f : Nat → Allocation.Cell} {project : Allocation.Cell → Option β}
    (hp : ∀ a, project (f a) = some (g a)) (i : Nat) :
    xs.mapM (fun x => (hashMapGet (Allocation.assign f i xs) x).bind project) =
      some (run g i xs.length) := by
  suffices ∀ {xs : List α} {ys : List β} {u : α → Option β},
      xs.map u = ys.map some → xs.mapM u = some ys from this (segment h hp i)
  intro xs ys u hxy
  induction xs generalizing ys with
  | nil => cases ys <;> first | rfl | contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      obtain ⟨he,ht⟩ := List.cons.inj hxy
      rw [List.mapM_cons,he,ih ht]
      rfl

def ptr (m : VerifierMemoryLayout) (i : Nat) := pn m.reversedEvalsMptr + 32*i

def term (m : VerifierMemoryLayout) (i : Nat) := load (ptr m i)

theorem cell_addr {m : VerifierMemoryLayout} (hm : Vk.Relative.Located m) (i : Nat) :
    Direct.wordAddress (Allocation.cells m i) = some (ptr m i) := by
  rw [show Allocation.cells m i = Vk.Relative.cell m i from rfl,Vk.Relative.concrete_cell hm,ptr]
  unfold Vk.Relative.Located at hm
  rw [hm,show pn (ptrMemory (valueFromNat (pn m.thetaMptr + Vk.Relative.start))) = _ from
    pn_offset (pn m.thetaMptr + Vk.Relative.start)]
  unfold Vk.Relative.offset
  congr 1
  omega

theorem located {z : Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
    (ho : Origin z l cfg) : Vk.Relative.Located l.memory := by
  unfold Vk.Relative.Located
  rw [ho.addresses.reversedEvals,ho.addresses.theta,pn_offset]
  rfl

#assert_axioms segment_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms cell_addr [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
