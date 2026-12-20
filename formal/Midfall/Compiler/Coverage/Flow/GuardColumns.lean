import Midfall.Compiler.Coverage.Flow.GuardTotal

/-! Current-row permutation reads, including the Rust equality of numeric rotations. -/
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


namespace Guards

open Direct.Structured
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {I : Inputs} {δ : Fr r}


open Permutation (atIndex chunkOf)
variable {u : Column}

theorem same_column {c d : Column} (hi : c.index = d.index) (hc : classOf c = classOf d) :
    c = d := by
  rcases c with ⟨i,x⟩
  rcases d with ⟨j,y⟩
  cases x <;> cases y <;> simp [classOf] at hc <;> simp [show i = j from hi]
  rename_i x y
  rcases x with ⟨⟨x⟩⟩; rcases y with ⟨⟨y⟩⟩
  exact congrArg (fun i => Advice.mk ⟨i⟩) hc

theorem current {qs : Array (Column × Rotation)} {u : Column}
    (h : (u.index, (0:Int)) ∈ qs.toList.map columnSite)
    (hc : ∀ q ∈ qs.toList, classOf q.1 = classOf u) :
    ∃ i, qs.toList.findIdx? (fun q => q == (u,Rotation.cur)) = some i ∧ i < qs.size := by
  obtain ⟨q,hq,he⟩ := List.mem_map.mp h
  obtain ⟨he,hr⟩ := Prod.mk.inj he
  have hcol := same_column (c := q.1) he (hc q hq)
  have hq' : (q == (u,Rotation.cur)) = true := by
    change ((q.1 == u) && (q.2.int == (0:Int))) = true
    rw [(Allocation.column_eq _ _).mpr hcol,show _ = true from beq_iff_eq.mpr hr]
    rfl
  have hs := List.findIdx?_eq_some_of_exists (p := fun x => x == (u,Rotation.cur))
    (xs := qs.toList) ⟨q,hq,hq'⟩
  exact ⟨_,hs,by simpa only [Array.length_toList] using (List.findIdx?_eq_some_iff_findIdx_eq.mp hs).1⟩

theorem at_ok {α : Type} {xs : Array α} {i : Nat} (h : i < xs.size) (s : String) :
    Produces (atIndex xs i s) := by
  rw [atIndex,Array.getElem?_eq_getElem h]
  exact ⟨_,rfl⟩

theorem column (hc : Circuit v n) (hu : u ∈ v.cs.permutation.columns.toList) :
    Produces (columnTerm v.cs (values v B) u) := by
  have hs := hc.queries.permutation u hu
  cases ht : u.columnType with
  | fixed =>
    simp only [InPermutation,classOf,ht] at hs
    obtain ⟨i,hi,hb⟩ := current (u := u) hs.2
      (fun q hq => (hc.queries.fixed q hq).1.trans (by simp [classOf,ht]))
    simp only [columnTerm,ConstraintSystem.getAnyQueryIndex,ht,
      ConstraintSystem.getFixedQueryIndex,hi,bind,Except.bind]
    apply at_ok
    simpa only [values,Inputs.queries,Direct.inputs,Array.size_map]
  | advice p =>
    simp only [InPermutation,classOf,ht] at hs
    obtain ⟨i,hi,hb⟩ := current (u := u) hs.2
      (fun q hq => (hc.queries.bounds q hq).1.trans (by simp [classOf,ht,hs.1]))
    simp only [columnTerm,ConstraintSystem.getAnyQueryIndex,ht,
      ConstraintSystem.getAdviceQueryIndex,hi,bind,Except.bind]
    apply at_ok
    simpa only [values,Inputs.queries,Direct.inputs,Array.size_map]
  | «instance» =>
    simp only [InPermutation,classOf,ht] at hs
    obtain ⟨i,hi,hb⟩ := current (u := u) hs
      (fun q hq => (hc.queries.inst q hq).trans (by simp [classOf,ht]))
    simp only [columnTerm,ConstraintSystem.getAnyQueryIndex,ht,
      ConstraintSystem.getInstanceQueryIndex,hi,bind,Except.bind]
    apply at_ok
    simpa only [values,Inputs.queries,Direct.inputs,Array.size_map]

theorem product (hc : Circuit v n) {i d : Nat} (hi : i < B.input.pe.size) :
    Produces (productTerm v.cs (values v B) B.input d i) := by
  have hcol : ∀ x ∈ chunkOf v.cs.permutation.columns i d,
      Produces (columnTerm v.cs (values v B) x) :=
    fun _ h => column hc (List.mem_of_mem_drop (List.mem_of_mem_take h))
  unfold productTerm
  dsimp only
  refine (at_ok hi _).bind (fun _ => ?_)
  refine Produces.bind (Produces.loop _ ?_) (fun _ => ?_)
  · intro p hp _
    obtain ⟨x,hx⟩ := hcol p.1 (List.of_mem_zip hp).1
    rcases p with ⟨col,perm⟩
    simp only [hx,bind,Except.bind]
    exact ⟨_,rfl⟩
  · refine Produces.bind (Produces.loop _ ?_) (fun _ => ⟨_,rfl⟩)
    intro c hc _
    obtain ⟨x,hx⟩ := hcol _ hc
    simp only [hx,bind,Except.bind]
    exact ⟨_,rfl⟩

#assert_axioms product [propext, Classical.choice, Quot.sound] native []

end Guards

end Midfall.CheckedGenerator.Coverage.Flow
