import Midfall.Compiler.Coverage.Vm.Typed
import Midfall.Compiler.Coverage.Direct

/-! A single typed gate stream for both quotient planners, in source gate and polynomial order. Every gate retains its first simple-selector column. All emitted loads, coefficients, expression depths and counts are bounded from the independent circuit profile. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

variable {v : Key} {n b j k : Nat} {cs : Array Nat} {s : Streams}
  {u : Slot} {f : Vm.Frame} {m l : VerifierMemoryLayout} {d : Data}
  {x y : Halo2VerifyingKey} {rows : Gates}

abbrev Inputs := List (Expression FrR)
abbrev Leaves := List (Direct.Expr FrR)

def polys (gs : List (Gate FrR)) : Inputs := gs.flatMap fun g => g.polynomials.toList

def columns (v : Key) : List Nat := (List.range v.cs.numFixedColumns).filter v.cs.hasSimpleSelectorCol

theorem distinct (v : Key) : (columns v).Nodup := List.nodup_range.filter _

theorem column_bound (h : Initial v n b cs) : (columns v).length ≤ 128 :=
  (List.length_filter_le ..).trans (by rw [List.length_range]; exact h.dimensions.fixed)

theorem target_mem {g : Gate FrR} (hq : Queries v.cs) (hg : g ∈ v.cs.gates.toList)
    (k : Nat) (hk : Direct.target g = some k) : k ∈ columns v := by
  have h : k ∈ (g.queriedSelectors.toList.filter (fun a => a.isSimple)).map (fun a => a.index) := by
    rw [Direct.target] at hk
    split at hk
    · cases hk
      rename_i he
      rw [he]
      exact List.mem_cons_self
    · contradiction
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
  obtain ⟨ha,hs⟩ := List.mem_filter.mp ha
  obtain ⟨hb,hs⟩ := hq.targets _ hg _ ha hs
  exact List.mem_filter.mpr ⟨List.mem_range.mpr hb,hs⟩

def vmRows (f : Vm.Frame) (ys : Leaves) : List QuotientExpr :=
  ys.map (Vm.toExpr (Vm.alloc f))

structure Emitted (v : Key) (f : Vm.Frame) (xs : Inputs) (ys : Leaves) : Prop where
  vm : ∀ δ, xs.mapM (parsed f δ) = .ok (vmRows f ys)
  source : ∀ z ∈ ys, ∃ e ∈ xs, Typed v f e z
  count : (ys.map nodes).sum = (xs.map weight).sum
  size : ys.length = xs.length

variable {xs xs' : Inputs} {ys ys' : Leaves}

theorem Emitted.nil : Emitted v f [] [] :=
  ⟨fun _ => rfl,by simp,rfl,rfl⟩

theorem Emitted.cons {a : Expression FrR} {z : Direct.Expr FrR}
    (h : Emitted v f xs ys) (t : Typed v f a z) : Emitted v f (a :: xs) (z :: ys) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro δ
    rw [List.mapM_cons,show parsed f δ a = _ from t.vm δ,h.vm]
    rfl
  · intro y hy
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨a,List.mem_cons_self,t⟩
    · obtain ⟨e,he,ht⟩ := h.source _ hm
      exact ⟨e,List.mem_cons_of_mem _ he,ht⟩
  · simp [h.count,t.count]
  · simp [h.size]

theorem Emitted.append (h : Emitted v f xs ys) (h' : Emitted v f xs' ys') :
    Emitted v f (xs ++ xs') (ys ++ ys') := by
  refine ⟨?_,?_,?_,?_⟩
  · intro δ
    rw [List.mapM_append,h.vm,h'.vm]
    simp only [vmRows,List.map_append]
    rfl
  · intro z hz
    rcases List.mem_append.mp hz with hm | hm
    · obtain ⟨e,he,ht⟩ := h.source _ hm
      exact ⟨e,List.mem_append_left _ he,ht⟩
    · obtain ⟨e,he,ht⟩ := h'.source _ hm
      exact ⟨e,List.mem_append_right _ he,ht⟩
  · simp [h.count,h'.count]
  · simp [h.size,h'.size]

theorem emitted (hr : Ready v f) (ht : ∀ e ∈ xs, Term v.cs e)
    (h : xs.mapM (Direct.lower v.cs) = some ys) : Emitted v f xs ys := by
  induction xs generalizing ys with
  | nil => cases h; exact .nil
  | cons a xs ih =>
    obtain ⟨z,hz⟩ := typed hr (ht a List.mem_cons_self)
    rw [List.mapM_cons,hz.direct] at h
    cases hs : xs.mapM (Direct.lower v.cs) with
    | none => rw [hs] at h; cases h
    | some zs =>
      rw [hs] at h; cases h
      exact (ih (fun _ hm => ht _ (List.mem_cons_of_mem _ hm)) hs).cons hz

theorem blocks (hr : Ready v f) (hc : Circuit v n) {gs : List (Gate FrR)}
    (hs : ∀ g ∈ gs, g ∈ v.cs.gates.toList) (hd : Direct.compileGates v.cs gs = some rows) :
    Emitted v f (polys gs) (rows.map Prod.snd) ∧
    ∀ r ∈ rows, ∀ k, r.1 = some k → k ∈ columns v := by
  induction gs generalizing rows with
  | nil => cases hd; exact ⟨.nil,by simp⟩
  | cons g gs ih =>
    rw [Direct.compileGates] at hd
    obtain ⟨zs,hz,hd⟩ := Option.bind_eq_some_iff.mp hd
    obtain ⟨rs,hg,hd⟩ := Option.bind_eq_some_iff.mp hd
    cases hd
    obtain ⟨he,hm⟩ := ih (fun _ h => hs _ (List.mem_cons_of_mem _ h)) hg
    have h := hs g List.mem_cons_self
    constructor
    · have ht := emitted hr (fun _ hx => hc.terms.gate h hx) hz
      simpa [polys,Function.comp_def]
        using ht.append he
    · rw [List.forall_mem_append]
      refine ⟨?_,hm⟩
      intro r hrow k hk
      obtain ⟨z,_,rfl⟩ := List.mem_map.mp hrow
      exact target_mem hc.queries h k hk

theorem gateCount (v : Key) (b : Nat) (cs : Array Nat) :
    (schedule v b cs).gates = (polys v.cs.gates.toList).length := by
  change ((v.cs.gates.map (fun g => g.polynomials.size)).foldl (fun a b => a + b) 0) = _
  rw [← Array.foldl_toList,Array.toList_map]
  simp only [polys,List.length_flatMap,Array.length_toList]
  exact (List.sum_eq_foldl ..).symm

def weightRows (rs : Gates) := ((rs.map Prod.snd).map nodes).sum

structure Stream (v : Key) (f : Vm.Frame) (rows : Gates) : Prop where
  direct : Direct.compileGates v.cs v.cs.gates.toList = some rows
  exprs : Emitted v f (polys v.cs.gates.toList) (rows.map Prod.snd)
  targets : ∀ r ∈ rows, ∀ k, r.1 = some k → k ∈ columns v
  reads : ∀ r ∈ rows, ∀ u ∈ Vm.slots r.2, u ∈ querySlots v.cs
  stack : ∀ r ∈ rows, depth r.2 ≤ 128
  count : weightRows rows ≤ 32768
  size : 0 < rows.length ∧ rows.length ≤ 128

theorem stream_of_direct (h : Initial v n b cs) (hr : Ready v f)
    (hd : Direct.compileGates v.cs v.cs.gates.toList = some rows) : Stream v f rows := by
  obtain ⟨he,ht⟩ := blocks hr h.key (fun _ a => a) hd
  have hin : ∀ r ∈ rows, ∃ e ∈ expressions v.cs, Typed v f e r.2 := by
    intro r hm
    obtain ⟨e,hs,he⟩ := he.source r.2 (List.mem_map.mpr ⟨r,hm,rfl⟩)
    exact ⟨e,List.mem_append_left _ (List.mem_append_left _ hs),he⟩
  refine ⟨hd,he,ht,?_,?_,?_,?_⟩
  · intro r hm
    obtain ⟨_,_,he⟩ := hin _ hm
    exact he.reads
  · intro r hm
    obtain ⟨e,hs,he⟩ := hin _ hm
    rw [he.stack]
    exact h.dimensions.depth e hs
  · rw [weightRows,he.count]
    have hb := h.dimensions.totalWeight
    simp only [expressions,List.map_append,List.sum_append] at hb
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hb)
  · have hl := he.size
    rw [List.length_map] at hl
    rw [hl]
    exact h.dimensions.equations

theorem stream (h : Initial v n b cs) (hr : Ready v f) : ∃ rows, Stream v f rows := by
  obtain ⟨rs,hd,_⟩ := gate_coverage h.key.terms
  exact ⟨rs,stream_of_direct h hr hd⟩

theorem Stream.resolved (ht : Stream v f rows) (hr : Ready v f) :
    ∀ g ∈ rows, Vm.resolved f g.2 = true := fun _ h => hr.resolved (ht.reads _ h)

theorem Stream.length (ht : Stream v f rows) (b : Nat) (cs : Array Nat) :
    (schedule v b cs).identities.gates = rows.length := by
  have hl := ht.exprs.size
  rw [List.length_map] at hl
  exact (gateCount v b cs).trans hl.symm

end Qvm

#assert_axioms Qvm.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.column_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.target_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emitted.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emitted.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emitted.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.blocks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.gateCount [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.stream_of_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.stream [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Stream.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Stream.length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

