import Midfall.Compiler.Coverage.Vm.Frame

/-! Discharge the memory and selector obligations for the actual typed lowering environment. Relocation requires no hypothesis on the size of an absolute pointer. -/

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

open Vk.Relative (Located symbolic)
open Midfall.CheckedGenerator.Vm.Execution (physical)

structure Ready (v : Key) (f : Vm.Frame) : Prop where
  simple : ∀ q ∈ v.cs.fixedQueries.toList,
    f.meta_.simpleSelectorCols.contains q.1.index = v.cs.hasSimpleSelectorCol q.1.index
  read : ∀ u ∈ querySlots v.cs, ∃ p, Vm.lookup f u = .ok (.mem p) ∧ Vm.fits p = true

theorem selector_flag (h : Initial v n b cs) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) (q : Column × Rotation)
    (hq : q ∈ v.cs.fixedQueries.toList) :
    (input (schedule v b cs) x m k).meta_.simpleSelectorCols.contains q.1.index =
      v.cs.hasSimpleSelectorCol q.1.index := by
  have hb := (h.key.queries.fixed q hq).2.1
  change ((List.range v.cs.numFixedColumns).filter v.cs.hasSimpleSelectorCol).contains _ = _
  rw [Bool.eq_iff_iff]
  simp [hb]

theorem ready_relative (h : Initial v n b cs) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    Ready v (input (schedule v b cs) x (symbolic m) k) := by
  refine ⟨selector_flag h x _ k,?_⟩
  intro u hu
  rcases index h hu with ⟨j,hj⟩ | rfl
  · exact ⟨_,relative_lookup hj ..,Vk.Relative.fits (hj.bound.trans h.evals)⟩
  · exact ⟨_,public_lookup ..,rfl⟩

theorem ready_absolute (h : Initial v n b cs) (x : Halo2VerifyingKey)
    (hn : Narrow (schedule v b cs) m) (k : Nat) :
    Ready v (input (schedule v b cs) x m k) := by
  refine ⟨selector_flag h x m k,?_⟩
  intro u hu
  rcases index h hu with ⟨j,hj⟩ | rfl
  · exact ⟨_,literal_lookup hj x hn.loc k,hn.fit hj.bound⟩
  · exact ⟨_,public_lookup ..,rfl⟩

theorem Ready.at (hr : Ready v f) (hu : u ∈ querySlots v.cs) :
    Vm.lookup f u = .ok (.mem (Vm.alloc f u)) ∧ Vm.fits (Vm.alloc f u) = true ∧
    Vm.resolveMem f u = some (Vm.alloc f u) := by
  obtain ⟨p,hp,hfit⟩ := hr.read u hu
  simp [Vm.alloc,Vm.resolveMem,hp,hfit]

theorem Ready.resolved (hr : Ready v f) {z : Direct.Expr FrR}
    (hz : ∀ u ∈ Vm.slots z, u ∈ querySlots v.cs) : Vm.resolved f z = true := by
  apply List.all_eq_true.mpr
  intro a ha
  rw [(hr.at (hz a ha)).2.2]
  rfl

theorem mem_site {qs : Array (Column × Rotation)} {i : Option Nat} {a : Nat} {k : Int}
    (h : Site qs i a k) :
    ∃ q ∈ qs.toList, q.1.index = a ∧ q.2.int = k := by
  obtain ⟨j,_,hm⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨q,hq,he⟩ := Option.map_eq_some_iff.mp hm
  rcases Prod.mk.inj he with ⟨rfl,rfl⟩
  exact ⟨q,List.mem_iff_getElem?.mpr ⟨j,by simpa using hq⟩,rfl,rfl⟩

theorem advice_slot {i : Option Nat} {a : Nat} {k : Int}
    (h : Site v.cs.adviceQueries i a k) : Slot.advice a k ∈ querySlots v.cs := by
  obtain ⟨q,hq,rfl,rfl⟩ := mem_site h
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨q,hq,rfl⟩)))

theorem instance_slot {i : Option Nat} {a : Nat} {k : Int}
    (h : Site v.cs.instanceQueries i a k) : Slot.instanceCol a k ∈ querySlots v.cs := by
  obtain ⟨q,hq,rfl,rfl⟩ := mem_site h
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))

theorem fixed_slot {i : Option Nat} {a : Nat} {k : Int}
    (h : Site v.cs.fixedQueries i a k) (hn : v.cs.hasSimpleSelectorCol a = false) :
    Slot.fixed a k ∈ querySlots v.cs := by
  obtain ⟨q,hq,rfl,rfl⟩ := mem_site h
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_filterMap.mpr ⟨q,hq,by simp [hn]⟩)))

theorem simple_query (hr : Ready v f) {i : Option Nat} {a : Nat} {k : Int}
    (h : Site v.cs.fixedQueries i a k) (hs : v.cs.hasSimpleSelectorCol a = true) :
    f.env.fixed a k = .ok (.const (frWord (p := r) 1)) := by
  obtain ⟨q,hq,rfl,rfl⟩ := mem_site h
  have hc := hr.simple q hq
  rw [DataQuotientExpressionEnv.env]
  simp only [hc,hs,ite_true]
  rfl


end Qvm

#assert_axioms Qvm.selector_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.ready_relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.ready_absolute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Ready.at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Ready.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.mem_site [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.advice_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.instance_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.fixed_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.simple_query [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

