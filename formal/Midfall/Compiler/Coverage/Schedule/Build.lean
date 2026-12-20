import Midfall.Compiler.Coverage.Vm.Resolve

/-! The checked quotient planners obtain the complete identity schedule on both symbolic and physical data. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Qvm Qvm.Callback

namespace Schedule

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {δ : FrR} {a : ConstraintSystemMeta} {d : Data} {m : VerifierMemoryLayout}
  {x : Halo2VerifyingKey} {c : ConstraintSystem FrR}
  {k j n b : Nat} {cs : Array Nat}
  {g : Gate FrR} {e : Expression FrR} {parts : QuotientIdentityParts}


theorem total_of_resolvable (h : Initial v n b cs) (δ : FrR)
    (hr : Resolvable v (input (schedule v b cs) x m k)) :
    let f := input (schedule v b cs) x m k
    ∃ parts, Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts := by
  let s := schedule v b cs
  let f := input s x m k
  obtain ⟨items,ev,hv⟩ := visit h x m δ k
  obtain ⟨rows,hs⟩ := stream h (ready_relative h x m k)
  have ha := align_from (f := f) hs hv
  obtain ⟨es,he⟩ := hr.gates δ h.key.terms
  have hlen : es.length = (polys v.cs.gates.toList).length := by
    rw [Runs.length_mapM he,polys]
    simp only [Gate.polynomials,Diagnostics.equations]
    rfl
  have hl : items.length = es.length := by
    rw [ha.length,hlen,← hs.exprs.size,List.length_map]
  have hg : items.length = f.meta_.protocol.quotient.gates := by
    change items.length = (schedule v b cs).gates
    rw [ha.length,gateCount,← hs.exprs.size,List.length_map]
  change Can (Descriptor.parts (frFieldCtx δ) (Diagnostics.cs v.cs) f.meta_ f.data)
  rw [Descriptor.parts]
  refine Can.fixed hv (Can.fixed he ?_)
  simp only [hl,beq_self_eq_true,↓reduceIte]
  apply Can.next
  · apply Can.map
    rintro ⟨⟨it,ex⟩,i⟩ hi
    have ht : it ∈ items := (List.of_mem_zip (underlying hi)).1
    dsimp only
    cases hsel : it.simpleSelectorIndex with
    | none => exact ⟨_,rfl⟩
    | some j =>
      have hj : j ∈ sortedNats f.meta_.simpleSelectorCols := ha.bound it ht j hsel
      obtain ⟨i,hi⟩ := position hj
      simp only [hi]
      exact ⟨_,rfl⟩
  intro gs hgs
  refine Can.next (Can.map fun _ _ => ⟨_,rfl⟩) ?_
  intro ps hps
  refine Can.next (Can.map fun _ _ => ⟨_,rfl⟩) ?_
  intro ls hls
  refine Can.next (Can.map fun _ _ => ⟨_,rfl⟩) ?_
  intro ts hts
  have hlookup : (Descriptor.lookupOrigins f.meta_.protocol.lookupChunks).length =
      f.meta_.protocol.quotient.lookup := origins s
  simp only [Runs.length_mapM hgs,Runs.length_mapM hps,Runs.length_mapM hls,
    Runs.length_mapM hts,List.length_zipIdx,List.length_zip,← hl,min_self,List.length_range,
    hg,hlookup,beq_self_eq_true,↓reduceIte]
  exact ⟨_,rfl⟩

theorem total (h : Initial v n b cs) (δ : FrR)
    (hr : Ready v (input (schedule v b cs) x m k)) :
    let f := input (schedule v b cs) x m k
    ∃ parts, Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts :=
  total_of_resolvable h δ hr.resolvable

theorem relative (h : Initial v n b cs) (δ : FrR) (m : VerifierMemoryLayout)
    (x : Halo2VerifyingKey) (k : Nat) :
    let f := input (schedule v b cs) x (Arithmetic.symbolic m) k
    ∃ parts, Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts :=
  total h δ (ready_relative h x m k)

theorem absolute (h : Initial v n b cs) (δ : FrR)
    (hm : Narrow (schedule v b cs) m) (x : Halo2VerifyingKey) (k : Nat) :
    let f := input (schedule v b cs) x m k
    ∃ parts, Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts :=
  total h δ (ready_absolute h x hm k)

/-- Physical emission only needs evaluation-array placement. The compiler
checks the VM packet widths later on its symbolic frame. -/
theorem physical (h : Initial v n b cs) (δ : FrR)
    (hm : Vk.Relative.Located m) (x : Halo2VerifyingKey) (k : Nat) :
    let f := input (schedule v b cs) x m k
    ∃ parts, Diagnostics.parts (frFieldCtx δ) v.cs f.meta_ f.data = .ok parts :=
  total_of_resolvable h δ (resolvable_absolute h x hm k)

end Schedule


#assert_axioms Schedule.total_of_resolvable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.physical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.absolute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
