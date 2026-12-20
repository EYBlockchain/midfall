import Midfall.Compiler.Coverage.Arena.Blocks

/-! The memory map and spill rewrite yield exactly the same thirty regions used in the region proof. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

open Layout (allocated atOffset)
open WirePlan (top words)

variable {s : Streams} {n k : Nat} {key : Halo2VerifyingKey} {cfg : VerifierMemoryLayoutConfig}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem raw_regions :
    (allocated s n k key (top s n k) cfg).map.regions = (spec s n k key cfg).regions false :=
  by
    simp only [allocated,VerifierMemoryLayout.new,MemoryArena.allocPhaseScratch,
      MemoryArena.allocAfter,MemoryArena.allocFixed,MemoryArena.scratchAllocator,
      ScratchAllocator.allocPhaseScratch,MemoryArena.intoMap,memoryArenaDefault,
      MemoryMap.push,memoryMapDefault,List.cons_append,List.nil_append,
      Spec.regions]
    repeat' apply congrArg₂ List.cons
    all_goals rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem relocated {z : Spec} {m : VerifierMemoryLayout}
    (ht : m.traceU256Mptr = z.trace) (hc : m.pcs = z.pcs) :
    (z.regions false).map (Spill.relocate m) = z.regions true := by
  unfold Spill.relocate Spill.evals Spill.powers Spill.start
  rw [ht,hc]
  rfl

theorem regions :
    (Spill.adjust (allocated s n k key (top s n k) cfg)).map.regions =
      (spec s n k key cfg).regions (Spill.needed cfg.pcs) := by
  let m := allocated s n k key (top s n k) cfg
  have eq : Spill.needed m.pcs = Spill.needed cfg.pcs := rfl
  cases hm : Spill.needed m.pcs with
  | false =>
    rw [Spill.retained hm,← eq,hm]
    exact raw_regions
  | true =>
    rw [(Spill.reserved hm).2.2.2.1,← eq,hm,raw_regions]
    exact relocated trace_eq rfl

end Arena


#assert_axioms Arena.raw_regions [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.relocated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.regions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
