import Midfall.Compiler.Coverage.Pcs.Complete
import Midfall.Compiler.Coverage.Arena.Memory
import Midfall.Compiler.Coverage.Vm.NewRel
import Midfall.Compiler.Coverage.Vm.Settings

/-! The QVM placement and PCS text obligations follow from the native profile, even on the spill branch. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

open Midfall.Generator.QuotientBlocks Qvm.Emit Qvm.Emit.Check
variable {b u : Nat} {cs : Array Nat} {w : Arithmetic.Candidate}
  {parts : QuotientIdentityParts} {pcs : PcsMemoryRequirements}
  {z : PlannedQuotient} {l : Vm.Plan} {o : CertOut}

abbrev buildOf (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) :=
  buildInputsOf gi (schedule gi.vk b cs).metadata

theorem placement (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Qvm.Artifact.Settings gi)
    (hw : Prepared (buildOf gi b cs) gi.E.delta (schedule gi.vk b cs) parts w) :
    Before (schedule gi.vk b cs) gi.cfg.numInstances w gi.cfg.accumulator
      (if gi.cfg.accumulator.isSome then 1 else 0) := by
  obtain ⟨hf,hp⟩ := keys (i := buildOf gi b cs) hi hw
  refine ⟨hs.terms,?_,?_⟩
  · intro u _ pcs hl
    exact Arena.vm (cfg := config w _ u pcs) hl
  · intro u _ pcs _
    exact Pcs.checks hi hf hp _ _ _ _

theorem pcs_output (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hw : Prepared (buildOf gi b cs) gi.E.delta (schedule gi.vk b cs) parts w)
    (he : Executed gi.vk (schedule gi.vk b cs) gi.cfg.numInstances w
      (if gi.cfg.accumulator.isSome then 1 else 0) u pcs z l) (ht : gi.flags.trace = false) :
    ∃ jobs, computations l.meta_ l.data l.memory Features.solidity.truncatedChallenges
      gi.flags.trace = .ok jobs := by
  obtain ⟨hf,hp⟩ := keys (i := buildOf gi b cs) hi hw
  rw [ht,he.result]
  obtain ⟨_,_,_,hx⟩ := Pcs.emitted hi hf hp (offset (schedule gi.vk b cs) gi.cfg.numInstances)
    (placed (schedule gi.vk b cs) gi.cfg.numInstances w
      (if gi.cfg.accumulator.isSome then 1 else 0) u pcs) Features.solidity.truncatedChallenges
  exact ⟨_,hx⟩


#assert_axioms placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms pcs_output [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
