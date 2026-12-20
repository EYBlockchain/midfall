import Midfall.Compiler.Coverage.External.Links
import Midfall.Compiler.Coverage.Vm.Physical

/-! A shared post-lowering proof context for verifier layout and syntax. -/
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


open Pcs (needed)
open Solidity (Bundle)
open QuotientFold (sortedNats)

variable {b k : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {B : Bundle} {l : Vm.Plan}

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

/-- The same geometric data is used for all targets, before examining emitted bytes. -/
structure Assembly (q : Input) (t : Decider.Target) (gi : DeciderRequest.Model)
    (b : Nat) (cs : Array Nat) (cfg : VerifierMemoryLayoutConfig) (B : Bundle) : Prop where
  denotes : q.Denotes t gi
  accepted : Decider.Accepted gi
  plan : Decider.Plan gi t.mode B
  realized : Payload.Realized gi b cs cfg B.base.output
  frame : Relative.Frame gi b cs cfg B.base.output

theorem Flow.Assembler.distinct (h : Flow.Assembler vk n b cs k cfg l) :
    l.sortedSimple.Nodup := by
  rw [h.sorted,sortedNats,List.nodup_mergeSort]
  exact List.nodup_range.filter _

namespace Assembly
variable (h : Assembly q t gi b cs cfg B)
include h

theorem planned : Flow.Planned q b cs (needed (schedule gi.vk b cs)) cfg B := by
  have ht := h.frame.toAssembler
  generalize hw : needed (schedule gi.vk b cs) = k at ht ⊢
  rw [h.denotes.fields.1,h.denotes.fields.2.1] at ht
  exact ⟨ht.initial,ht.points,ht.capacity,ht.origin⟩

theorem sorted : B.base.output.out.plan.sortedSimple.length ≤ q.key.cs.numSimpleSelectors := by
  rw [h.frame.length,h.denotes.fields.1]

theorem simple : q.key.cs.numSimpleSelectors ≤ 128 :=
  h.planned.initial.key.selectors.trans h.planned.initial.dimensions.fixed

theorem addresses :
    let z := Flow.site q b cs (needed (schedule gi.vk b cs)) B
    B.reads.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length) := by
  have he := Writes.addresses h.frame.initial h.frame.origin h.frame.allocated h.plan.resolved
  generalize hx : needed (schedule gi.vk b cs) = k at he ⊢
  rw [h.denotes.fields.1,h.denotes.fields.2.1] at he
  exact he

theorem published : Syntax.Published gi B.base :=
  h.realized.published h.frame.initial h.accepted h.plan.lowered

theorem stages {fuel : Nat}
    (hm : Ending.Markers gi B)
    (hp : Opening.check gi.vk B.base.output B.reads
      ((renderOf gi B.base.output).slice .pcs) = true)
    (hf : Flow.flowFuel q.key q.instances ≤ fuel) :
    Decider.stageCheck fuel gi B = true ∧
      Decider.readCheck fuel (renderOf gi B.base.output) = true :=
  Ending.stages h.planned h.denotes h.accepted h.plan h.frame.header h.sorted hm hp hf

end Assembly

theorem Relative.Routed.assembly (h : Relative.Routed gi b cs B)
    (hd : q.Denotes t gi) (ht : t.mode = .qvm) (ha : Decider.Accepted gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Payload.Sites gi.vk b cs) :
    ∃ cfg, Assembly q t gi b cs cfg B := by
  obtain ⟨cfg,hr,hf⟩ := Relative.frame hi hs h.payload
  exact ⟨cfg,hd,ha,by rw [ht]; exact Decider.planned h.planned,hr,hf⟩


#assert_axioms Flow.Assembler.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.sorted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.simple [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.published [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.stages [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.Routed.assembly [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
