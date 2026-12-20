import Midfall.Compiler.Coverage.Vm.Check
import Midfall.Compiler.Coverage.Placement
import Midfall.Compiler.Coverage.Payload.Bound

/-! Discharge the QVM fallback generator for both input adapters and the base arithmetic certificate. -/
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


open Payload (Common Space Ground Sites Realized)
open Qvm.Emit.Check
open Pcs (needed)

namespace Relative


theorem before (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Qvm.Artifact.Settings gi) :
    Allocator gi b cs :=
  fun _ _ h => placement hi hs h

theorem compute (hi : Initial gi.vk gi.cfg.numInstances b cs) (hg : Ground gi) :
    Computations gi b cs :=
  fun _ _ _ _ _ _ hw he => pcs_output hi hw he hg.quiet

theorem generated (h : BaseAdvertised c x) (hi : Initial x.key x.instances b cs) :
    ∃ out, Arithmetic.generate (P := pairingC) x.input = .ok out ∧
      Materialized x.input b cs out :=
  base_all h hi (before hi (Qvm.Artifact.base x)) (compute hi (Payload.pinned x))

theorem generated_wide (h : Advertised t q) (hd : q.Denotes t gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) :
    ∃ out, Arithmetic.generate (P := pairingC) gi = .ok out ∧ Materialized gi b cs out :=
  wide_all h hd hi (before hi (Qvm.Artifact.wide h hd)) (compute hi (Payload.widened h hd))

theorem realized (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (h : CandidateFor gi b cs w parts) (he : Done gi b cs w u pcs z o.out.plan) :
    Realized gi b cs (config w (terms gi) u pcs) o := by
  have ht : terms gi < 2^96 := by unfold terms; split <;> decide
  refine ⟨origin he.result,
    ⟨(state_bound h.bounds _ _ _).trans_lt (by decide),
     (stack_bound h.bounds he.bound _ _).trans_lt (by decide),ht,he.limited⟩,?_,?_⟩
  · rw [he.selected.key]; exact h.key_ok.1
  · rw [he.selected.key]; exact (h.length_bound hi.key).trans_lt (by decide)

theorem checked (h : BaseAdvertised c x) (hi : Initial x.key x.instances b cs) (hn : Space x.instances) :
    ∃ o, Arithmetic.checked (P := pairingC) x.input = some o ∧ Materialized x.input b cs o := by
  obtain ⟨o,hg,hm⟩ := generated h hi
  refine ⟨o,hm.checked hi rfl ?_ hg,hm⟩
  obtain ⟨w,parts,u,pcs,z,jobs,hw,_,_,he,_,_⟩ := hm
  have hr := realized (o := o) hi hw he
  have hl : Decider.Lowered x.input (.qvm o) := .qvm (.relative (Arithmetic.generated hg))
  exact (hr.common (Payload.pinned x) hi hn hl).check h

end Relative


#assert_axioms Relative.before [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.compute [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.generated_wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.realized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Relative.checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
