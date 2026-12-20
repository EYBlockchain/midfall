import Midfall.Compiler.Coverage.Ending.Guard
import Midfall.Compiler.Coverage.Ending.Safe
import Midfall.Compiler.Coverage.Flow.Middle

/-! Final stage coverage with the two independent symbolic PCS runs isolated. -/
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

namespace Ending

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned site)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

/-- The extra PCS memory preservation run is requested only for a carried opening. -/
def Markers (gi : DeciderRequest.Model) (B : Bundle) : Prop :=
  gi.cfg.accumulator.isSome = true →
    Accumulator.pcsCheck gi.vk B.base.output B.reads
      ((renderOf gi B.base.output).slice .pcs) = true

theorem last (h : Planned q b cs k cfg B) (hd : q.Denotes t gi)
    (ht : Decider.Accepted gi) (hb : Decider.Plan gi t.mode B)
    (h31 : 31 ≤ B.base.output.out.plan.vk.constants.length)
    (hs : B.base.output.out.plan.sortedSimple.length ≤ q.key.cs.numSimpleSelectors)
    (hm : Markers gi B) : Decider.lastCheck gi B = true := by
  have hu := h.edge_cap
  have hi := h.hits hb
  have hp := h.origin
  have hz := room hp h31
  have ha := Flow.built hb.lowered
  have hf := single hp hu h31 hb.toFits ha
  unfold Decider.lastCheck
  dsimp only
  rcases ht.form with he|he
  · rw [he]; exact hf
  · obtain ⟨i,he,hn,_⟩ := he.acc
    have hc : gi.cfg.accumulator.isSome = true := by rw [he]; rfl
    have hq : i+12 = (Flow.site q b cs k B).n := by rw [hn,hd.fields.2.1]; rfl
    have hpins := batch_terms hp rfl hb.constants hb.positions.1 (Syntax.assembly ha).template hi
    have hr := Flow.return_safe hp ha hs
    have hx := hp.expected (h.shape hd hb) (pv := (renderOf gi B.base.output).pv)
      rfl rfl (h.taken hd hb).instances
    have hg := gas_amount ha hc hb.constants hb.emptyBases
    rw [he]
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨⟨guard_check hp (acc_fit hp hu h.fit hq) hpins hi hg,safe_parser hp hz hx⟩,
      safe_middle hp hz (h.taken hd hb) hr⟩,hm hc⟩,batch_check hf (batch_fit hp hu hz) hpins hc⟩

theorem scratch (ho : Origin z l cfg) (hu : z.edge < 2^210) :
    Opening.scratch l + 192 < 2^256 := by
  have hv := z.v_le
  have he := z.edge_low
  rw [Opening.scratch,ho.memory]
  change pn (Layout.atOffset z.v) - 256 + 192 < _
  rw [pn_offset]; omega

theorem stages {fuel : Nat} (h : Planned q b cs k cfg B) (hd : q.Denotes t gi)
    (ht : Decider.Accepted gi) (hb : Decider.Plan gi t.mode B)
    (h31 : 31 ≤ B.base.output.out.plan.vk.constants.length)
    (hs : B.base.output.out.plan.sortedSimple.length ≤ q.key.cs.numSimpleSelectors)
    (hm : Markers gi B)
    (hop : Opening.check gi.vk B.base.output B.reads
      ((renderOf gi B.base.output).slice .pcs) = true)
    (hf : Flow.flowFuel q.key q.instances ≤ fuel) :
    Decider.stageCheck fuel gi B = true ∧
      Decider.readCheck fuel (renderOf gi B.base.output) = true := by
  obtain ⟨hp,hr⟩ := h.transcript hd hb hf
  refine ⟨?_,hr⟩
  simp only [Decider.stageCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨hp,h.middle hd hb h31 hs⟩,hop⟩,scratch h.origin h.edge_cap⟩,last h hd ht hb h31 hs hm⟩

end Ending


#assert_axioms Ending.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.scratch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ending.stages [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
