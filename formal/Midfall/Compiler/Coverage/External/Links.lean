import Midfall.Compiler.Coverage.Ending.Last
import Midfall.Compiler.Coverage.Relative.Plan

/-! Derive selected placement, arithmetic slots and both runtime commitments from the actual model. -/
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

namespace External

open Midfall.Generator.PlanNew (pn)
open Flow (Origin pn_offset offset_add Hits get_shared Upper Planned)
open Solidity (Parameters Artifact Bundle)
variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {o : CertOut} {ar : Solidity.Artifact} {pv : PlanView} {m : Model}
  {B : Bundle} {k b : Nat} {cs : Array Nat}

set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

open Midfall.Generator.QuotientFold
open Decider (Variant)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient} {v : Variant}

theorem is_external (h : Flow.Built gi o) :
    o.out.model.quotientExternal.isSome = gi.flags.externalQuotient := by
  obtain ⟨r,hr,hm⟩ := (Syntax.assembly h).rendering
  rw [hm.external]
  unfold LoweringPlan.quotientRendering at hr
  split at hr
  · obtain ⟨_,_,hr⟩ := Certified.cert_except_bind_ok hr
    cases hr
    simp_all only [QuotientRendering.intoTemplateParts,Option.isSome_some]
  · rename_i hn
    have he := Bool.eq_false_iff.mpr hn
    rw [he]
    split at hr
    · cases hr; rfl
    · obtain ⟨_,_,hr⟩ := Certified.cert_except_bind_ok hr
      cases hr; rfl

theorem addresses (ho : Origin z o.out.plan cfg) (hu : z.edge < 2^210)
    (hv : pv.memory = o.out.plan.memory) (hp : Parameters pv o.out.model ar.extra)
    (hh : Hits z (constTableOf o.out.model)) :
    Source.Addresses o (constTableOf o.out.model) := by
  have ha := ho.addresses
  have hc := z.edge_low
  have hx : Source.xSlot o = z.t+160 := by
    rw [Source.xSlot,ha.x]; exact pn_offset _
  have hq : Source.quotientSlot o = z.t+1056 := by
    rw [Source.quotientSlot,ha.quotient]; exact pn_offset _
  rw [Source.Addresses,hx,hq]
  have h : (constTableOf o.out.model).lookup "QUOTIENT_MPTR" = some (pn pv.memory.quotientMptr) :=
    get_shared hp (by decide +kernel) (by kernel_rfl)
  rw [hv,ha.quotient,pn_offset] at h
  exact ⟨hh.x,h,hh.keys.none (by kernel_rfl),hh.fr,by omega,by omega⟩

theorem pin_matches (hs : Decider.Selected B t v) : v.pin = t.pin := by
  cases hs <;> rfl

theorem linked (h : Planned q b cs k cfg B) (hd : q.Denotes t gi)
    (hp : Decider.Plan gi t.mode B) (hs : Decider.Selected B t v) :
    Decider.connection B.base.output v := by
  have a := Syntax.assembly (Flow.built hp.lowered)
  have hf : gi.flags.expectedQuotient = v.pin := by rw [hd.fields.2.2,pin_matches hs]; rfl
  have ht : gi.flags.externalQuotient = v.pin.isSome := by rw [hd.fields.2.2,pin_matches hs]; rfl
  have hk : B.base.output.out.model.k = q.key.domain.k := by
    rw [a.k]; change gi.vk.domain.k = _; rw [hd.fields.1]
  have hc := h.initial.key.bound.1
  refine ⟨a.expectedLen.trans (by rw [hf]),a.expectedCodehash.trans (by rw [hf]),
    (is_external (Flow.built hp.lowered)).trans ht,
    addresses h.origin h.edge_cap rfl hp.constants (h.hits hp),?_⟩
  rw [hk]; omega

end External


#assert_axioms External.is_external [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.pin_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.linked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
