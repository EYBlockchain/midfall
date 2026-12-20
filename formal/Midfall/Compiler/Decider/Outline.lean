import Midfall.Compiler.Decider.Profile
import Midfall.Compiler.Evaluator.Caller
import Midfall.Compiler.Stamp
import Midfall.Compiler.Optimized.Recognize

/-! Supported source targets, full-domain inputs and shared plan checks. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable [DecidableEq G₂]
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}

/-- This test is used before lowering. External Direct has no production
renderer. An accumulator requires the twelve-word layout in Profile. -/
inductive Target where
  | qvm
  | direct
  | optimized (options : Optimized.Options)
  | external (pin : Evaluator.Pin)
  deriving DecidableEq, Repr

def Target.mode : Target → Mode
  | .direct | .optimized _ => .direct
  | _ => .qvm

def Target.pin : Target → Option Evaluator.Pin
  | .external p => some p
  | _ => none

def Target.matches (target : Target) (flags : RenderFlags) : Prop :=
  flags.externalQuotient = target.pin.isSome ∧ flags.expectedQuotient = target.pin

instance (target : Target) (flags : RenderFlags) : Decidable (target.matches flags) := by
  unfold Target.matches; infer_instance

def accepted (gi : GenInput r G₁ G₂ Gₜ) : Bool :=
  profileCheck (core gi) && metadata gi && placement gi.flags &&
    (gi.cfg.accumulator.isNone || encoding gi.cfg.accumulator gi.cfg.numInstances)

structure Accepted (gi : GenInput r G₁ G₂ Gₜ) : Prop where
  shape : Shape (core gi)
  build : Metadata gi
  placed : Placed gi.flags
  form : gi.cfg.accumulator = none ∨ Profile gi

omit [DecidableEq G₂] in
theorem accepted_ok (h : accepted gi = true) : Accepted gi := by
  simp only [accepted,Bool.and_eq_true,Bool.or_eq_true,Option.isNone_iff_eq_none,
    profileCheck_iff,metadata_iff,placement_iff] at h
  obtain ⟨⟨⟨hs,hm⟩,hp⟩,he⟩ := h
  exact ⟨hs,hm,hp,he.imp_right fun he => ⟨hs,hm,encoding_ok he,hp⟩⟩

omit [DecidableEq G₂] in
theorem Accepted.supported (h : Accepted gi) (hl : layoutCheck (renderOf gi out) = true)
    (hn : out.out.model.accFixedBases = []) : SupportedW (renderOf gi out) := by
  rcases h.form with ha | ha
  · have b := h.shape
    refine ⟨⟨b.advice,b.instShape,b.wf.instanceRotZero,b.wf.singlePhase,
      b.wf.domainConsistent.2,b.points,(Bool.and_eq_true _ _).mp hl,b.production,b.wf,b.separate⟩,
      Or.inl ha,?_,?_⟩
    · intro enc he
      cases ha.symm.trans he
    · rcases h.placed with hi | ⟨hx,n,k,hq,_⟩
      · exact Or.inl hi
      · exact Or.inr ⟨hx,n,k,hq⟩
  · exact ha.supported hl hn

def admitInput (gi : GenInput r G₁ G₂ Gₜ) (target : Target) : Bool :=
  accepted gi && decide (target.matches gi.flags) &&
    decide (gi.srs.gLagrange.length = gi.vk.domain.n) &&
    match rawMetaOf gi with
    | some raw => metaCountsBoundB raw
    | none => false

structure InputOK (gi : GenInput r G₁ G₂ Gₜ) (target : Target) : Prop extends Accepted gi where
  selected : target.matches gi.flags
  basis : gi.srs.gLagrange.length = gi.vk.domain.n
  counts : ∃ raw, rawMetaOf gi = some raw ∧ metaCountsBoundB raw = true

variable {target : Target}

omit [DecidableEq G₂] in
theorem admit_ok (h : admitInput gi target = true) : InputOK gi target := by
  simp only [admitInput,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hp,hs⟩,hb⟩,hm⟩ := h
  refine ⟨accepted_ok hp,hs,hb,?_⟩
  split at hm
  · exact ⟨_,by assumption,hm⟩
  · contradiction

/-- These checks and proofs concern the actual plan and payload, independent
of the selected arithmetic lowering or the number of Solidity files. -/
def fits (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Bool :=
  let o := a.output
  let R := renderOf gi o
  environmentCheck R && payloadCheck R && layoutCheck R && wireCheck R &&
    decide (callSize R < 2^36) && decide (Solidity.consistent gi a) &&
    decide (Slots o) && decide (o.out.plan.vk.len < 2^200) &&
    decide (o.out.model.accFixedBases = []) && decide (o.out.model.embeddedVk.isNone = true)

structure Fits (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) : Prop where
  env : EnvAgrees gi.E gi.vk (viewOf gi a) (renderOf gi a.output).params
    (renderOf gi a.output).sG2gen
  key : LoweringV3.PayloadAgrees (renderOf gi a.output)
  layout : layoutCheck (renderOf gi a.output) = true
  wire : WireFacts (renderOf gi a.output)
  size : callSize (renderOf gi a.output) < 2^36
  constants : Parameters (viewOf gi a) a.output.out.model a.extra
  positions : KeyLayout (viewOf gi a) a.output.out.model gi.cfg.numInstances
  schedule : NativeSchedule.check gi.vk a.output.out.plan.proofLayout = true
  slots : Slots a.output
  length : a.output.out.plan.vk.len < 2^200
  emptyBases : a.output.out.model.accFixedBases = []
  separate : a.output.out.model.embeddedVk.isNone = true

theorem fits_ok (h : fits gi a = true) : Fits gi a := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,environmentCheck_iff,payloadCheck_iff,
    wireCheck_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨e,k⟩,l⟩,w⟩,s⟩,c⟩,x⟩,n⟩,b⟩,v⟩ := h
  exact ⟨e,k,l,w,s,c.1,c.2.1,c.2.2,x,n,b,v⟩

#assert_axioms accepted_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Accepted.supported [propext, Classical.choice, Quot.sound] native []
#assert_axioms admit_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms fits_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
