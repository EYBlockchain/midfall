import Midfall.Compiler.Middle.Frame

/-! Check the live intervals of the PCS stage directly against the
certificate output. The checks are independent of every proof value,
challenge and memory state. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {o : CertOut} {l : Vm.Plan}
    {s t u : EvmState} {p q n i : Nat}


open NativeSchedule (permCount evalCount)
open Midfall.LoweringV3 (readAlgebraQuotientCount)

def regions (vk : VerifyingKey FrR G) (l : Vm.Plan) : List (Nat × Nat) :=
  let m := l.memory
  [ (pn m.vkMptr,l.vk.len), (pn m.xMptr,32), (pn m.x1Mptr,32), (pn m.x2Mptr,32)
  , (pn m.x3Mptr,32), (pn m.x4Mptr,32), (pn m.fComMptr,128), (pn m.piMptr,128)
  , (pn m.qEvalCptrMptr,32), (pn m.reversedEvalsMptr,32*evalCount vk)
  , (pn m.lookupMCommsMptrBase,128*vk.cs.lookups.size)
  , (pn m.permZCommsMptrBase,128*permCount vk)
  , (pn m.lookupHelperCommsMptrBase,128*(Parser.lookupSizes vk).sum)
  , (pn m.lookupZCommsMptrBase,128*vk.cs.lookups.size)
  , (pn m.trashcanCommsMptrBase,128*vk.cs.trashcans.size)
  , (pn m.quotientLimbCommsMptrBase,128*readAlgebraQuotientCount Features.solidity vk) ]

def Layout (vk : VerifyingKey FrR G) (o : CertOut) (w : Weights.Config) : Prop :=
  let l := o.out.plan
  31 ≤ l.vk.constants.length ∧
  (∀ z ∈ regions vk l, Safe o w z.1 z.2) ∧
  ∀ j ∈ l.meta_.adviceIndices, Safe o w (pn l.memory.adviceCommsMptrBase+128*j) 128

instance (vk : VerifyingKey FrR G) (o : CertOut) (w : Weights.Config) :
    Decidable (Layout vk o w) := by
  unfold Layout; dsimp only; infer_instance

variable {w : Weights.Config}

theorem Layout.atRegion (h : Layout vk o w) {a len : Nat}
    (hmem : (a,len) ∈ regions vk o.out.plan) : Safe o w a len := h.2.1 _ hmem

theorem Layout.keySize (h : Layout vk o w) : 32 ≤ o.out.plan.vk.len := by
  have hh := h.1
  unfold Halo2VerifyingKey.len
  omega

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


def check (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bool :=
  let R := renderOf gi b.base.output
  Weights.stageCheck gi.vk R.plan R.pv R.consts &&
    decide (Layout gi.vk b.base.output (Weights.config R.plan R.pv))

structure Checked (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Prop where
  weights : Weights.Checked gi.vk b.base.output.out.plan (viewOf gi b.base)
    (renderOf gi b.base.output).consts
  layout : Layout gi.vk b.base.output (Weights.config b.base.output.out.plan (viewOf gi b.base))

theorem check_ok (h : check gi b = true) : Checked gi b := by
  obtain ⟨hw,hl⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨Weights.stageCheck_ok hw,of_decide_eq_true hl⟩

#assert_axioms Layout.atRegion [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.keySize [propext, Classical.choice, Quot.sound] native []
#assert_axioms check_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

