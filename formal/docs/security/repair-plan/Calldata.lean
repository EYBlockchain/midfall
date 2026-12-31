import Midfall.Proofs.Main
import Midfall.Proofs.Text.Unique
import MidfallSecurity.Assembly.Contract
import MidfallSecurity.Assembly.Headline

/-!
# Proposed T7 at a particular printed verifier and a particular call

The trusted reader and may-fail Yul shell remain explicit. The schedule and
the original calldata determine the decoded inputs and messages. Delivering
a representation for those messages is a separate algebraic obligation.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Midfall.RepairPlan.Calldata
open YulSemantics
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Spec
open Midfall.Ir (Precompiles)
open Midfall.Security Midfall.Security.Assembly
open Midfall.Assumptions (r)

variable (S : Setting) (H : Hash) (I : GenInput)
  (A : Artifacts) (fmp : U256) (W : ExecEnv) (Pc : Precompiles) (call : Call)
  (C : Circuit (Fr r)) (τ : Fr r) (N : ℕ)

abbrev Inputs := Array (Fr r) × List (Msg (Fr r) S.G₁)

def decodes (d : Inputs S) : Prop :=
  call.calldata = calldataOf S.E.g1 d.2 (d.1.toList.map frWord) ∧
  d.2.map Msg.slot = schedule S.vk (Features.of I.render)

def consequence (d : Inputs S) : Prop :=
  d.1.size = I.ni ∧
  accumulatorOk S.E S.params S.vk I.config.accumulator d.1 ∧
  verifyVia (Gₜ := S.Gₜ) zeroSafePartials S.E H (Features.of I.render) S.params S.vk
    d.1 (msgsWire S.E d.2) = .ok () ∧
  ∀ ρ : Reps (P := S.pairing) τ N d.2,
    Midfall.Security.Outcome (Layers.ofLayers (gamePending (P := S.pairing)))
      S.E C (Features.of I.render) S.vk τ N d.1 d.2 ρ
      (Midfall.Security.Abstract.Abs.challenges H S.E (Features.of I.render) S.vk d.1 d.2)

theorem unique_decode (hf : S.Faithful I Pc)
    {a b : Inputs S} (h : decodes S I call a) (h' : decodes S I call b) : a = b := by
  have hE := envOk_of_faithful hf
  have he := calldataOf_inj_of_slots S.E.g1 hE.codec hE.small a.2 b.2 a.1 b.1
    (h.2.trans h'.2.symm) (h.1.symm.trans h'.1)
  exact Prod.ext he.2 he.1

def readRun : Prop :=
  ∃ fr head main payload,
    Text.readVerifier A.verifierSol = some fr ∧ Text.tokensOf head = fr.head ∧
    Text.tokensOf main = fr.main ∧ Text.readKey A.vkSol = some payload ∧
    W.extCodeOf (W.immutable vkImmutableWord) = 0xfe :: payload ∧
    (W.immutable vkImmutableWord).toNat % 2^160 ≠ 1 ∧
    ∃ V' st', Run (evmWithExternal (Midfall.Ir.mayFail Pc) ExternalCreates.none
          ExternalGas.any) (Shell.runtime fmp head main) (Shell.callState W H call) V' st' .halt ∧
          st'.halted = some (.ret, abiTrue)

theorem semantics (hg : Midfall.gen H I = .ok A) :
    readRun H A fmp W Pc call ↔ Linked A W ∧ Contract.AcceptsDespiteFailures A fmp W Pc H call := by
  obtain ⟨fr,hr,hu,hv⟩ := Midfall.Proofs.Text.Unique.gen_onlyTrees hg
  have hk := (Midfall.Proofs.Text.gen_printedText H I A hg).2
  constructor
  · rintro ⟨fr',head,main,payload,hr',hu',hv',hk',hcode,hl,ha⟩
    obtain rfl := Option.some.inj (hr'.symm.trans hr)
    obtain rfl := Option.some.inj (hk'.symm.trans hk)
    rw [(hu _).mp hu', (hv _).mp hv'] at ha
    exact ⟨⟨hcode,hl⟩,ha⟩
  · rintro ⟨hl,ha⟩
    exact ⟨fr,A.headGuard,A.main,A.payload,hr,(hu _).mpr rfl,(hv _).mpr rfl,hk,hl.code,hl.notOne,ha⟩


/-- The strengthened postcondition retains the accumulator check, the wire
    equality and the identity of the inputs to which the T3 alternatives apply. -/
def Bound : Prop :=
  call.value = 0 ∧ (∃! d, decodes S I call d) ∧
    ∀ d, decodes S I call d → consequence S H I C τ N d

/-- T7 with the cancellation event kept as an explicit alternative. -/
theorem t7_bound
    (hg : Midfall.gen H I = .ok A)
    (hf : S.Faithful I Pc)
    (ha : readRun H A fmp W Pc call)
    (hd : DeltaOf S.E C) (hs : SrsOf (P := S.pairing) τ S.params)
    (hk : KeyOf (P := S.pairing) C (Features.of I.render) τ N S.vk)
    (hn : I.ni ≤ C.n) (hn31 : I.ni < 2^31) :
    S.ZeroSafeAccPairingCancels H I call.calldata ∨ Bound S H I call C τ N := by
  by_cases ha3 : S.ZeroSafeAccPairingCancels H I call.calldata
  · exact Or.inl ha3
  right
  obtain ⟨hl,hrun⟩ := (semantics H I A fmp W Pc call hg).mp ha
  have hOrd := Midfall.Proofs.gen_failureMonotone H I A fmp W Pc call hg hl hrun
  have hv0 := ((Midfall.Proofs.gen_lowering H I A fmp W Pc call hg hl).mp hOrd).1
  have hE := envOk_of_faithful hf
  obtain ⟨π, inst, hi, hv, hr, hacc⟩ :=
    Midfall.Proofs.gen_soundDespiteFailuresZeroSafe S H I A fmp W Pc call hg hl hf ha3 hrun
  unfold repackVia at hr
  obtain ⟨ms, hread, hcd⟩ := Option.map_eq_some_iff.mp hr
  obtain ⟨hslots, hw⟩ := Midfall.Reference.Schedule.readMsgsVia_scheduled (Gₜ := S.Gₜ)
    hE.dummy hk.shape.pointSets hE.codec.compressedRoundtrip hread
  subst π
  have hx : decodes S I call (inst, ms) := ⟨hcd.symm, hslots⟩
  refine ⟨hv0, ⟨_, hx, fun _ hy => unique_decode S I Pc call hf hy hx⟩, ?_⟩
  intro d hy
  rw [unique_decode S I Pc call hf hy hx]
  refine ⟨hi, hacc, hv, ?_⟩
  intro ρ
  exact t3_headline (gamePending (P := S.pairing)) S.E H (Features.of I.render) S.params
    S.vk τ N C hE hd hs hk inst ms ρ (hi ▸ hn) (hi ▸ hn31) hslots hv

#print axioms unique_decode
#print axioms semantics
#print axioms t7_bound

end Midfall.RepairPlan.Calldata
