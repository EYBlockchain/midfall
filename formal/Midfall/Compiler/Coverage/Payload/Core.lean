import Midfall.Compiler.Coverage.Payload.Wire
import Midfall.Compiler.Coverage.Profile

/-! Compose the common checks for both modes from the native profile, exact placement and header. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Payload

open Vk

variable {n i j k : Nat} {a b : Bytes} {u v : G₁z} {s : G2fold} {xs : List Word256}

variable {key : Vk.Inputs} {pv : PlanView} {m : ConstraintSystemMeta}
  {gi : DeciderRequest.Model} {o : CertOut}

variable {x : Release.Pinned.Request} {q : DeciderRequest.Input} {t : Decider.Target}
  {c : Codegen.Target} {b₀ : Nat} {cs : Array Nat}

variable {cfg : VerifierMemoryLayoutConfig} {s₀ : Streams} {l : Vm.Plan}

structure Common (gi : DeciderRequest.Model) (o : CertOut) : Prop where
  env : EnvAgrees (P := pairingC) gi.E gi.vk (renderOf gi o).pv
    (renderOf gi o).params (renderOf gi o).sG2gen
  key : LoweringV3.PayloadAgrees (P := pairingC) (renderOf gi o)
  layout : layoutCheck (renderOf gi o) = true
  wire : WireFacts (renderOf gi o)
  size : callSize (renderOf gi o) < 2^36

theorem common (hg : Ground gi) (hi : Initial gi.vk gi.cfg.numInstances b₀ cs)
    (hn : Space gi.cfg.numInstances) (hk : k ≤ 2000) (hs : Shaped gi b₀ cs k cfg o)
    (hl : Pcs.Limited cfg.pcs) (hb : Flow.Built gi o)
    (hv : Vk.Shape (buildInputsOf gi (schedule gi.vk b₀ cs).metadata) o.out.plan.vk) :
    Common gi o := by
  have hc := call_limit hi hn hk hs
  have ha := Syntax.assembly hb
  refine ⟨environment hg hi hv ha.k ?_,agrees hg hv ?_,map_ok hs hl,transport hs hc,hc⟩
  · rw [ha.lagrange,hs.metadata]
    change (-((b₀ : Int) + 1)).natAbs = _
    omega
  · rw [hs.metadata]; rfl

theorem Common.check (h : Common x.input o) (hx : BaseAdvertised c x) :
    checkShared (P := pairingC) x.input o = true := by
  exact (checkShared_iff _ _).mpr ⟨hx.circuit.shape,hx.profile.2,h.env,h.key,h.layout,h.wire,h.size⟩

theorem base (hx : BaseAdvertised c x) (hi : Initial x.key x.instances b₀ cs)
    (hn : Space x.instances) (hs : Shaped x.input b₀ cs (Pcs.needed (schedule x.key b₀ cs)) cfg o)
    (hl : Pcs.Limited cfg.pcs) (hb : Flow.Built x.input o)
    (hv : Vk.Shape (buildInputsOf x.input (schedule x.key b₀ cs).metadata) o.out.plan.vk) :
    checkShared (P := pairingC) x.input o = true :=
  (common (pinned x) hi hn ((Pcs.needed_bound _).trans hi.fits.traces) hs hl hb hv).check hx

end Payload


#assert_axioms Payload.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.Common.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Payload.base [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
