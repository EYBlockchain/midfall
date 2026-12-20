import Midfall.Compiler.Coverage.Legacy.Recover
import Midfall.Compiler.Coverage.ReceiptPreview
import Midfall.Compiler.Coverage.External.Independence

/-! Changing a legal evaluator pin preserves generation and changes precisely two verifier fields. -/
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

namespace Legacy

open Midfall.Generator.PlanNew
open Midfall.Generator.QuotientFold
open Solidity (Artifact Bundle)
open Payload (Realized Sites Ground)
open Pcs (needed)
variable {b k : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {B : Bundle} {l : Vm.Plan} {w : Halo2VerifyingKey} {o : CertOut}
  {ext : QuotientExternal} {pin : Evaluator.Pin} {a : PlannedQuotient}
  {m : Model} {z : Flow.Site} {s₀ : Streams}
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192


open Preview (flags setPin)
variable {other : Evaluator.Pin}

def attach (m : Model) (pin : Evaluator.Pin) : Model :=
  {m with expectedQuotientLen := some pin.1, expectedQuotientCodehash := some pin.2}

def changePin (o : CertOut) (pin : Evaluator.Pin) : CertOut :=
  {o with out := {o.out with model := attach o.out.model pin}}

theorem erase : Decider.unpinned (changePin o pin) = Decider.unpinned o := rfl

private theorem keep {A C : Type} {u : Except Fault A} {f g : A → Except Fault C}
    {x y : C} (h : (u >>= f) = .ok x)
    (hk : ∀ z, f z = .ok x → g z = .ok y) : (u >>= g) = .ok y := by
  obtain ⟨v,hv,he⟩ := Runs.bind.mp h
  exact Runs.bind.mpr ⟨v,hv,hk v he⟩

theorem attached {f : RenderFlags} {blocks : Vm.Plan → Bool → QuotientComputationBlocks}
    {params : ArtifactBuildInputs}
    (h : generateVerifierFromPlan blocks params (flags f other) l = .ok m) :
    generateVerifierFromPlan blocks params (flags f pin) l = .ok (attach m pin) := by
  unfold generateVerifierFromPlan flags at h ⊢
  dsimp only at h ⊢
  refine keep h (fun d hd => ?_)
  refine keep hd (fun r hr => ?_)
  refine keep hr (fun p hp => ?_)
  refine keep hp (fun u hu => ?_)
  refine keep hu (fun a ha => ?_)
  refine keep ha (fun s hs => ?_)
  refine keep hs (fun b hb => ?_)
  cases hb
  rfl

theorem unchanged (m : Model) (pin : Evaluator.Pin) :
    Halo2Verifier.validateLayout (attach m pin) = Halo2Verifier.validateLayout m := by
  kernel_rfl

theorem render {v : GenOut} {f : RenderFlags} {params : ArtifactBuildInputs}
    (h : generateAll Features.solidity gi.E.delta gi.vk gi.cfg w params (flags f other) = .ok v) :
    generateAll Features.solidity gi.E.delta gi.vk gi.cfg w params (flags f pin) =
      .ok {v with model := attach v.model pin} := by
  unfold generateAll at h ⊢
  refine keep h (fun m hm => ?_)
  refine keep hm (fun plan hl => ?_)
  refine keep hl (fun blocks hb => ?_)
  obtain ⟨v₀,hv,he⟩ := Runs.bind.mp hb
  refine Runs.bind.mpr ⟨_,attached hv,?_⟩
  rw [unchanged]
  split at he
  · cases he; rfl
  · cases he

theorem generated (h : Generates (P := pairingC) (setPin gi other) o) :
    Generates (P := pairingC) (setPin gi pin) (changePin o pin) := by
  unfold Generates Generator.Certified.generate at h ⊢
  refine keep h (fun m hm => ?_)
  refine keep hm (fun w hw => ?_)
  refine keep hw (fun fp hp => ?_)
  obtain ⟨out,ho,he⟩ := Runs.bind.mp hp
  refine Runs.bind.mpr ⟨_,render (gi := gi) (f := gi.flags) (other := other) ho,?_⟩
  cases he
  rfl

theorem reprobe (hd : q.Denotes (.external pin) gi)
    (h : Generates (P := pairingC) (Decider.probeInput gi) o) :
    Generates (P := pairingC) gi (changePin o pin) := by
  have hh := generated (gi := gi) (other := (1,1)) (pin := pin) h
  have he := (Preview.same_input hd hd).1
  rw [← he] at hh
  exact hh

end Legacy


#assert_axioms Legacy.erase [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.attached [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.unchanged [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.render [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Legacy.reprobe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
