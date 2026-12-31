import Calldata
import Key
import Release

/-!
# The boundary to review

This conditional theorem uses one generated source pair, one setup and one
deployed image. The proof never obtains a Rust implementation theorem,
a trusted machine semantics or a security error estimate from a successful
compiler run. Each missing piece has a separate owner in the plan.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Midfall.RepairPlan.Composition
open YulSemantics YulSemantics.EVM
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Spec
open Midfall.Security Midfall.Assumptions
open Midfall.Ir (Precompiles)

variable {B : Release.Backend} {T : Release.Target} {I : GenInput} {A : Artifacts}
    {init : Release.Creation} {images : Release.Installed} {fmp : U256} {W : ExecEnv}
    {Pc : Precompiles} {H : Hash} {n : ℕ}

/-- The candidate T7 for a release, with setup, compilation, trace and
    execution premises. The same τ indexes the public power vector, G2 and
    the representations. For each actual run, keep A3 as a separate outcome. -/
theorem accepted_call (S : Setting)
    (e : Release.ReleaseEvidence B T I A init images fmp W Pc H)
    (hf : S.Faithful I Pc)
    (t : ℕ → ℕ → Fr r) (σ : ℕ × ℕ → ℕ × ℕ)
    (powers : Vector S.G₁ (n+1)) (digest : GenInput → Fr r) (τ : Fr r)
    (hu : powers = Groups.PowerSrs.tower S.pairing.g₁ τ n)
    (hs : SrsOf (P := S.pairing) τ S.params)
    (cert : Key.Evidence S I t σ powers digest)
    (gas : ℕ) (call : Call) (run : B.run T images W gas call (.returned abiTrue)) :
    S.vk.transcriptRepr = digest I ∧ call.value = 0 ∧
      (S.ZeroSafeAccPairingCancels H I call.calldata ∨
        Calldata.Bound S H I call (Key.skeleton I t σ) τ (n+1)) := by
  obtain ⟨hk, hdigest, hn, hshort⟩ := Key.certificate S I t σ powers digest τ hu cert
  have hread := (Calldata.semantics H I A fmp W Pc call e.generated).mpr
    ⟨Release.linked e, e.sourceRefinement gas call run⟩
  have hd : DeltaOf S.E (Key.skeleton I t σ) := hf.constants.delta
  exact ⟨hdigest, (Release.deployed_verdict e S hf gas call run).1,
    Calldata.t7_bound S H I A fmp W Pc call (Key.skeleton I t σ) τ (n+1)
      e.generated hf hread hd hs hk hn hshort⟩

#print axioms accepted_call
end Midfall.RepairPlan.Composition
