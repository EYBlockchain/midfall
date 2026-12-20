import Midfall.Compiler.Middle.Interface

/-! Factor the actual Lean verifier at precisely its two quotient calls.
An inverse error stops before collecting any queries. A successful
calculation leaves the original query collector intact. -/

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

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


variable {es : Direct.Terms r} {e : Fault}

abbrev linearize (gi : GenInput r G₁ G₂ Gₜ) (x : SnapXcript r G₁) :=
  Verifier.linearize gi.E.delta gi.vk x.trace.adviceCommitments #[#[1]]
    x.trace.y x.trace.beta x.trace.gamma x.trace.theta x.trace.trashChallenge
    x.trace.challenges x.alg

abbrev collect (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (x : SnapXcript r G₁) (es : Direct.Terms r) :=
  Verifier.collectQueries x.alg.nbCommitted gi.vk x.alg.x #[#[1]] x.trace.adviceCommitments
    x.alg.instanceEvals x.alg.adviceEvals x.alg.permutationsEvaluated x.alg.lookupsEvaluated
    x.alg.trashcansEvaluated x.alg.fixedEvals x.alg.permutationsCommon (b.query gi x.alg x.trace.y es)

theorem linearize_error
    (he : Weights.identities gi.E.delta gi.vk x.trace x.alg = .error e) :
    linearize gi x = .error e := by
  unfold Weights.identities at he
  unfold linearize Verifier.linearize
  dsimp only
  rw [he]
  rfl

theorem linearize_ok
    (he : Weights.identities gi.E.delta gi.vk x.trace x.alg = .ok es)
    (hq : computeLinearizationCommitment es gi.vk x.alg.x x.trace.y x.alg.xn x.alg.splittingFactor
      x.alg.quotientLimbComs = .ok (b.query gi x.alg x.trace.y es)) :
    linearize gi x = collect gi b x es := by
  unfold Weights.identities at he
  unfold linearize Verifier.linearize
  dsimp only
  rw [he]
  simp only [bind,Except.bind,hq]

#assert_axioms linearize_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms linearize_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

