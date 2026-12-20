import Midfall.Compiler.Compare.Wire

/-! Replay the native parser and algebra reads, then exactly preserve
the verifier's exceptional cases. In particular a PCS error becomes an
opening error and a panic retains its original site. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compare

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Solidity (Bundle Stamped Protected viewOf Mode At Exact Rejects scope)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


variable {iw : Array Word256} {d : DualMSM FrR G₁ G₂ Gₜ} {qs : Array (VerifierQuery FrR G₁)}
    {e : Fault} {es : Direct.Terms r}


theorem next_read {α β : Type} {m : TranscriptM α} {a : α} {u v : Transcript}
    (h : m.run u = .ok (a,v)) (k : α → TranscriptM β) : (m >>= k).run u = (k a).run v := by
  rw [StateT.run_bind,h]
  rfl

def openingError : Fault → Fault
  | .panic site => .panic site
  | .error _ => .error Error.opening

def resume (gi : GenInput r G₁ G₂ Gₜ) (t₂ : Transcript) :
    Except Fault (Array (VerifierQuery FrR G₁)) → Except Fault (DualMSM FrR G₁ G₂ Gₜ × Transcript)
  | .error f => .error f
  | .ok queries => (Opening.native gi queries t₂).mapError openingError

theorem run_eq (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃) :
    start (renderOf gi b.base.output) inst ms = resume gi t₂ (Middle.linearize gi x) := by
  rw [start, Verifier.prepare, next_read h.parse]
  unfold Verifier.verifyAlgebraicConstraints
  dsimp only
  have hsol : Features.solidity.committedInstances = true := rfl
  have hne : (#[#[1]] : Array (Array G₁)).isEmpty = false := rfl
  simp only [hsol, ite_true, hne, Bool.false_eq_true, ite_false]
  erw [next_read h.algebra]
  have he : Verifier.linearize (renderOf gi b.base.output).E.delta (renderOf gi b.base.output).vk
      x.trace.adviceCommitments #[#[1]] x.trace.y x.trace.beta x.trace.gamma x.trace.theta
      x.trace.trashChallenge x.trace.challenges x.alg = Middle.linearize gi x := rfl
  rw [he]
  cases hlin : Middle.linearize gi x with
  | error f =>
    rfl
  | ok q =>
    rw [next_read (m := StateT.lift (.ok q : Except Fault (Array (VerifierQuery FrR G₁))))
      (a := q) (u := t₂) (v := t₂) rfl, next_read (LoweringV3.StateT_get_run t₂),resume]
    have hu : ((Pcs.kzg (P := P) (renderOf gi b.base.output).E.g1 (renderOf gi b.base.output).E.field
        Features.solidity (renderOf gi b.base.output).E.fewerPointSetsRuntime).multiPrepare q).run t₂ =
      Opening.native gi q t₂ := rfl
    rw [hu]
    cases hm : Opening.native gi q t₂ with
    | error e => cases e <;> rfl
    | ok pair => cases pair; rfl

#assert_axioms run_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

