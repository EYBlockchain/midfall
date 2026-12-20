import Midfall.Compiler.Decider.Stages
import Midfall.Compiler.Compare.Run

/-! Native results after parsing. The accumulator branch never assumes separate success. -/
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
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}

abbrev Prepared (R : Render r G₁ G₂ Gₜ) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) G₁)) :=
  prepareMsgs (P := P) R.E keccak256 Features.solidity R.vk inst ms

theorem decoded_iff (hd : Decoded R cd ms iw inst) :
    LeanAcceptsAcc R keccak256 cd ↔
      ∃ d, Prepared R inst ms = .ok d ∧ accFinalCheck R keccak256 iw d = true := by
  constructor
  · rintro ⟨ms',iw',inst',ha,hi,ok⟩
    cases Option.some.inj (ha.symm.trans hd.1)
    cases Option.some.inj (hi.symm.trans hd.2)
    exact ok
  · exact fun ok => ⟨_,_,_,hd.1,hd.2,ok⟩

def finish : Except Fault (DualMSM (Fr r) G₁ G₂ Gₜ × Transcript) →
    Except Fault (DualMSM (Fr r) G₁ G₂ Gₜ) := fun act => do
  let (q,t) ← act
  t.assertEmpty
  pure q

theorem prep_eq (R : Render r G₁ G₂ Gₜ) (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)) :
    Prepared R inst ms = finish (Compare.start R inst ms) := by
  rw [Prepared,prepareMsgs,prepare,LoweringV3.prepareWith_eq_verifierPrepare]
  simp only [List.map_cons,List.map_nil,Array.toArray_toList]
  rfl

theorem prep_result (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃) :
    Prepared (renderOf gi b.base.output) inst ms =
      finish (Compare.resume gi t₂ (Middle.linearize gi x)) := by
  rw [prep_eq,Compare.run_eq h]

theorem linear_error (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (he : Middle.linearize gi x = .error e) :
    ¬ Raw gi b.base.output cd := by
  rw [Raw,decoded_iff hd,prep_result h,he]
  rintro ⟨_,h,_⟩
  contradiction

theorem pcs_error (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs) (he : Opening.native gi qs t₂ = .error e) :
    ¬ Raw gi b.base.output cd := by
  rw [Raw,decoded_iff hd,prep_result h,hl,Compare.resume,he]
  rintro ⟨_,h,_⟩
  contradiction

theorem prepared (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs) (hp : Opening.native gi qs t₂ = .ok (d,t₃)) :
    Prepared (renderOf gi b.base.output) inst ms = .ok d := by
  rw [prep_result h,hl,Compare.resume,hp,Except.mapError]
  simp only [finish,bind,Except.bind,h.complete,pure,Except.pure]

theorem raw_iff (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (hp : Prepared (renderOf gi b.base.output) inst ms = .ok d) :
    Raw gi b.base.output cd ↔ accFinalCheck (renderOf gi b.base.output) keccak256 iw d = true := by
  rw [Raw,decoded_iff hd,hp]
  simp

theorem malformed (ha : Carried gi b i)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (h : Accumulator.decoder (G₂ := G₂) (Gₜ := Gₜ) i gi.E.g1 iw = none) :
    ¬ Raw gi b.base.output cd := by
  rw [Raw,decoded_iff hd]
  rintro ⟨d,_,hyes⟩
  rw [← agrees,finalCheck,ha.encoding] at hyes
  change decodeAcc (p := r) (G₂ := G₂) (Gₜ := Gₜ)
    (toExec (Generator.AccumulatorEncoding.new i 7 56)) gi.E.g1 #[] iw = none at h
  simp only [h] at hyes
  contradiction

#assert_axioms decoded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms prep_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms linear_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms pcs_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
