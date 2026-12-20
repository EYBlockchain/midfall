import Midfall.Compiler.Decider.Suffix
import Midfall.Compiler.Evaluator.Calls

/-! Conservative extension of precompile semantics for the pinned evaluator. -/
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
open Solidity (At Exact top)
open Midfall.Yul.Bridge (WorldEq Obs)
variable {s₀ w before : EvmState} {product : PairingProduct} {whole body : Body}

/-- The external dialect agrees on every precompile response. This allows
a proof about the ordinary precompile semantics to be used inside main. -/
structure Network (product : PairingProduct) (c : ExternalCalls) (gas : ExternalGas) : Prop where
  extendsCalls : ∀ req st resp, (callsOf product).Call req st resp → c.Call req st resp
  calls : c.Functional
  gasFn : gas.Functional

theorem Network.base (product : PairingProduct) (hg : gas.Functional) :
    Network product (callsOf product) gas :=
  ⟨fun _ _ _ h => h,callsOf_functional product,hg⟩

theorem Network.run (h : Network product c gas)
    {W : VEnv (Dialect (callsOf product) gas)} {outcome : YulSemantics.Outcome}
    (hr : ExecStmts (Dialect (callsOf product) gas) (top (callsOf product) gas whole)
      V s body W t outcome) :
    ExecStmts (Dialect c gas) (top c gas whole) V s body W t outcome :=
  Evaluator.open_mono h.extendsCalls hr

theorem Network.exact_at (h : Network product c gas) {A : Prop}
    (ha : Exact s₀ (At (top (callsOf product) gas whole) s₀ V s body) A) :
    Exact s₀ (At (top c gas whole) s₀ V s body) A := by
  obtain ⟨obs,hu,hresult⟩ := ha
  obtain ⟨W,t,hstep,hstate⟩ := (hu obs).mpr rfl
  have ht := h.run (V := V) hstep
  refine ⟨obs,?_,hresult⟩
  intro o
  constructor
  · rintro ⟨W',t',hstep',hstate'⟩
    obtain ⟨_,rfl,ho⟩ := ExecStmts.det (Bridge.dialect_deterministic h.calls h.gasFn) hstep' ht
    cases obs
    cases o
    congr
    exact hstate'.trans hstate.symm
  · rintro rfl
    exact ⟨_,_,ht,hstate⟩

/-- The concrete function environment used before, around and after the
selected arithmetic code. All lookup obligations are checked against the
same parsed main block. -/
structure Routines (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (f : FunEnv (Dialect c gas)) : Prop where
  parser : Parser.Routines (viewOf gi b.base).memory.transcriptMptr f
  carried : ∀ i, Carried gi b i → Accumulator.HasHelpers f b.base.output.out.plan i
  weights : Weights.Batch.HasBatch f
  inverse : Opening.HasInverse f (Opening.scratch b.base.output.out.plan)
  final : Final.Routines (Final.layout b.base.output.out.plan) f

omit [DecidableEq G₂] in
theorem Available.next {W : VEnv (Dialect c gas)}
    (h : Available b z f V s) (he : t.env = s.env)
    (hv : W.get "quotientEvaluator" = V.get "quotientEvaluator") :
    Available b z f W t := by
  cases z with
  | literal | optimized => exact h
  | pinned ext pin src =>
    obtain ⟨world,lyt,addr,hb,hp,hg,hl⟩ := h
    exact ⟨world,lyt,addr,hb,he.symm ▸ hp,hg,hv.trans hl⟩

#assert_axioms Network.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Network.exact_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Available.next [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
