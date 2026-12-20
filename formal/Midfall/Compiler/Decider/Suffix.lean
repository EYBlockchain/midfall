import Midfall.Compiler.Decider.Finish
import Midfall.Compiler.Admission
import Midfall.Compiler.Opening.Execute
import Midfall.Compiler.Middle.Delivered

/-! The opening and decision suffix, including PCS rejection. -/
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
variable {gas : ExternalGas} {s t : EvmState}
  {product : PairingProduct}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}
open Midfall.Yul.Bridge (WorldEq)
open Solidity (At Exact)
variable {s₀ w before : EvmState}

def suffix (R : Render r G₁ G₂ Gₜ) := R.slice .pcs ++ ending R

/-- The second symbolic execution of PCS certifies that the digest and
the carried points survive on every successful path. Failed PCS executions
are matched to a native preparation error. -/
theorem after_linear
    (facts : Fits gi b.base) (st : Stages fuel gi b)
    (hf : Final.Routines (Final.layout b.base.output.out.plan) f)
    (hi : Opening.HasInverse f (Opening.scratch b.base.output.out.plan))
    (hc : G1CodecLaws gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hn : inst.size < 2^31)
    (hl : Middle.linearize gi x = Middle.collect gi b x es)
    (output : Middle.Delivered gi b x es before w s)
    (hk : Held gi b iw s) (hh : Batch.useHash s)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (world : WorldEq s₀ s) (hg : gas.Functional) :
    Exact s₀ (At f s₀ V s (suffix (renderOf gi b.base.output))) (Raw gi b.base.output cd) := by
  have pcs := Opening.execute_pcs st.opening hc he st.parser.bits hn reads output.live hi hr hon
  obtain ⟨qs,hqs,success|failure⟩ := pcs
  · obtain ⟨d,t,hp,run,pair⟩ := success
    have hprep := prepared reads (hl.trans hqs) hp
    have keep : Held gi b iw t := hk.after fun _ car =>
      Accumulator.Carry.pcs car.pcs st.opening hc he hg hn reads output.live hi hr hon run
    have hh' : Batch.useHash t := by rw [Batch.useHash,pair.env]; exact hh
    exact Exact.step _ (callsOf_functional product) hg run
      (last_exact facts st.last hf hc he hd hprep keep pair output.key hh' hr hon world hg)
  · obtain ⟨e,W,t,bs,off,run,halt⟩ := failure
    exact (At.reject _ (callsOf_functional product) hg run halt _).exact _
      (pcs_error hd reads (hl.trans hqs) off)

#assert_axioms after_linear [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
