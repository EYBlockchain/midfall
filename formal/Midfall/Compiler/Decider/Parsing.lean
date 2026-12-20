import Midfall.Compiler.Decider.Join
import Midfall.Compiler.Decider.Read
import Midfall.Compiler.Continue

/-! Connect decoding, Fiat–Shamir, algebra and the opening decision. -/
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
open Midfall.CheckedGenerator.Parser (Env Same applyAll expected)
variable {addr : U256} {qe : Option U256}

def words (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (cd : Bytes) : Array Word256 :=
  Accumulator.rawWords b.base.output.out.plan gi.cfg.numInstances cd

def parsing (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) : Body :=
  (renderOf gi b.base.output).slice .transcriptParser ++ afterRows gi b z

theorem Engine.readFacts (h : Engine fuel gi target b z) : Parser.ReadFacts gi b :=
  ⟨h.input.shape.wf,h.input.shape.instShape.1,h.wire,h.schedule,h.suitable⟩

theorem decoded_rows (h : Engine fuel gi target b z) (st : Stages fuel gi b)
    (net : Network product c gas) (hf : Routines gi b (top (callsOf product) gas whole))
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (env : Env cd s) (key : Parser.Key b.base.output.out.plan s)
    (held : Held gi b (words gi b cd) s) (world : WorldEq s₀ s)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (hs : Same s t (applyAll cd s.memory
      (expected gi.vk b.base.output.out.plan (viewOf gi b.base))))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (avail : Available b z (top c gas whole) V t) :
    Exact s₀ (At (top c gas whole) s₀ V t (afterRows gi b z)) (Raw gi b.base.output cd) := by
  let R := renderOf gi b.base.output
  obtain ⟨x,w⟩ := Parser.recover_from h.readFacts hc.headline hd
  have hn : R.pv.numInstances = R.cfg.numInstances := h.positions.2.1
  have hk := st.parser.key key hs
  have saved := st.parser.saved h.key hn key st.middle.layout.1 hc.toG1CodecLaws w hs
  have h3 := w.truncation
  rw [st.parser.bits] at h3
  obtain ⟨hm,hp⟩ := Middle.saved saved hk (env.next hs).calldata h3 st.parser.fits.1
  have hi := Parser.inst_read hd (env.next hs).calldata
  have kept : Held gi b iw t := by
    rw [show iw = words gi b cd from Accumulator.decoded hd.1]
    exact held.after fun _ car => Accumulator.Carry.parser car.parser hs
  obtain ⟨_,_,_,reads⟩ := w.native
  exact after_rows h st net hf hc.toG1CodecLaws he hd reads hi hm hp kept
    (env.next hs).hash hr hon avail (world.trans (Solidity.after_parser hs))

theorem parse (h : Engine fuel gi target b z) (st : Stages fuel gi b)
    (net : Network product c gas) (hf : Routines gi b (top (callsOf product) gas whole))
    (hc : LoweringV3.G1CodecLawsV3 gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (ok : readCheck fuel (renderOf gi b.base.output) = true)
    (env : Env cd s) (key : Parser.Key b.base.output.out.plan s)
    (eligible : Solidity.Eligible (renderOf gi b.base.output) cd)
    (held : Held gi b (words gi b cd) s) (world : WorldEq s₀ s)
    (avail : Available b z (top c gas whole) (locals addr qe) s) :
    Exact s₀ (At (top c gas whole) s₀ (entered (renderOf gi b.base.output) addr qe)
      s (parsing gi b z)) (Raw gi b.base.output cd) := by
  have hd := Parser.fields_iff h.wire eligible he hc.toG1CodecLaws
  rcases read_run ok hf.parser h.positions.2.1 eligible he hc.toG1CodecLaws env addr qe with
    ⟨fields,V,t,run,hs,hr,hon,hv⟩ | ⟨fields,W,t,bs,run,halt⟩
  · obtain ⟨ms,iw,inst,decoded⟩ := hd.mp fields
    exact Exact.step _ net.calls net.gasFn (net.run run)
      (decoded_rows (c := c) (V := V) h st net hf hc he env key held world decoded hs hr hon
        (avail.next hs.env hv))
  · refine Solidity.Rejects.exact _ (At.reject _ net.calls net.gasFn (net.run run) halt _) ?_
    rintro ⟨ms,iw,inst,hraw,hi,_⟩
    exact fields (hd.mpr ⟨ms,iw,inst,hraw,hi⟩)

#assert_axioms Engine.readFacts [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms parse [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
