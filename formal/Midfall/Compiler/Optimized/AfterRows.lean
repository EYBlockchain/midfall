import Midfall.Compiler.Optimized.Numerator

/-! Plug the optimized numerator into the actual parser-to-pairing path.
The common weight, linearization, opening and final pairing executions
run directly on the state delivered by the optimized code. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Midfall.Yul.Bridge (Obs WorldEq)
open Solidity (Bundle Released scope viewOf At Exact Rejects fresh)
open Release (Artifact BackendLaws)
open Direct (Build heap word)
open Direct.Structured (guardText guardBody)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {fuel : Nat} {b : Bundle} {a : Artifact}
  {o : Direct.Product} {fs : Block} {d : Build} {gen : Emit.Generated} {opts : Options}
  {product : PairingProduct} {gas : ExternalGas} {cd : Bytes}

open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open Weights (outVars memory)
variable {s₀ s t : EvmState} {x : SnapXcript r G₁} {ms : List (Msg FrR G₁)}
  {inst : Array FrR} {iw : Array Word256}

set_option maxHeartbeats 900000 in
theorem Verified.after_rows (v : Verified fuel gi opts a o fs gen) (laws : BackendLaws gi product gas)
    (V : VEnv (Dialect (callsOf product) gas)) (hr : V.get "r" = some (word r))
    (hon : V.get "success" = some 1) (addr : U256) (world : WorldEq s₀ s)
    (w : Parser.Witness (a.render gi) cd ms iw inst x)
    (calldata : s.env.calldata = cd.data.toList)
    (key : bytesAt s (pn a.out.out.plan.memory.vkMptr) a.out.out.plan.vk.len =
      a.out.out.plan.vk.bytes)
    (saved : Parser.Saved gi.E.g1 cd s.memory (Middle.rows gi.vk a.out.out.plan x)) :
    Exact s₀ (At (scope (callsOf product) gas gi a.bundle.base addr) s₀ V s
      (middle gi a.bundle o.build gen.body ++ Middle.rest gi a.bundle))
      (LeanAccepts (a.render gi) keccak256 cd) := by
  unfold Release.Artifact.render Release.Artifact.out at w ⊢
  unfold Release.Artifact.out at key saved
  have h := v.checked
  have hc := LoweringV3.callsOf_functional product
  have hg := laws.functional
  obtain ⟨t₁,t₂,t₃,reads⟩ := w.native
  have h3 := w.truncation
  rw [h.parser.bits] at h3
  obtain ⟨hm,hp⟩ := Middle.saved saved key calldata h3 h.parser.fits.1
  have hi := Parser.inst_read w.decoded calldata
  have hn := Compare.instance_size h.toStamped w.decoded
  have hsize := hn.trans_lt h.middle.weights.fits.size
  have shape := h.source.common.shape
  have dims := reads.dimensions shape.wf shape.instShape.1 h.suitable.2.1 hsize
  obtain ⟨u,hw,ha⟩ := Middle.prepare h.toStamped h.middle addr V hr hon reads hn hi hm hp
  let f := scope (callsOf product) gas gi a.bundle.base addr
  have hv := Middle.kept_locals hr hon
  have hnumer := v.numerator ha.live ha.weights f (outVars V)
  rw [ha.native] at hnumer
  rw [middle,List.append_assoc,List.append_assoc]
  refine Exact.step s hc hg hw ?_
  cases he : Weights.identities gi.E.delta gi.vk x.trace x.alg with
  | error e =>
    rw [he] at hnumer
    obtain ⟨_,t,ht,hh⟩ := hnumer
    exact (At.reject u hc hg ht hh _).exact _
      (Compare.linear_error w.decoded reads (Middle.linearize_error he))
  | ok es =>
    rw [he] at hnumer
    obtain ⟨mid,ht,result⟩ := hnumer
    obtain ⟨_,t,_,_,hl,del⟩ := Solidity.linear_correct h.source addr ha.source f (outVars V)
      mid hv.1 ((result.frame _ h.slots.1.1).trans ha.xval)
    have q := Solidity.combine u result del h.slots
    rw [ha.y] at q
    have output := Middle.deliver h.toStamped h.middle reads dims hm hp ha.frame q
    have hcommit := h.toProtected.query ha.weights (ha.native.trans he) x.alg x.trace.y
    have hlinear := Middle.linearize_ok he hcommit
    have pcs := Opening.execute_pcs h.opening laws.codec.toG1CodecLaws laws.precompiles
      h.parser.bits hsize reads output.live (Compare.has_inverse h.toStamped addr h.scratch)
      hv.1 hv.2
    rw [Middle.rest_eq h.toStamped]
    exact Exact.step u hc hg ht (Exact.step mid hc hg hl
      (Compare.suffix_exact h.toStamped h.final laws.precompiles world hg hv.2 w.decoded
        reads hlinear output pcs))

#assert_axioms Verified.after_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

