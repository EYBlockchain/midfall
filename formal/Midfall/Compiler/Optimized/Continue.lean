import Midfall.Compiler.Optimized.AfterRows

/-! Transcript parsing for the optimized release. Invalid scalar
encodings reject before the numerator. A successful parse yields the
same concrete rows and live key used in the optimized proof. -/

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


open Solidity (Eligible startLocals after_parser)
variable {s₀ s : EvmState}

set_option maxHeartbeats 1000000 in
theorem Verified.continuation (v : Verified fuel gi opts a o fs gen)
    (laws : BackendLaws gi product gas) (he : Eligible (a.render gi) cd)
    (env : Parser.Env cd s) (key : Parser.Key a.out.out.plan s)
    (world : WorldEq s₀ s) (addr : U256) :
    Exact s₀ (At (scope (callsOf product) gas gi a.bundle.base addr) s₀ (startLocals addr) s
      (next gi a.bundle o.build gen.body)) (LeanAccepts (a.render gi) keccak256 cd) := by
  unfold Release.Artifact.render Release.Artifact.out at he ⊢
  unfold Release.Artifact.out at key
  let R := renderOf gi a.bundle.base.output
  let h := v.checked
  have hn : R.pv.numInstances = R.cfg.numInstances := h.source.load.layout.2.1
  have hd := Parser.fields_iff h.source.common.wire he laws.precompiles laws.codec.toG1CodecLaws
  have hcall := LoweringV3.callsOf_functional product
  unfold next
  rcases Parser.run (c := callsOf product) (gas := gas) h.source.entry hn he laws.precompiles
      laws.codec.toG1CodecLaws env addr (Solidity.tail gi a.bundle.base) h.parser.script with
    ⟨hw,W,t,ht,hs,hr,hon⟩ | ⟨hw,W,t,bs,ht,halt⟩
  · obtain ⟨ms,iw,inst,dec⟩ := hd.mp hw
    obtain ⟨x,w⟩ := Parser.recover h.toProtected laws.codec.headline dec
    have hk := h.parser.key key hs
    have saved := h.parser.saved h.source.common.key hn key h.middle.layout.1
      laws.codec.toG1CodecLaws w hs
    exact Exact.step _ hcall laws.functional ht (v.after_rows laws W hr hon addr
      (world.trans (after_parser hs)) w (env.next hs).calldata hk saved)
  · refine Rejects.exact _ (At.reject _ hcall laws.functional ht halt _) ?_
    rintro ⟨ms,iw,inst,dec,input,_⟩
    exact hw (hd.mpr ⟨ms,iw,inst,dec,input⟩)

#assert_axioms Verified.continuation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

