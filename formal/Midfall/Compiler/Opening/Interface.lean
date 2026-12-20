import Midfall.Compiler.Middle.Native

/-!
The cut after scalar linearization and before final pairing. The
original query collector succeeds. Native multipoint preparation either
yields the exact two points now in memory or fails and the target
reverts. The successful path also pins the post-read transcript.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)
open Midfall.LoweringV2
open Midfall.Lowering.Stage
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (ExecStmts FunEnv VEnv)
open Solidity (Bundle)

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]

abbrev native (gi : GenInput r G G₂ Gₜ) (qs : Array (Query G)) (t₂ : Transcript) :=
  ((Pcs.kzg (P := P) gi.E.g1 gi.E.field Features.solidity
    gi.E.fewerPointSetsRuntime).multiPrepare qs).run t₂

def ResultOf (product : PairingProduct) (gas : ExternalGas)
    (gi : GenInput r G G₂ Gₜ) (b : Bundle) (x : SnapXcript r G) (es : Direct.Terms r)
    (t₂ t₃ : Transcript) (f : FunEnv (Dialect (callsOf product) gas))
    (V : VEnv (Dialect (callsOf product) gas)) (s : EvmState) : Prop :=
  ∃ qs, Middle.collect gi b x es = .ok qs ∧
    ((∃ d t, native gi qs t₂ = .ok (d,t₃) ∧
      ExecStmts (Dialect (callsOf product) gas) f V s ((renderOf gi b.base.output).slice .pcs)
        V t .normal ∧ Paired gi.E.g1 b.base.output.out.plan d.left.eval d.right.eval s t) ∨
    (∃ e W t bs, native gi qs t₂ = .error e ∧
      ExecStmts (Dialect (callsOf product) gas) f V s ((renderOf gi b.base.output).slice .pcs)
        W t .halt ∧ t.halted = some (.revert,bs)))

end Midfall.CheckedGenerator.Opening
