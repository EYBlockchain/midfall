import Midfall.Compiler.Middle.Execution
import Midfall.Compiler.Observation

/-! A cut through the parsed assembly for arbitrary continuations.
The error branch halts with one reverting observation and the success
branch preserves the complete opening interface. -/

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

open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (ExecStmts FunEnv VEnv)
open Vm.Execution (vkBase ySlot)
open Weights (TranscriptMemory memory outVars)
open Solidity (scope)
open Direct.Structured (inverseFault)

variable {s u t : EvmState} {gas : ExternalGas} {product : PairingProduct}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}


open Solidity (At Rejects)

theorem cut [DecidableEq G₂] (cert : Stamped gi m b) (hc : Checked gi b)
    (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hd : Parser.Dimensions gi.vk (renderOf gi b.base.output).nSets x)
    (hn : inst.size = (viewOf gi b.base).numInstances)
    (hi : Weights.Instances s ((viewOf gi b.base).proofLayout.proofEnd+32) inst.toList)
    (hm : TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : ParserLive gi.E.g1 b.base.output.out.plan x s)
    (hg : gas.Functional) (s₀ : EvmState) (q : Source.Body) :
    let f := scope (callsOf product) gas gi b.base addr
    match Weights.identities gi.E.delta gi.vk x.trace x.alg with
    | .error e => e = inverseFault ∧ linearize gi x = .error e ∧
      Rejects s₀ (At f s₀ V s (body gi b ++ q))
    | .ok es =>
      computeLinearizationCommitment es gi.vk x.alg.x x.trace.y x.alg.xn x.alg.splittingFactor
        x.alg.quotientLimbComs = .ok (b.query gi x.alg x.trace.y es) ∧
      linearize gi x = collect gi b x es ∧
      ∃ u t, Delivered gi b x es s u t ∧ ∀ obs,
        At f s₀ V s (body gi b ++ q) obs ↔ At f s₀ (outVars V) t q obs := by
  have he := execute cert hc addr V hr hon reads hd hn hi hm hp
  have hf := LoweringV3.callsOf_functional product
  cases hi' : Weights.identities gi.E.delta gi.vk x.trace x.alg with
  | error e =>
    rw [hi'] at he
    obtain ⟨herr,hlin,t,ht,hh⟩ := he
    exact ⟨herr,hlin,_,Solidity.revert_no t s₀ hh,fun _ => At.done s hf hg ht⟩
  | ok es =>
    rw [hi'] at he
    obtain ⟨hcommit,hlin,u,t,ht,hout⟩ := he
    exact ⟨hcommit,hlin,u,t,hout,fun _ => At.step s hf hg ht⟩

theorem rest_eq [DecidableEq G₂] (cert : Stamped gi m b) :
    let R := renderOf gi b.base.output
    rest gi b = R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn) := by
  obtain ⟨v,hv⟩ := cert.source.source
  exact (Solidity.post_parts hv 0).trans (List.append_assoc ..)

theorem program_eq [DecidableEq G₂] (cert : Stamped gi m b) :
    let R := renderOf gi b.base.output
    b.next gi = R.slice .transcriptParser ++ (body gi b ++
      (R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn))) := by
  rw [next_eq,rest_eq cert]

theorem kept_locals (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1) :
    VEnv.get (D := Dialect (callsOf product) gas) (outVars V) "r" = some (word r) ∧
    VEnv.get (D := Dialect (callsOf product) gas) (outVars V) "success" = some 1 := ⟨hr,hon⟩

#assert_axioms rest_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms program_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

