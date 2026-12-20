import Midfall.Compiler.Middle.Ready

/-! Execution of the closed weight, inverse guard, quotient and
linearization region of both emitted programs, including native error
propagation and actual EVM rollback. -/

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


def body (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Source.Body :=
  let R := renderOf gi b.base.output
  Weights.closed R.consts R.pv ++ b.quotientBlock gi

def rest (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Source.Body :=
  Solidity.closed b.base (Solidity.remainder (viewOf gi b.base))

theorem next_eq (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) :
    b.next gi = (renderOf gi b.base.output).slice .transcriptParser ++
      (body gi b ++ rest gi b) := by
  simp only [Bundle.next,Solidity.arithmetic,body,rest,Bundle.quotientBlock,Bundle.numeratorBlock,
    Solidity.linearPart,viewOf,List.append_assoc]

def Done (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (x : SnapXcript r G₁) (s : EvmState)
    (f : FunEnv (Dialect (callsOf product) gas)) (V : VEnv (Dialect (callsOf product) gas)) :
    Except Fault (Direct.Terms r) → Prop
  | .error e => e = inverseFault ∧ linearize gi x = .error e ∧
      ∃ t, ExecStmts (Dialect (callsOf product) gas) f V s (body gi b) (outVars V) t .halt ∧
        t.halted = some (.revert, [])
  | .ok es =>
      computeLinearizationCommitment es gi.vk x.alg.x x.trace.y x.alg.xn x.alg.splittingFactor
        x.alg.quotientLimbComs = .ok (b.query gi x.alg x.trace.y es) ∧
      linearize gi x = collect gi b x es ∧
      ∃ u t, Weights.Run f V s (body gi b) (outVars V) t ∧ Delivered gi b x es s u t

theorem execute [DecidableEq G₂] (cert : Stamped gi m b) (hc : Checked gi b)
    (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hd : Parser.Dimensions gi.vk (renderOf gi b.base.output).nSets x)
    (hn : inst.size = (viewOf gi b.base).numInstances)
    (hi : Weights.Instances s ((viewOf gi b.base).proofLayout.proofEnd+32) inst.toList)
    (hm : TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : ParserLive gi.E.g1 b.base.output.out.plan x s) :
    Done gi b x s (scope (callsOf product) gas gi b.base addr) V
      (Weights.identities gi.E.delta gi.vk x.trace x.alg) := by
  obtain ⟨u,hw,ha⟩ := prepare cert hc addr V hr hon reads hn hi hm hp
  have hq := Solidity.quotient_correct (c := callsOf product) (g := gas) u cert.toProtected
    cert.slots ha.live ha.weights addr (outVars V) hr ha.source ha.xval
  rw [ha.native] at hq
  cases he : Weights.identities gi.E.delta gi.vk x.trace x.alg with
  | error e =>
    rw [he] at hq
    obtain ⟨hf,t,ht,hh⟩ := hq
    exact ⟨hf,linearize_error he,t,Sequence.append hw ht,hh⟩
  | ok es =>
    rw [he,Solidity.QuotientDone,ha.y] at hq
    obtain ⟨hcommit,t,ht,hs⟩ := hq
    exact ⟨hcommit,linearize_ok he hcommit,u,t,Sequence.append hw ht,
      deliver cert hc reads hd hm hp ha.frame hs⟩

#assert_axioms next_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

