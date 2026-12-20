import Midfall.Compiler.Accumulator.Key
import Midfall.Compiler.Observation
import Midfall.Compiler.Transcript.Saved
import Midfall.Compiler.Decider.Native

/-! The two assembly prefixes share a world state. The Solidity shell
installs one or two immutable bindings between blocks. The same interface
covers the embedded quotient and the separately deployed evaluator. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV2
open Midfall.LoweringV3 (pfxTail)
open Midfall.LoweringW (LeanAcceptsAcc)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open YulSemantics (Step EvalExpr FunEnv VEnv ExecStmt ExecStmts Stmt Outcome)
open YulSemantics.EVM
open Direct (word)
open Solidity (Deployed copied HasFail reject matchesSize Eligible)
open Accumulator (KeyFacts keyBlock matchesKey)
open Source (Table Body)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {helpers : Body} {s t : EvmState} {addr : U256} {qe : Option U256} {cd : Bytes}

def abi (R : Render r G₁ G₂ Gₜ) : Body :=
  [.cond (pfxAbiCondNum R.pv.proofLayout.proofEnd) (pfxRevertBody 0x1b99e37c)]

def memoryGuard (R : Render r G₁ G₂ Gₜ) : Body :=
  [.cond (pfxMemCondNum R.pv.memory.transcriptMptr) (pfxRevertBody 0xc9888d23)]

def preload (R : Render r G₁ G₂ Gₜ) (helpers : Body) : Body :=
  memoryGuard R ++ helpers ++ pfxTail ++ PointCheck.body R.pv ++ keyBlock R

def definitions (helpers : Body) : Bool :=
  helpers.all fun stmt => match stmt with
    | .funDef _ _ _ _ => true
    | _ => false

def locals (addr : U256) (evaluator : Option U256) : List (String × U256) :=
  match evaluator with
  | none => [("vk",addr)]
  | some q => [("quotientEvaluator",q),("vk",addr)]

def live (addr : U256) (evaluator : Option U256) : List (String × U256) :=
  [("success",1),("r",word r)] ++ locals addr evaluator

def Stopped (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (s : EvmState) (body : Body) : Prop :=
  ∃ W t bs, ExecStmts (Dialect c gas) f V s body W t .halt ∧ t.halted = some (.revert,bs)

structure Loaded (R : Render r G₁ G₂ Gₜ) (cd : Bytes) (s t : EvmState) : Prop
    extends Opening.Frame s t where
  calldata : t.env.calldata = cd.data.toList
  eligible : Eligible R cd
  key : Parser.Key R.plan t
  digest : loadWord t.memory (pn R.plan.memory.vkMptr) = frWord R.vk.transcriptRepr

theorem acc_eligible {c₂ : G2Enc G₂} {H : Hash} (hc : G1CodecLaws R.E.g1)
    (he : Eip2537.Holds (P := P) R.E.g1 c₂ product)
    (h : LeanAcceptsAcc R H cd) : Eligible R cd := by
  obtain ⟨ms,iw,inst,hd,hi,_⟩ := h
  exact Solidity.decoded_eligible he hc.eipRoundtrip (ms := ms) (iw := iw)
    (inst := inst) ⟨hd,hi⟩

theorem loaded (h : KeyFacts R extra) (hcd : s.env.calldata = cd.data.toList)
    (hgood : Eligible R cd) (fr : PointCheck.Frame (PointCheck.scratch R.pv)
      (touchMemory s 64 32) t) : Loaded R cd s (copied R.pv t) := by
  have hk := h.payload.constantsLength
  have hf : Opening.Frame s (copied R.pv t) := by
    have h1 : Opening.Frame s (touchMemory s 64 32) := ⟨Midfall.Yul.Bridge.WorldEq.refl s,rfl,rfl⟩
    have h2 : Opening.Frame (touchMemory s 64 32) t := ⟨fr.world,fr.env,fr.halted⟩
    exact (h1.trans h2).trans ⟨Midfall.Yul.Bridge.WorldEq.refl t,rfl,rfl⟩
  refine ⟨hf,by rw [hf.env,hcd],hgood,Solidity.copied_bytes t R.pv,?_⟩
  exact (Solidity.copied_constant t R.pv 0 (by omega)).trans h.payload.digest

theorem live_success (addr : U256) (qe : Option U256) :
    VEnv.get (D := Dialect c gas) (live addr qe) "success" = some 1 := rfl

theorem live_r (addr : U256) (qe : Option U256) :
    VEnv.get (D := Dialect c gas) (live addr qe) "r" = some (word r) := rfl

theorem live_vk (addr : U256) (qe : Option U256) :
    VEnv.get (D := Dialect c gas) (live addr qe) "vk" = some addr := by
  cases qe <;> rfl

theorem live_evaluator (addr e : U256) :
    VEnv.get (D := Dialect c gas) (live addr (some e)) "quotientEvaluator" = some e := rfl

#assert_axioms acc_eligible [propext, Classical.choice, Quot.sound] native []
#assert_axioms loaded [propext, Classical.choice, Quot.sound] native []
#assert_axioms live_vk [propext, Classical.choice, Quot.sound] native []
#assert_axioms live_evaluator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

