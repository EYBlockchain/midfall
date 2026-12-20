import Midfall.Compiler.Decider.Carrying
import Midfall.Compiler.Decider.PrefixRun
import Midfall.Compiler.Constructor.Profile
import Midfall.Compiler.Evaluator.Permissions

/-! Source identities for all supported placements and either accumulator configuration. -/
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
open YulSemantics.SyntaxEq (stmtsBeq stmtsBeq_eq)
open Source (Verifier)
open Solidity (front mainBlock)
variable {v : Verifier} {addr : U256} {qe : Option U256}
open Midfall.Lowering.GenAst (emitHelpers emitAccumulatorHelpers emitVkLoading
  emitTranscriptParser emitQuotientLin)

def rawFunctions (R : Render r G₁ G₂ Gₜ) : Body :=
  emitHelpers R.pv ++ match R.cfg.accumulator with
    | none => emitAccumulatorHelpers
    | some enc => Accumulator.rawHelpers R.plan enc.offset

def functions (R : Render r G₁ G₂ Gₜ) : Body :=
  Inline.inlineContractConstants R.consts (rawFunctions R)

def rawMain (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) : Body :=
  let R := renderOf gi b.base.output
  mainGuardBlock ++ rawFunctions R ++ mainLocals ++ PointCheck.body R.pv ++
    emitVkLoading R.pv ++ emitTranscriptParser R.pv ++ Weights.emit R.pv ++
    guardBody b.pieces ++ z.raw b ++ emitQuotientLin R.pv ++ Solidity.remainder R.pv

def program (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) : Body :=
  let R := renderOf gi b.base.output
  preload R (functions R) ++ afterKey gi b z

def anchors (o : CertOut) (v : Verifier) : Prop :=
  let vk := o.out.plan.vk
  v.head.payload = vk.len ∧ v.head.runtime = vk.runtimeLen ∧
    v.head.codehash = (expectedVkCodehashOf vk).toNat ∧
    v.head.buildId = o.out.model.buildId.toNat ∧
    v.head.constants = constTableOf o.out.model

instance (o : CertOut) (v : Verifier) : Decidable (anchors o v) := by
  unfold anchors
  dsimp only
  infer_instance

/-- Compare the parsed names and the independently checked constant
substitution with the compiler's two decompositions. -/
def link (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) (v : Verifier) : Bool :=
  let R := renderOf gi b.base.output
  decide (anchors b.base.output v) && definitions (functions R) &&
    PointCheck.check R.pv && Constructor.check gi v &&
    stmtsBeq v.first (abiGuardBlock R.model) && stmtsBeq v.second (rawMain gi b z) &&
    stmtsBeq (front v) (abi R) && stmtsBeq (mainBlock v) (program gi b z)

structure Linked (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) (v : Verifier) : Prop where
  header : anchors b.base.output v
  decls : definitions (functions (renderOf gi b.base.output)) = true
  points : PointCheck.check (viewOf gi b.base) = true
  probe : Constructor.check gi v = true
  one : v.first = abiGuardBlock b.base.output.out.model
  two : v.second = rawMain gi b z
  first : front v = abi (renderOf gi b.base.output)
  second : mainBlock v = program gi b z

omit [DecidableEq G₂] in
theorem linked (hl : link gi b z v = true) : Linked gi b z v := by
  simp only [link,Bool.and_eq_true,decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨header,defs⟩,points⟩,probe⟩,one⟩,two⟩,first⟩,second⟩ := hl
  exact ⟨header,defs,points,probe,stmtsBeq_eq _ _ one,stmtsBeq_eq _ _ two,
    stmtsBeq_eq _ _ first,stmtsBeq_eq _ _ second⟩

#assert_axioms linked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
