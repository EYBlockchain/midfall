import Midfall.Compiler.Permissions.Guards
import Midfall.Compiler.Optimized.Certificate

/-! All annotations in the public Solidity compiler satisfy the permission model. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

open Midfall.LoweringV2
open Solidity (reject report top front mainBlock)
open Source (Verifier Body)
open YulSemantics (hoist)

variable {c : ExternalCalls} {g : ExternalGas} {s : EvmState} {floor : Nat}
  {V W : RealVars} {n : Nat} {v : Verifier} {rest : Body} {runtime : Bytes}

open Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail preBlock_of_facts)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ}
  {src : Bytes}
open Midfall.Lowering.GenAst
open Release (Artifact)
variable [DecidableEq G₂]
variable {fuel : Nat} {a : Artifact} {m : Solidity.Mode} {opts : Optimized.Options}

def MemorySafe (runtime src : Bytes) : Prop :=
  ∃ v, Source.verifier src = some v ∧ Guarded v ∧ SafeBlocks runtime v

theorem from_prefix {b : Solidity.Bundle} (h : Solidity.Released fuel gi m b)
    (hk : Constructor.validate gi src = true)
    (hc : Checked b.base.output.out.plan.vk.runtimeBytes src)
    (hv : Source.verifier src = some v) (hp : Source.pins b.base.output v)
    (hf : v.first = abiGuardBlock b.base.output.out.model) (tail : Body)
    (he : v.body 0 = (renderOf gi b.base.output).preBlock 0 ++ tail) :
    MemorySafe b.base.output.out.plan.vk.runtimeBytes src := by
  have hi := Solidity.front_guard h.source.entry (v := v) hf hp.2.2.2.2.1
  have guards : Guarded v := ⟨⟨_,hi.1⟩,probe_guard hk hv,
    main_guard h.source.entry h.source.common.layout hi tail he⟩
  exact ⟨v,hv,guards,clear (hc.parsed hv) guards⟩

theorem canonical (h : Release.compile fuel gi m = some a) :
    MemorySafe a.out.out.plan.vk.runtimeBytes a.files.1 := by
  have l := Release.linked h
  obtain ⟨v,hv,hp,hf,_,he⟩ := l.verifier
  exact from_prefix (Release.released h).1 l.constructor l.permissions hv hp hf _ (he 0)

theorem optimized (h : Optimized.compile fuel gi opts = some a) :
    MemorySafe a.out.out.plan.vk.runtimeBytes a.files.1 := by
  obtain ⟨_,_,_,v⟩ := Optimized.compile_sound h
  obtain ⟨p,hs,hp,hf,_,he⟩ := v.emitted
  exact from_prefix v.checked v.constructor v.permissions hs hp hf _ (he 0)


#assert_axioms from_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
