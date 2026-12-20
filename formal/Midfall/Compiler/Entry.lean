import Midfall.Compiler.SharedSlices
import Midfall.Compiler.Sequences

/-! Deterministic effects of the two entry guards, including the actual
four-byte error returns. The local VK binding is installed between the
guards. The main environment is constructed only on the normal path. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)

def report (s : EvmState) (err : Nat) : EvmState :=
  let w := word err <<< 224
  { touchMemory s 0 32 with memory := storeWord s.memory 0 w }

def reject (s : EvmState) (err : Nat) : EvmState :=
  let t := report s err
  { touchMemory t 0 4 with halted := some (.revert, readBytes t.memory 0 4) }

theorem reverts (err : Nat) : Lowering.Reverted (reject s err) := rfl

theorem error_body (V : VEnv (Bridge.Dialect c g)) (err : Nat) :
    ExecStmt (Bridge.Dialect c g) funs V s (.block (pfxRevertBody err)) V
      (reject s err) .halt := by
  refine Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore])
  refine Step.seqCons (V1 := V) (st1 := report s err) ?_ (Step.seqStop ?_ (by decide))
  · refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
      (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
        (number_eval _ _ _ err)) (number_eval _ _ _ 224)) (pfxOkShl ..)))
      (number_eval _ _ _ 0)) ?_)
    rfl
  · exact Step.exprStmtHalt (Step.builtinHalt (Step.argsCons (Step.argsCons Step.argsNil
      (number_eval _ _ _ 4)) (number_eval _ _ _ 0)) (pfxOkRevert ..))

def startLocals (addr : U256) : VEnv (Bridge.Dialect c g) :=
  [("success", 1), ("r", word r), ("vk", addr)]

theorem bind_addr (addr : U256) :
    ExecStmt (Bridge.Dialect c g) funs [] s
      (.letDecl ["vk"] (some (Midfall.LoweringV2.lit addr.toNat))) (pfxVkEnv addr)
      s .normal := by
  have h := number_eval funs [] s addr.toNat
  rw [show word addr.toNat = addr by simp [word]] at h
  exact Step.letVal (vars := ["vk"]) h rfl

theorem live_locals (addr : U256) :
    ExecStmts (Bridge.Dialect c g) funs (pfxVkEnv addr) s pfxTail (startLocals addr)
      s .normal := by
  refine Step.seqCons (Step.letVal (number_eval _ _ _ frModulusConstant) rfl) ?_
  exact Step.seqCons (Step.letVal (vars := ["success"]) Step.lit rfl) Step.seqNil

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ}

theorem entered (hf : PfxFacts R) (addr : U256)
    (ha : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd = 0)
    (hm : pfxMemWord s.memory R.pv.memory.transcriptMptr = 0) :
    ExecStmts (Bridge.Dialect c g) funs [] s (R.preBlock addr)
      (startLocals addr) (touchMemory s 64 32) .normal := by
  rw [preBlock_of_facts hf]
  have head : ExecStmts (Bridge.Dialect c g) funs [] s (pfxHead R addr)
      (pfxVkEnv addr) (touchMemory s 64 32) .normal :=
    Step.seqCons (Step.ifFalse (pfxAbiEv _).ev ha)
      (Step.seqCons (bind_addr funs s addr)
        (Step.seqCons (Step.ifFalse (pfxMemEv _).ev hm) Step.seqNil))
  exact Sequence.append (Sequence.append head (pfx_helpers_exec (R := R)))
    (live_locals funs _ addr)

theorem rejectABI (hf : PfxFacts R) (addr : U256)
    (ha : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd ≠ 0) :
    ExecStmts (Bridge.Dialect c g) funs [] s (R.preBlock addr) []
      (reject s 0x1b99e37c) .halt := by
  rw [preBlock_of_facts hf]
  exact Step.seqStop (Step.ifTrue (pfxAbiEv _).ev ha (error_body funs _ _ _)) (by decide)

theorem rejectMemory (hf : PfxFacts R) (addr : U256)
    (ha : pfxAbiWord s.env.calldata R.pv.proofLayout.proofEnd = 0)
    (hm : pfxMemWord s.memory R.pv.memory.transcriptMptr ≠ 0) :
    ExecStmts (Bridge.Dialect c g) funs [] s (R.preBlock addr) (pfxVkEnv addr)
      (reject (touchMemory s 64 32) 0xc9888d23) .halt := by
  rw [preBlock_of_facts hf]
  exact Step.seqCons (Step.ifFalse (pfxAbiEv _).ev ha)
    (Step.seqCons (bind_addr funs s addr)
      (Step.seqStop (Step.ifTrue (pfxMemEv _).ev hm (error_body funs _ _ _)) (by decide)))

#assert_axioms entered [propext, Classical.choice, Quot.sound] native []
#assert_axioms rejectABI [propext, Classical.choice, Quot.sound] native []
#assert_axioms rejectMemory [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
