import Midfall.Compiler.Fail

/-! Evaluate all three size comparisons for arbitrary calldata. The two
outcomes have different observable behavior, including a real call to the
hoisted failure helper on the false branch. -/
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

open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open YulSemantics (Expr Stmt)

open YulSemantics (lookupFun hoist)
open Midfall.LoweringV2.Blocks.TraceReturn (failFDecl)

def flag (addr : U256) (ok : Bool) : VEnv (Bridge.Dialect c g) :=
  [("success", b2w ok), ("r", word r), ("vk", addr)]

theorem flag_step (addr : U256) (ok : Bool)
    {a b : Expr YulSemantics.EVM.Op} {x y : U256}
    (ha : EvalExpr (Bridge.Dialect c g) funs (flag addr ok) s a (.vals [x] s))
    (hb : EvalExpr (Bridge.Dialect c g) funs (flag addr ok) s b (.vals [y] s)) :
    ExecStmt (Bridge.Dialect c g) funs (flag addr ok) s
      (.assign ["success"] (.builtin Op.and [vkSucc, .builtin Op.eq [a,b]]))
      (flag addr (ok && decide (x = y))) s .normal := by
  have heq : EvalExpr (Bridge.Dialect c g) funs (flag addr ok) s (.builtin Op.eq [a,b])
      (.vals [b2w (x = y)] s) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hb) ha)
      (by simp [builtinWithExternal, stepOp, bin])
  have hv : EvalExpr (Bridge.Dialect c g) funs (flag addr ok) s vkSucc
      (.vals [b2w ok] s) := Step.var rfl
  have he : EvalExpr (Bridge.Dialect c g) funs (flag addr ok) s
      (.builtin Op.and [vkSucc, .builtin Op.eq [a,b]])
      (.vals [b2w (ok && decide (x = y))] s) := by
    refine Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil heq) hv) ?_
    have hbit (u v : Bool) : b2w u &&& b2w v = b2w (u && v) := by
      cases u <;> cases v <;> decide
    simp [builtinWithExternal, stepOp, bin, hbit]
  exact Step.assignVal (vars := ["success"]) he rfl

theorem check_word (addr : U256) (ok : Bool)
    {cs : Table} {slot : String} {p : Nat} (n : Nat)
    (h : cs.lookup slot = some p) (hf : p < 2^256) :
    ExecStmt (Bridge.Dialect c g) funs (flag addr ok) s
      (.assign ["success"] (.builtin Op.and [vkSucc,
        .builtin Op.eq [num n, .builtin Op.calldataload [vkSite slot cs]]]))
      (flag addr (ok && decide (word n = wordFrom s.env.calldata p))) s .normal := by
  refine flag_step funs s addr ok (number_eval _ _ _ _) ?_
  have hp : (word p).toNat = p := Nat.mod_eq_of_lt hf
  exact Step.builtinOk (Step.argsCons Step.argsNil (site_eval _ _ _ h))
    (by simp [builtinWithExternal, stepOp, rd1, hp])

theorem check_size (addr : U256) (ok : Bool)
    {cs : Table} {p : Nat} (n : Nat) (h : cs.lookup "INSTANCE_CPTR" = some p) :
    ExecStmt (Bridge.Dialect c g) funs (flag addr ok) s (vkS12 cs n)
      (flag addr (ok && decide (word s.env.calldata.length = word p + word (n * 32)))) s .normal := by
  refine flag_step funs s addr ok ?_ ?_
  · exact Step.builtinOk Step.argsNil (by simp [builtinWithExternal, stepOp, rd0, word])
  · exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
      (number_eval _ _ _ (n * 32))) (site_eval _ _ _ h))
      (by simp [builtinWithExternal, stepOp, bin])

def matchesSize (pv : PlanView) (cd : List UInt8) : Bool :=
  decide (word pv.proofLayout.proofLen = wordFrom cd 68) &&
  decide (word pv.numInstances = wordFrom cd pv.proofLayout.proofEnd) &&
  decide (word cd.length = word (pv.proofLayout.proofEnd + 32) + word (pv.numInstances * 32))

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

def sizes (R : Render r G₁ G₂ Gₜ) : Body :=
  [vkS10 R.consts R.pv.proofLayout.proofLen, vkS11 R.consts R.pv.numInstances,
    vkS12 R.consts R.pv.numInstances]

theorem sizes_run (h : LoadFacts R extra) (hw : WireFacts R) (addr : U256) :
    ExecStmts (Bridge.Dialect c g) funs (startLocals addr) s (sizes R)
      (flag addr (matchesSize R.pv s.env.calldata)) s .normal := by
  have ha := expectedConsts_lookup_vkWindow R.pv R.model
  have hp : R.consts.lookup "PROOF_LEN_CPTR" = some 68 := by
    have hc : R.pv.proofLayout.proofCptr = abiVerifyProofProofCptr := hw.start
    rw [show R.consts.lookup "PROOF_LEN_CPTR" = _ from h.params.lookup ha.2.1, hc]
    rfl
  have ht : R.pv.proofLayout.proofEnd < 2^256 := by
    change R.plan.proofLayout.proofEnd < _
    have hw' := hw.total
    omega
  have h1 := check_word funs s addr true R.pv.proofLayout.proofLen hp (by decide)
  have h2 := check_word funs s addr (decide (word R.pv.proofLayout.proofLen =
    wordFrom s.env.calldata 68)) R.pv.numInstances (h.params.lookup ha.2.2.2) ht
  have h3 := check_size funs s addr (decide (word R.pv.proofLayout.proofLen =
    wordFrom s.env.calldata 68) && decide (word R.pv.numInstances =
    wordFrom s.env.calldata R.pv.proofLayout.proofEnd)) R.pv.numInstances (h.params.lookup ha.2.2.1)
  exact Step.seqCons h1 (Step.seqCons h2 (Step.seqCons h3 Step.seqNil))

theorem checks_open (h : LoadFacts R extra) (hw : WireFacts R) (addr : U256)
    (hs : matchesSize R.pv s.env.calldata = true) :
    ExecStmts (Bridge.Dialect c g) funs (startLocals addr) s (checks R)
      (startLocals addr) s .normal := by
  have he := sizes_run funs s h hw addr
  rw [hs] at he
  exact Sequence.append he (Sequence.cons (vk_step_gate R "ERR_BAD_CALLDATA_SHAPE" rfl))

theorem checks_revert (h : LoadFacts R extra) (hw : WireFacts R) (hf : HasFail funs)
    (hp : PfxFacts R) (addr : U256) (hs : matchesSize R.pv s.env.calldata = false) :
    ExecStmts (Bridge.Dialect c g) funs (startLocals addr) s (checks R)
      (flag addr false) (reject s 0x1b99e37c) .halt := by
  have he := sizes_run funs s h hw addr
  rw [hs] at he
  have hv : EvalExpr (Bridge.Dialect c g) funs (flag addr false) s vkSucc
      (.vals [0] s) := Step.var rfl
  have hz : EvalExpr (Bridge.Dialect c g) funs (flag addr false) s
      (.builtin Op.iszero [vkSucc]) (.vals [1] s) :=
    Step.builtinOk (Step.argsCons Step.argsNil hv) (by simp [builtinWithExternal, stepOp, un, b2w])
  exact Sequence.append he (Sequence.cons (fail_if funs s hf hp.cERRABI hz (show (1 : U256) ≠ 0 by decide)))

#assert_axioms flag_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms sizes_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms checks_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms checks_revert [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
