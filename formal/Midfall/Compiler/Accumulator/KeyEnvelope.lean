import Midfall.Compiler.Accumulator.KeyHeader

/-! Check the exact proof length, instance count and calldata end without
fixing the caller's environment. Any extra outer binding, including an
external quotient evaluator, survives each successful assignment. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2 Midfall.Lowering.GenAst
open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Expr Stmt Outcome)
open YulSemantics.EVM
open Direct (word num number_eval)
open Solidity (Parameters KeyLayout Deployed copied site_eval HasFail reject matchesSize)
open Source (Table Body)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {extra : Table}

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Dialect c g)) (s : EvmState)
  {V : VEnv (Dialect c g)} {addr : U256}

open Midfall.LoweringV3.PcsRows (venv_set_eq_self venv_get_set_same venv_set_set)

def keyFlag (V : VEnv (Dialect c g)) (ok : Bool) := V.set "success" (b2w ok)

theorem keyFlag_true (hon : V.get "success" = some 1) : keyFlag V true = V :=
  venv_set_eq_self hon

theorem keyFlag_step (hon : V.get "success" = some 1) (ok : Bool)
    {a b : YulSemantics.Expr YulSemantics.EVM.Op} {x y : U256}
    (ha : EvalExpr (Dialect c g) funs (keyFlag V ok) s a (.vals [x] s))
    (hb : EvalExpr (Dialect c g) funs (keyFlag V ok) s b (.vals [y] s)) :
    ExecStmt (Dialect c g) funs (keyFlag V ok) s
      (.assign ["success"] (.builtin Op.and [vkSucc, .builtin Op.eq [a,b]]))
      (keyFlag V (ok && decide (x = y))) s .normal := by
  have hv : EvalExpr (Dialect c g) funs (keyFlag V ok) s vkSucc
      (.vals [b2w ok] s) := Step.var (venv_get_set_same hon)
  have he := Step.assignVal (vars := ["success"]) (and_eval _ _ hv (eq_eval _ _ ha hb)) rfl
  change ExecStmt (Dialect c g) funs (keyFlag V ok) s _
      ((keyFlag V ok).set "success" (b2w (ok && decide (x = y)))) s .normal at he
  unfold keyFlag at *
  rwa [venv_set_set (D := Dialect c g)] at he

theorem check_word (hon : V.get "success" = some 1) (ok : Bool)
    {cs : Table} {slot : String} {p : Nat} (n : Nat)
    (h : cs.lookup slot = some p) (hf : p < 2^256) :
    ExecStmt (Dialect c g) funs (keyFlag V ok) s
      (.assign ["success"] (.builtin Op.and [vkSucc,
        .builtin Op.eq [num n, .builtin Op.calldataload [vkSite slot cs]]]))
      (keyFlag V (ok && decide (word n = wordFrom s.env.calldata p))) s .normal := by
  refine keyFlag_step funs s hon ok (number_eval _ _ _ _) ?_
  have hp : (word p).toNat = p := Nat.mod_eq_of_lt hf
  exact Step.builtinOk (Step.argsCons Step.argsNil (site_eval _ _ _ h))
    (by simp [builtinWithExternal, stepOp, rd1, hp])

theorem check_size (hon : V.get "success" = some 1) (ok : Bool)
    {cs : Table} {p : Nat} (n : Nat) (h : cs.lookup "INSTANCE_CPTR" = some p) :
    ExecStmt (Dialect c g) funs (keyFlag V ok) s (vkS12 cs n)
      (keyFlag V (ok && decide (word s.env.calldata.length = word p + word (n * 32)))) s .normal := by
  refine keyFlag_step funs s hon ok ?_ ?_
  · exact Step.builtinOk Step.argsNil (by simp [builtinWithExternal, stepOp, rd0, word])
  · exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil
      (number_eval _ _ _ (n * 32))) (site_eval _ _ _ h))
      (by simp [builtinWithExternal, stepOp, bin])

theorem sizes_run (h : KeyFacts R extra) (hon : V.get "success" = some 1) :
    ExecStmts (Dialect c g) funs V s (Solidity.sizes R)
      (keyFlag V (matchesSize R.pv s.env.calldata)) s .normal := by
  have ha := expectedConsts_lookup_vkWindow R.pv R.model
  have hp : R.consts.lookup "PROOF_LEN_CPTR" = some 68 := by
    have hc : R.pv.proofLayout.proofCptr = abiVerifyProofProofCptr := h.wire.start
    rw [show R.consts.lookup "PROOF_LEN_CPTR" = _ from h.params.lookup ha.2.1, hc]
    rfl
  have ht : R.pv.proofLayout.proofEnd < 2^256 := by
    change R.plan.proofLayout.proofEnd < _
    have hw' := h.wire.total
    omega
  have h1 := check_word funs s hon true R.pv.proofLayout.proofLen hp (by decide)
  have h2 := check_word funs s hon (decide (word R.pv.proofLayout.proofLen =
    wordFrom s.env.calldata 68)) R.pv.numInstances (h.params.lookup ha.2.2.2) ht
  have h3 := check_size funs s hon (decide (word R.pv.proofLayout.proofLen =
    wordFrom s.env.calldata 68) && decide (word R.pv.numInstances =
    wordFrom s.env.calldata R.pv.proofLayout.proofEnd)) R.pv.numInstances (h.params.lookup ha.2.2.1)
  rw [keyFlag_true hon] at h1
  exact Step.seqCons h1 (Step.seqCons h2 (Step.seqCons h3 Step.seqNil))

theorem checks_open (h : KeyFacts R extra) (hon : V.get "success" = some 1)
    (hs : matchesSize R.pv s.env.calldata = true) :
    ExecStmts (Dialect c g) funs V s (Solidity.checks R)
      V s .normal := by
  have he := sizes_run funs s h hon
  rw [hs,keyFlag_true hon] at he
  exact Sequence.append he (Sequence.cons (vk_step_gate R "ERR_BAD_CALLDATA_SHAPE" hon))

theorem checks_revert (h : KeyFacts R extra) (hon : V.get "success" = some 1)
    (hf : HasFail funs) (hs : matchesSize R.pv s.env.calldata = false) :
    ExecStmts (Dialect c g) funs V s (Solidity.checks R)
      (keyFlag V false) (reject s 0x1b99e37c) .halt := by
  have he := sizes_run funs s h hon
  rw [hs] at he
  have hv : EvalExpr (Dialect c g) funs (keyFlag V false) s vkSucc
      (.vals [0] s) := Step.var (venv_get_set_same hon)
  have hz : EvalExpr (Dialect c g) funs (keyFlag V false) s
      (.builtin Op.iszero [vkSucc]) (.vals [1] s) :=
    Step.builtinOk (Step.argsCons Step.argsNil hv) (by simp [builtinWithExternal, stepOp, un, b2w])
  exact Sequence.append he (Sequence.cons (Solidity.fail_if funs s hf h.errABI hz (show (1 : U256) ≠ 0 by decide)))


#assert_axioms keyFlag_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms sizes_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms checks_open [propext, Classical.choice, Quot.sound] native []
#assert_axioms checks_revert [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

