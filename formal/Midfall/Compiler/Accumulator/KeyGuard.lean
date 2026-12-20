import Midfall.Compiler.Accumulator.KeyBlock

/-! Evaluate the generated EXTCODESIZE and EXTCODEHASH guard from
arbitrary live locals. Unauthorized means the exact size or projected
code hash check failed. The converse does not assume collision freedom. -/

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

def matchesKey (pv : PlanView) (addr : U256) (s : EvmState) : Bool :=
  decide (word (s.env.extCodeOf addr).length = word pv.vk.runtimeBytes.size) &&
  decide (projectedCodeHash s.env s.env.balanceOf addr = keccak256 pv.vk.runtimeBytes)

theorem key_matches {pv : PlanView} (d : Deployed pv addr s) : matchesKey pv addr s = true := by
  have hx : projectedCodeHash s.env s.env.balanceOf addr = keccak256 pv.vk.runtimeBytes := by
    rw [projectedCodeHash_eq_keccak _ _ (by rw [d.1,runtimeBytes_length]; omega),d.2,d.1]
  have hs : pv.vk.runtimeBytes.data.toList.length = pv.vk.runtimeBytes.size :=
    Array.size_eq_length_toList
  simp only [matchesKey,hx,d.1,hs,decide_true,Bool.and_self]

variable {a b : YulSemantics.Expr YulSemantics.EVM.Op} {x y : U256} {ok valid : Bool}

theorem eq_eval
    (ha : EvalExpr (Dialect c g) funs V s a (.vals [x] s))
    (hb : EvalExpr (Dialect c g) funs V s b (.vals [y] s)) :
    EvalExpr (Dialect c g) funs V s (.builtin Op.eq [a,b]) (.vals [b2w (x = y)] s) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hb) ha)
    (by simp [builtinWithExternal,stepOp,bin])

theorem and_eval
    (ha : EvalExpr (Dialect c g) funs V s a (.vals [b2w ok] s))
    (hb : EvalExpr (Dialect c g) funs V s b (.vals [b2w valid] s)) :
    EvalExpr (Dialect c g) funs V s (.builtin Op.and [a,b]) (.vals [b2w (ok && valid)] s) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil hb) ha)
    (by simp [builtinWithExternal,stepOp,bin,Midfall.Yul.Word.b2w_and_b2w])

theorem guard_eval (h : KeyFacts R extra) (hv : V.get "vk" = some addr) :
    EvalExpr (Dialect c g) funs V s (vkGuard R.consts)
      (.vals [b2w (!matchesKey R.pv addr s)] s) := by
  have hvk : EvalExpr (Dialect c g) funs V s (vkVk0 R.consts) (.vals [addr] s) := by
    rw [vkVk0_var R]
    exact Step.var hv
  have hs : EvalExpr (Dialect c g) funs V s (.builtin Op.extcodesize [vkVk0 R.consts])
      (.vals [word (s.env.extCodeOf addr).length] s) :=
    Step.builtinOk (Step.argsCons Step.argsNil hvk) (by rfl)
  have hh : EvalExpr (Dialect c g) funs V s (.builtin Op.extcodehash [vkVk0 R.consts])
      (.vals [projectedCodeHash s.env s.env.balanceOf addr] s) :=
    Step.builtinOk (Step.argsCons Step.argsNil hvk) (by rfl)
  have h1 := site_eval funs s V (h.params.lookup
    (expectedConsts_lookup_EXPECTED_VK_LENGTH _ _ h.arm))
  have h2 := site_eval funs s V (h.params.lookup
    (expectedConsts_lookup_EXPECTED_VK_CODEHASH_WORD _ _ h.arm))
  rw [show word (keccak256 R.pv.vk.runtimeBytes).toNat = keccak256 R.pv.vk.runtimeBytes
    from by simp [word]] at h2
  have he := and_eval _ _ (eq_eval _ _ hs h1) (eq_eval _ _ hh h2)
  refine Step.builtinOk (Step.argsCons Step.argsNil he) ?_
  have hz (b : Bool) : b2w (decide (b2w b = 0#256)) = b2w (!b) := by cases b <;> decide
  simp [builtinWithExternal,stepOp,un,hz,matchesKey]

theorem guard_size (h : KeyFacts R extra) (hv : V.get "vk" = some addr)
    (d : Deployed R.pv addr s) :
    ExecStmt (Dialect c g) funs V s (vkS1 R.consts) V s .normal := by
  have he := guard_eval funs s h hv
  rw [key_matches s d] at he
  exact Step.ifFalse he rfl

theorem guard_mismatch (h : KeyFacts R extra) (hv : V.get "vk" = some addr)
    (hf : HasFail funs) (hm : matchesKey R.pv addr s = false) :
    ExecStmt (Dialect c g) funs V s (vkS1 R.consts) V (reject s 0xa447d73e) .halt := by
  have he := guard_eval funs s h hv
  rw [hm] at he
  exact Solidity.fail_if funs s hf h.errVK he (show (1 : U256) ≠ 0 by decide)

theorem key_unauthorized (h : KeyFacts R extra) (hv : V.get "vk" = some addr)
    (hf : HasFail funs) (hm : matchesKey R.pv addr s = false) :
    ExecStmts (Dialect c g) funs V s (keyBlock R) V (reject s 0xa447d73e) .halt := by
  rw [key_block_eq]
  refine Sequence.cons (Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore]))
  exact Step.seqStop (guard_mismatch _ _ h hv (hf.push rfl) hm) (by decide)

#assert_axioms key_matches [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_unauthorized [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

