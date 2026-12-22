import Midfall.Proofs.Lowering.Shell.Decoder
import Midfall.Spec.Verdict

/-!
# Midfall.Proofs.Lowering.Shell.Walk: from a call of the contract to its two generated blocks

## Purpose
The contract is solc's shell around the generator's two assembly blocks (`Midfall.Spec.Shell`). This
file walks through the shell once, for every artifact and every behaviour of the precompiles: the
contract accepts exactly when the call carries no value, selects `verifyProof`, passes solc's
argument decoder, and the two generated blocks, run one after the other from a state that is written
down, return `true`. Layer: the lowering proofs (SPEC §3, §12).

## Main definitions
* `shellState fmp W H call`: the machine state when the first generated block starts.
* `BlocksAccept c g A st`: the first block, then the second with `vk` bound, return `true`.
* `AcceptsIn c g A fmp W H call`: the contract's verdict with calls answered by `c` and gas reports
  by `g`; both verdicts of the statements are instances.

## Main statements
* `accepts_iff_blocks`: the walk.

## Proof strategy
The rules of `Midfall.Proofs.Lowering.Shell.Rules` along the statements of `Shell.runtime`. Each
test of the shell becomes a conjunct. The other public function, `AUTHORIZED_VK()`, returns an
address that is not 1 (`Linked.notOne`), and the `return false` after the main block returns 0; so
neither returns `true`, whatever the free-memory pointer is.

## Assumptions
None beyond the shell model. The walk assumes nothing about the generated blocks.

## Not covered
The insides of the two generated blocks (`BlocksAccept` leaves them as they are); what the getter
returns; how a call that is not accepted ends.

## References
SPEC §2.2, §12. `Midfall.Spec.Shell.runtime`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul
open Midfall.Spec (Artifacts Call)

/-! ### Definitions -/

/-- **The machine state when the first generated block starts**: the state the call starts in, with
    the free-memory pointer written at `0x40` and the memory words up to there counted as active.
    The dispatcher, the value check and the decoder change nothing else. -/
def shellState (fmp : U256) (W : ExecEnv) (H : Midfall.Halo2.Hash) (call : Call) : EvmState :=
  { touchMemory (Midfall.Spec.Shell.callState W H call) 64 32 with
    memory := Midfall.Spec.Shell.entryMemory fmp }

/-- **The two generated blocks return `true`** from the state `st`: some run of the first block
    returns `true`, or ends normally and then some run of the second, with `vk` bound to the
    immutable, returns `true`. Both blocks run with no function in scope but their own. -/
def BlocksAccept (c : ExternalCalls) (g : ExternalGas) (A : Artifacts) (st : EvmState) : Prop :=
  AccK (c := c) (g := g) [[], [], []] Midfall.Spec.Shell.headVars st [.block A.headGuard]
    fun V1 st1 => AccK [[], [], []]
      (("vk", st1.env.immutable Midfall.Spec.vkImmutableWord) :: V1) st1 [.block A.main]
      fun _ _ => False

/-- **The contract returns `true`** when external calls are answered by `c` and `gas()` by `g`.
    `Contract.Accepts` and `Contract.AcceptsDespiteFailures` are this at two values of `c`. -/
def AcceptsIn (c : ExternalCalls) (g : ExternalGas) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (H : Midfall.Halo2.Hash) (call : Call) : Prop :=
  ∃ V' st', Run (DG c g) (Midfall.Spec.Shell.code A fmp) (Midfall.Spec.Shell.callState W H call) V'
    st' .halt ∧ ReturnsTrue st'

/-! ### The arms that do not return `true` -/

section
variable {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)} {V : VEnv (DG c g)}
  {st : EvmState} {K : VEnv (DG c g) → EvmState → Prop} {ss : List (Stmt EVM.Op)}

/-- The `return false` after the main block returns 0, wherever the free-memory pointer is. -/
theorem not_accK_returnFalse : ¬ AccK funs V st Midfall.Spec.Shell.returnFalse K := by
  show ¬ AccK funs V st (.letDecl ["shell_memPos"] (some (.builtin .mload [.lit (.number 64)])) ::
    .exprStmt (.builtin .mstore [(AExpr.var "shell_memPos").toYul, (AExpr.lit 0).toYul]) ::
    .exprStmt (.builtin .ret [(AExpr.var "shell_memPos").toYul, .lit (.number 32)]) :: []) K
  rw [accK_letMload (Ex.lit _), accK_returnWord (by simp [AExpr.plain, look_cons]) rfl]
  exact (by decide : ¬ (0#256 = 1))

/-- The value check: acceptance needs the call to carry no value. -/
theorem accK_callvalue : AccK funs V st (Midfall.Spec.Shell.callvalueCheck ++ ss) K ↔
    st.env.callvalue = 0 ∧ AccK funs V st ss K :=
  accK_guard (Ex.builtin Exs.nil rfl rfl)

/-- `loadimmutable` of the key's address. -/
theorem ex_vk : Ex funs V st
    (.builtin .loadimmutable [.lit (.string Midfall.Spec.vkImmutableKey)])
    (st.env.immutable Midfall.Spec.vkImmutableWord) :=
  Ex.builtin (Exs.cons (Ex.lit _) Exs.nil) rfl rfl

/-- The getter returns the key's address, cleaned to 160 bits, which is not 1. -/
theorem not_accK_getter
    (h1 : (st.env.immutable Midfall.Spec.vkImmutableWord).toNat % 2 ^ 160 ≠ 1) :
    ¬ AccK funs V st Midfall.Spec.Shell.getterArm K := by
  show ¬ AccK funs V st (Midfall.Spec.Shell.callvalueCheck ++
    .cond (AExpr.toYul (.op2 .slt (.op2 .sub .cdsize (.lit 4)) (.lit 0))) [revertYul] ::
    .letDecl ["shell_rval"] (some (.builtin .loadimmutable
      [.lit (.string Midfall.Spec.vkImmutableKey)])) ::
    .letDecl ["shell_memPos"] (some (.builtin .mload [.lit (.number 64)])) ::
    .exprStmt (.builtin .mstore [(AExpr.var "shell_memPos").toYul, (AExpr.op2 .and
      (.var "shell_rval") (.lit 0xffffffffffffffffffffffffffffffffffffffff)).toYul]) ::
    .exprStmt (.builtin .ret [(AExpr.var "shell_memPos").toYul, .lit (.number 32)]) :: []) K
  rw [accK_callvalue, accK_guard (AExpr.ex (fun _ => 0) _ rfl), accK_let ex_vk,
    accK_letMload (Ex.lit _), accK_returnWord (by simp [AExpr.plain, look_cons])
      (by simp [AExpr.plain, look_cons])]
  rintro ⟨-, -, h⟩
  apply h1
  have h := congrArg BitVec.toNat h
  simp only [AExpr.eval, Op2.eval, look_cons, ite_true, String.reduceEq, ite_false,
    Option.getD_some, BitVec.toNat_and] at h
  rwa [show (BitVec.ofNat 256 0xffffffffffffffffffffffffffffffffffffffff).toNat = 2 ^ 160 - 1 by
    decide, Nat.and_two_pow_sub_one_eq_mod] at h
end

/-! ### The walk -/

/-- **The walk of the shell.** Reading guide:
    * Statement: the contract returns `true` exactly when the call carries no value, its calldata
      selects `verifyProof`, solc's nine argument checks pass (`DecoderOk`), and the two generated
      blocks, run one after the other from the state the shell leaves (`shellState`), return
      `true`. It holds whatever answers external calls (`c`) and `gas()` (`g`) give.
    * Hypothesis: `h1`, the immutable `AUTHORIZED_VK`, cut to 160 bits, is not 1. Otherwise a call
      of the other public function, `AUTHORIZED_VK()`, would return the word 1, that is, the bytes
      of `true`. It is `Linked.notOne`: a deployment fact, not a check.
    * Nothing is asked of the generated blocks: the walk stops where they start, and what comes
      after the second one is `return false`.
    * It does not say: what the two blocks do (`blocks_sound`, `blocks_complete`).
    * Used by `shell_lowering` and `shell_failure_monotone`, each time read in both directions. -/
theorem accepts_iff_blocks (c : ExternalCalls) (g : ExternalGas) (A : Artifacts) (fmp : U256)
    (W : ExecEnv) (H : Midfall.Halo2.Hash) (call : Call)
    (h1 : (W.immutable Midfall.Spec.vkImmutableWord).toNat % 2 ^ 160 ≠ 1) :
    AcceptsIn c g A fmp W H call ↔ call.value = 0 ∧ Midfall.Spec.Shell.Selects call.calldata ∧
      DecoderOk call.calldata ∧ BlocksAccept c g A (shellState fmp W H call) := by
  -- Strategy: (1) the program as one block; (2) the prologue; (3) the dispatcher: short calldata,
  -- then the three cases of the selector; (4) the `verifyProof` arm, statement by statement.
  -- (1)
  have hrun : AcceptsIn c g A fmp W H call ↔ AccK (c := c) (g := g) [] []
      (Midfall.Spec.Shell.callState W H call) [.block (Midfall.Spec.Shell.code A fmp)]
      fun _ _ => False := by
    rw [accK_cons]
    simp only [accK_nil, and_false, exists_false, or_false]
    rfl
  -- (2)
  have hfmp : Ex (c := c) (g := g) [[]] [] (Midfall.Spec.Shell.callState W H call)
      (.lit (.number fmp.toNat)) fmp := by
    have h := Ex.lit (c := c) (g := g) (funs := [[]]) (V := [])
      (st := Midfall.Spec.Shell.callState W H call) (.number fmp.toNat)
    rwa [show litValue (.number fmp.toNat) = fmp from by simp [litValue]] at h
  rw [hrun, accK_block]
  simp only [accK_nil]
  show AccK [[]] [] _ (.exprStmt (.builtin .mstore [.lit (.number 64), .lit (.number fmp.toNat)]) ::
    .cond (AExpr.toYul (.op1 .iszero (.op2 .lt .cdsize (.lit 4))))
      [.letDecl ["shell_selector"] (some (AExpr.toYul (.op2 .shr (.lit 224) (.cd (.lit 0))))),
       .switch (.var "shell_selector")
         [(.number Midfall.Spec.selectorVerifyProof,
            Midfall.Spec.Shell.verifyProofArm A.headGuard A.main),
          (.number Midfall.Spec.selectorAuthorizedVk, Midfall.Spec.Shell.getterArm)]
         (some [])] :: [revertYul]) _ ↔ _
  rw [accK_mstore (Ex.lit _) hfmp]
  change AccK [[]] [] (shellState fmp W H call) _ _ ↔ _
  -- (3)
  have hlen : (BitVec.ofNat 256 call.calldata.data.toList.length).toNat =
      call.calldata.data.toList.length := toNat_ofNat_lt call.size_lt
  rw [accK_cond (AExpr.ex (fun _ => 0) _ rfl), accK_block,
    accK_let (AExpr.ex (fun _ => 0) _ rfl), accK_switch (Ex.var (by rw [look_cons]; rfl)),
    accK_block]
  simp only [accK_nil, accK_revert]
  have hsel : AExpr.eval (shellState fmp W H call).env [] (fun _ => 0)
      (.op2 .shr (.lit 224) (.cd (.lit 0))) = wordFrom call.calldata.data.toList 0 >>> 224 := rfl
  have hshort : AExpr.eval (shellState fmp W H call).env [] (fun _ => 0)
      (.op1 .iszero (.op2 .lt .cdsize (.lit 4))) = 0 ↔ ¬ 4 ≤ call.calldata.data.toList.length := by
    simp only [AExpr.eval, Op1.eval, Op2.eval, b2w_eq_zero, decide_eq_false_iff_not, ult_eq_false]
    rw [← hlen]; exact Iff.rfl
  rw [hsel]
  simp only [hshort]
  by_cases h4 : 4 ≤ call.calldata.data.toList.length
  swap
  · simp only [h4, not_false_eq_true, ite_true, Midfall.Spec.Shell.Selects, false_and,
      and_false]
  simp only [h4, not_true_eq_false, ite_false, Midfall.Spec.Shell.Selects, true_and]
  generalize wordFrom call.calldata.data.toList 0 >>> 224 = sel
  by_cases hs : sel = BitVec.ofNat 256 Midfall.Spec.selectorVerifyProof
  · -- (4)
    subst hs
    simp only [true_and]
    show AccK _ _ _ (Midfall.Spec.Shell.callvalueCheck ++
      (Midfall.Spec.Shell.abiDecodeVerifyProof ++ (.block A.headGuard ::
        .letDecl ["vk"] (some (.builtin .loadimmutable
          [.lit (.string Midfall.Spec.vkImmutableKey)])) ::
        .block A.main :: Midfall.Spec.Shell.returnFalse))) _ ↔ _
    rw [accK_callvalue, accK_decoder (cd := call.calldata) rfl]
    refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
    refine (accK_append [.block A.headGuard] _ _ _).trans (accK_congr fun V1 st1 => ?_)
    rw [accK_let ex_vk]
    exact (accK_append [.block A.main] _ _ _).trans
      (accK_congr fun V2 st2 => iff_of_false not_accK_returnFalse id)
  · have hgen : ∀ d, selectSwitch (DG c g) sel
        [(.number Midfall.Spec.selectorVerifyProof, d),
          (.number Midfall.Spec.selectorAuthorizedVk, Midfall.Spec.Shell.getterArm)] (some []) =
        if sel = BitVec.ofNat 256 Midfall.Spec.selectorAuthorizedVk
          then Midfall.Spec.Shell.getterArm else [] := by
      intro d
      have h1 : decide (sel = (DG c g).litValue (.number Midfall.Spec.selectorVerifyProof)) =
          false := decide_eq_false hs
      by_cases ha : sel = BitVec.ofNat 256 Midfall.Spec.selectorAuthorizedVk
      · have h2 : decide (sel = (DG c g).litValue (.number Midfall.Spec.selectorAuthorizedVk)) =
          true := decide_eq_true ha
        rw [ite_eq_left ha]; simp only [selectSwitch, List.find?, h1, h2]
      · have h2 : decide (sel = (DG c g).litValue (.number Midfall.Spec.selectorAuthorizedVk)) =
          false := decide_eq_false ha
        rw [ite_eq_right ha]; simp only [selectSwitch, List.find?, h1, h2, Option.getD_some]
    simp only [hs, false_and, and_false, iff_false]
    rw [hgen]
    split
    · exact not_accK_getter h1
    · rw [accK_nil]; exact id

end Midfall.Proofs.Lowering
