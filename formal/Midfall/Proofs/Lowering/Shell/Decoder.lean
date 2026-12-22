import Midfall.Proofs.Lowering.Shell.Rules

/-!
# Midfall.Proofs.Lowering.Shell.Decoder: the nine checks of solc's ABI decoder

## Purpose
solc decodes the arguments `(bytes calldata, uint256[] calldata)` of `verifyProof` before the
contract's own code runs, and reverts if one of nine checks fails. This file states those checks on
the calldata's words (`DecoderOk`), shows that the decoder of the shell model passes exactly when
they hold, and shows that calldata of the shape the generated code asks for passes them. Layer: the
lowering proofs (SPEC §3, §12).

## Main definitions
* `ArgOk cd head stride`: the four checks of one argument.
* `DecoderOk cd`: the nine checks (one on the size of the head, four for each argument). Decidable.
* `argCode`: the decoder of one argument, as annotated code.

## Main statements
* `accK_decoder`: the decoder ends normally, changing nothing, exactly when `DecoderOk` holds.
* `decoderOk_of_shape`: calldata made of a selector, the canonical head, a proof of `pl` bytes and
  `ni` public inputs, and nothing else, passes the nine checks.

## Proof strategy
`accK_decoder`: the decoder is the erasure of nine guards and six `let`s (`decoder_eq`, by
computation), and each has its rule in `Midfall.Proofs.Lowering.Shell.Rules`. `decoderOk_of_shape`:
every word in the nine comparisons is a small number, so the comparisons are those of natural
numbers.

## Assumptions
None. That solc's decoder is `Shell.abiDecodeVerifyProof` is part of the trusted shell model.

## Not covered
Which calls the generated code accepts among those that pass: `ShapeChecks`. The decoder's reverts
are not told apart: the lemmas say only that a run does not return `true`.

## References
SPEC §12; `Midfall.Spec.Shell.abiDecodeVerifyProof`. The shape is the one checked by the generated
code: `templates/contracts/Halo2Verifier.sol:75-77` and
`templates/partials/verifier/VkLoading.yul:102-112`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-! ### The checks -/

/-- **The four checks of one argument**, whose offset is the calldata word at `head` and whose
    elements take `stride` bytes: the offset is at most `2^64 - 1`; a length word fits before the
    end of the calldata (compared as signed words, as solc does); the length is at most `2^64 - 1`;
    the data ends within the calldata. The offset counts from byte 4, after the selector. Sums and
    products are those of 256-bit words. -/
def ArgOk (cd : List UInt8) (head : Nat) (stride : Nat) : Prop :=
  let size := BitVec.ofNat 256 cd.length
  let pos := 4#256 + wordFrom cd head
  let len := wordFrom cd pos.toNat
  (wordFrom cd head).toNat ≤ 0xffffffffffffffff ∧ (pos + 0x1f#256).slt size = true ∧
    len.toNat ≤ 0xffffffffffffffff ∧
    (pos + 0x20#256 + len * BitVec.ofNat 256 stride).toNat ≤ size.toNat

/-- **The ABI decoder's nine checks pass** on the calldata `cd`: the two head words fit after the
    selector (`slt(sub(calldatasize(), 4), 64)` is 0), and the four checks hold for each argument,
    the proof (head word at 4, one byte per element) and the public inputs (head word at 36, 32
    bytes per element). These are the comparisons of `Midfall.Spec.Shell.abiDecodeVerifyProof`, in
    its order. -/
def DecoderOk (cd : Midfall.Bytes) : Prop :=
  (BitVec.ofNat 256 cd.data.toList.length - 4#256).slt 64#256 = false ∧
    ArgOk cd.data.toList 4 1 ∧ ArgOk cd.data.toList 36 32

instance (cd : List UInt8) (head stride : Nat) : Decidable (ArgOk cd head stride) := by
  unfold ArgOk; infer_instance

instance (cd : Midfall.Bytes) : Decidable (DecoderOk cd) := by
  unfold DecoderOk; infer_instance

/-! ### The decoder -/

/-- The decoder of one argument, as annotated code: `h` is the head word's place after the
    selector, `s` the number of bytes of an element. -/
def argCode (h s : Nat) : List ACode :=
  [.letE "shell_offset" (.cd (.op2 .add (.lit 4) (.lit h))),
   .ifNZ (.op2 .gt (.var "shell_offset") (.lit 0xffffffffffffffff)) [.revert0],
   .letE "shell_pos" (.op2 .add (.lit 4) (.var "shell_offset")),
   .ifNZ (.op1 .iszero (.op2 .slt (.op2 .add (.var "shell_pos") (.lit 0x1f)) .cdsize)) [.revert0],
   .letE "shell_length" (.cd (.var "shell_pos")),
   .ifNZ (.op2 .gt (.var "shell_length") (.lit 0xffffffffffffffff)) [.revert0],
   .ifNZ (.op2 .gt (.op2 .add (.op2 .add (.var "shell_pos") (.lit 0x20))
     (.op2 .mul (.var "shell_length") (.lit s))) .cdsize) [.revert0]]

/-- The shell's decoder is the erasure of annotated code. -/
theorem decoder_eq : Midfall.Spec.Shell.abiDecodeVerifyProof =
    [.cond (AExpr.toYul (.op2 .slt (.op2 .sub .cdsize (.lit 4)) (.lit 64))) [revertYul],
     .block (emitL (argCode 0 1)), .block (emitL (argCode 32 32))] := rfl

/-- A comparison's word is 0 exactly when the comparison fails. -/
theorem b2w_eq_zero (b : Bool) : b2w b = 0 ↔ b = false := by cases b <;> decide

/-- `gt(b, a)` fails exactly when `b ≤ a`, as numbers. -/
theorem ult_eq_false (a b : U256) : a.ult b = false ↔ b.toNat ≤ a.toNat := by
  simp [BitVec.ult]

section
variable {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)} {V : VEnv (DG c g)}
  {st : EvmState} {K : VEnv (DG c g) → EvmState → Prop} {ss : List (Stmt EVM.Op)}

/-- The decoder of one argument, followed by anything, accepts exactly when the argument's four
    checks pass and what follows accepts from the same variables and state. -/
theorem accK_arg {cd : List UInt8} (hcd : st.env.calldata = cd) (h s : Nat) (hh : h < 100) :
    AccK funs V st (.block (emitL (argCode h s)) :: ss) K ↔
      ArgOk cd (4 + h) s ∧ AccK funs V st ss K := by
  -- Strategy: the seven statements in order, each by its rule, then the four conditions compared
  -- with those of `ArgOk`.
  have hrest : ∀ V1 V2 V3 : String × U256, restore V (V1 :: V2 :: V3 :: V) = V := fun _ _ _ => by
    simp only [restore, List.length_cons]
    rw [show V.length + 1 + 1 + 1 - V.length = 3 by omega]; rfl
  have hhead : (BitVec.ofNat 256 4 + BitVec.ofNat 256 h).toNat = 4 + h := by
    rw [← BitVec.ofNat_add]; exact toNat_ofNat_small (by omega)
  let σ : Store := fun _ => 0
  rw [accK_block]
  simp only [argCode, emitL, ACode.emit, List.cons_append, List.nil_append]
  rw [accK_let (AExpr.ex σ _ rfl), accK_guard (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])),
    accK_let (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])),
    accK_guard (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])),
    accK_let (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])),
    accK_guard (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])),
    accK_guard (AExpr.ex σ _ (by simp [AExpr.plain, look_cons])), accK_nil, hrest]
  have h1 : ("shell_length" = "shell_pos") = False := by decide
  simp only [AExpr.eval, Op1.eval, Op2.eval, look_cons, hcd, hhead, ArgOk, ite_true, h1, ite_false,
    Option.getD_some, b2w_eq_zero, decide_eq_false_iff_not, Bool.not_eq_false, ult_eq_false,
    and_assoc]
  rfl

/-- **The decoder, followed by anything, accepts exactly when its nine checks pass and what follows
    accepts** from the same variables and the same state. Used by the walk of the shell. -/
theorem accK_decoder {cd : Midfall.Bytes} (hcd : st.env.calldata = cd.data.toList) :
    AccK funs V st (Midfall.Spec.Shell.abiDecodeVerifyProof ++ ss) K ↔
      DecoderOk cd ∧ AccK funs V st ss K := by
  rw [decoder_eq, List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    accK_guard (AExpr.ex (fun _ => 0) _ rfl), accK_arg hcd 0 1 (by omega),
    accK_arg hcd 32 32 (by omega), DecoderOk]
  simp only [AExpr.eval, Op2.eval, b2w_eq_zero, hcd, and_assoc]

end

/-! ### Calldata of the generated shape -/

/-- **Calldata of the generated shape passes the decoder.** Reading guide:
    * Statement: let the calldata's head be canonical (`0x40` at byte 4, `0x60 + pl` at byte
      `0x24`), the word at `0x44` be `pl`, the word at `0x64 + pl` be `ni`, and the size be
      `0x84 + pl + 32 ni`. Then the nine checks pass.
    * Hypotheses: these five equations of words, and `hb`: the size is below `2^64`. Without a bound
      the equations do not fix the numbers: lengths of `2^64` or more fail the decoder.
    * It does not say: that `pl` is a multiple of 32, which plays no role here.
    * Used by `decoder_of_shape` (`Midfall.Proofs.Lowering.Shell.ShapeChecks`): the generated
      code checks the five equations. -/
theorem decoderOk_of_shape {cd : Midfall.Bytes} (pl ni : Nat) (hb : 0x84 + pl + 32 * ni < 2 ^ 64)
    (h4 : wordFrom cd.data.toList 4 = 0x40#256)
    (h24 : wordFrom cd.data.toList 0x24 = BitVec.ofNat 256 (0x60 + pl))
    (h44 : wordFrom cd.data.toList 0x44 = BitVec.ofNat 256 pl)
    (hni : wordFrom cd.data.toList (0x64 + pl) = BitVec.ofNat 256 ni)
    (hsz : BitVec.ofNat 256 cd.data.toList.length = BitVec.ofNat 256 (0x84 + pl + 32 * ni)) :
    DecoderOk cd := by
  -- Strategy: write every word as `BitVec.ofNat 256` of a natural number below `2^255`; then
  -- sums are sums of naturals and both orders are the order of naturals.
  have hn : ∀ {a : Nat}, a < 2 ^ 255 → (BitVec.ofNat 256 a).toNat = a := fun h => by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hslt : ∀ {a b : Nat}, a < 2 ^ 255 → b < 2 ^ 255 →
      (BitVec.ofNat 256 a).slt (BitVec.ofNat 256 b) = decide (a < b) := fun ha hb => by
    rw [BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt (by rw [hn ha]; omega),
      BitVec.toInt_eq_toNat_of_lt (by rw [hn hb]; omega), hn ha, hn hb]
    simp
  have hadd : ∀ a b : Nat, BitVec.ofNat 256 a + BitVec.ofNat 256 b = BitVec.ofNat 256 (a + b) :=
    fun a b => (BitVec.ofNat_add a b).symm
  have hmul : ∀ a b : Nat, BitVec.ofNat 256 a * BitVec.ofNat 256 b = BitVec.ofNat 256 (a * b) :=
    fun a b => (BitVec.ofNat_mul a b).symm
  have hp1 : (4#256 + 0x40#256).toNat = 0x44 := by decide
  have hp2 : (4#256 + BitVec.ofNat 256 (0x60 + pl)).toNat = 0x64 + pl := by
    rw [hadd, hn (by omega)]; omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hsz, show 0x84 + pl + 32 * ni = (0x80 + pl + 32 * ni) + 4 by omega, ← hadd,
      BitVec.add_sub_cancel, hslt (by omega) (by omega)]
    simp; omega
  · simp only [ArgOk, h4, hp1, h44, hsz]
    refine ⟨by decide, ?_, by rw [hn (by omega)]; omega, ?_⟩
    · rw [hadd, hadd, hslt (by omega) (by omega)]; simp; omega
    · rw [hmul, hadd, hadd, hadd, hn (by omega), hn (by omega)]; omega
  · simp only [ArgOk, h24, hp2, hni, hsz]
    refine ⟨by rw [hn (by omega)]; omega, ?_, by rw [hn (by omega)]; omega, ?_⟩
    · rw [hadd, hadd, hslt (by omega) (by omega)]; simp; omega
    · rw [hmul, hadd, hadd, hadd, hn (by omega), hn (by omega)]; omega

end Midfall.Proofs.Lowering
