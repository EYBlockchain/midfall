import Proto.Code.Sound
import Proto.Blocks.ReadEvals
import Proto.Blocks.Check
import Proto.Blocks.Arith
import Proto.Ir.Examples

/-!
# Proto.Code.Instances: round 1's three blocks in the annotated code type

## Purpose
Re-derives round 1's blocks (1 arithmetic, 2 check, 3 the evaluation-reading loop with its real
header `for { let end := add(proof_cptr, 32n) } lt(proof_cptr, end) {} { … }`) as IR values of
the one code type: their erasure is round 1's code by `rfl`, the check accepts them (by `decide`
on concrete parameters), and the soundness theorem applies with no block-specific lemma.

## Main definitions
* `arithA`, `checkA`, `readEvalsA`: the three blocks as IR values.
* `ctx0`, `start0`: an empty helper/opaque table over a layout; the start state `r`, `proof_cptr`.

## Main statements
* `arithA_code`, `checkA_code`, `readEvalsA_code`: erasure equals round 1's code.
* `checkA_ok`, `readEvalsA_ok`, `arithA_ok`: the check accepts (example layout, concrete values).
* `readEvalsA_sound`: block 3's soundness, by `holds_of_check` alone.

## Proof strategy
`rfl` and `decide`; the soundness statement is an application of `holds_of_check`.

## Assumptions
None.

## References
Round 1: `Proto.Kernel.Instances`, `Proto.Blocks.ReadEvals`; SPEC §5.6.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- A context with no helpers and no hand-proved blocks. -/
def ctx0 (L : Layout) : Ctx := ⟨L, [], fun _ => none⟩

/-- The start state of round 1's blocks: `r` and `proof_cptr = cptr` in scope, `proof_cptr`
    known, every slot meaningful (round 1 also assumed the store describes memory); not clean and
    no flags (the blocks make no call, so nothing about failures is assumed). -/
def start0 (cptr : Nat) : SState :=
  ⟨Γ, [("proof_cptr", BitVec.ofNat 256 cptr)], DSet.all, false, []⟩

/-! ### Block 2: the check block -/

/-- Block 2: `{ let w := calldataload(off) if iszero(lt(w, r)) { revert(0, 0) } mstore(dst, w) }`. -/
def checkA (L : Layout) (off : Nat) (dst : RegionName × Nat) : List ACode :=
  [.block [.letE "w" (.cd (.lit off)), .guard (.op1 .iszero (.op2 .lt (.var "w") (.var "r"))),
    .store (.lit (L.addr dst.1 dst.2)) dst.1 dst.2 (.var "w")]]

/-- The erasure is round 1's block 2, verbatim. -/
theorem checkA_code (L : Layout) (off : Nat) (dst : RegionName × Nat) :
    emitL (ctx0 L).OT (checkA L off dst) = checkCode L off dst := rfl

/-- The check accepts block 2 on the example layout. -/
theorem checkA_ok : accepts (checkL (ctx0 exLayout) none (start0 0x64) 0 (checkA exLayout 4 ("out", 1))) = true := by
  decide

/-! ### Block 1: the arithmetic block

Round 1's `FExpr.toYul` prints a memory slot as `mload(<address>)`; in the code type the load's
address expression is a literal, so the IR needs the layout. -/

/-- Block 1's expressions, with the slot's address printed from the layout. -/
def _root_.Proto.FExpr.toAL (L : Layout) : FExpr → AExpr
  | .slot (.mem r i) => .load (.lit (L.addr r i)) r i
  | .slot (.var x) => .var x
  | .const c => .lit c
  | .add a b => .op3 .addmod (a.toAL L) (b.toAL L) (.var "r")
  | .mul a b => .op3 .mulmod (a.toAL L) (b.toAL L) (.var "r")

/-- Block 1: `{ mstore(dst, e) }`. -/
def arithA (L : Layout) (dst : RegionName × Nat) (e : FExpr) : List ACode :=
  [.block [.store (.lit (L.addr dst.1 dst.2)) dst.1 dst.2 (e.toAL L)]]

/-- A concrete block-1 expression: `addmod(mulmod(evals[0], evals[1], r), 5, r)`. -/
def exArith : FExpr := .add (.mul (.slot (.mem "evals" 0)) (.slot (.mem "evals" 1))) (.const 5)

/-- Erasing block 1's expressions gives round 1's printing. -/
theorem FExpr.toAL_toYul (L : Layout) : ∀ e : FExpr, (e.toAL L).toYul = e.toYul L
  | .slot (.mem _ _) | .slot (.var _) | .const _ => rfl
  | .add a b => by simp [FExpr.toAL, AExpr.toYul, FExpr.toYul, Op3.yul, FExpr.toAL_toYul L a,
      FExpr.toAL_toYul L b]
  | .mul a b => by simp [FExpr.toAL, AExpr.toYul, FExpr.toYul, Op3.yul, FExpr.toAL_toYul L a,
      FExpr.toAL_toYul L b]

/-- The erasure is round 1's block 1 inside braces, for every layout, slot and expression. -/
theorem arithA_code (L : Layout) (dst : RegionName × Nat) (e : FExpr) :
    emitL (ctx0 L).OT (arithA L dst e) = [.block (arithCode L dst e)] := by
  simp [arithA, emitL, ACode.emit, arithCode, AExpr.toYul, FExpr.toAL_toYul]

/-- The check accepts block 1 on the example layout. -/
theorem arithA_ok : accepts (checkL (ctx0 exLayout) none (start0 0x64) 0
    (arithA exLayout ("out", 0) exArith)) = true := by decide

/-! ### Block 3: the evaluation-reading loop, real header -/

/-- Iteration `i` of block 3's loop: reads `proof_cptr`, checks below `r`, stores at `reg[i]`. -/
def readBody (reg : RegionName) (i : Nat) : List ACode :=
  [.letE "eval" (.cd (.var "proof_cptr")),
   .guard (.op1 .iszero (.op2 .lt (.var "eval") (.var "r"))),
   .store (.var "eval_buf") reg i (.var "eval"),
   .assign "eval_buf" (.op2 .add (.var "eval_buf") (.lit 32)),
   .assign "proof_cptr" (.op2 .add (.var "proof_cptr") (.lit 32))]

/-- Block 3, with the real loop header `for { let end := add(proof_cptr, 32n) } … {}`. -/
def readEvalsA (L : Layout) (reg : RegionName) (n : Nat) : List ACode :=
  [.block [.letE "eval_buf" (.lit (L.addr reg 0)),
    .forN n [.letE "end" (.op2 .add (.var "proof_cptr") (.lit (32 * n)))]
      (.op2 .lt (.var "proof_cptr") (.var "end")) (fun _ => []) (readBody reg)]]

/-- The erasure is round 1's block 3, verbatim, for every layout, region and count. -/
theorem readEvalsA_code (L : Layout) (reg : RegionName) (n : Nat) :
    emitL (ctx0 L).OT (readEvalsA L reg n) = readEvalsCode L reg n := rfl

/-- The check accepts block 3 on the example layout (4 evaluations from calldata offset 0x64). -/
theorem readEvalsA_ok : accepts (checkL (ctx0 exLayout) none (start0 0x64) 0 (readEvalsA exLayout "evals" 4)) = true := by
  decide +kernel

/-- **Block 3's soundness, by the general theorem only.** From any state with the two
    long-lived variables (`proof_cptr = 0x64`) and memory described by the store, every run of
    round 1's block-3 code ends as the IR's meaning says (normally, or by revert exactly when an
    evaluation is not below `r`), and such a run exists; at every world and admissible oracle
    (the block makes no call, so the meaning does not depend on the oracle).

    No lemma about this block is used: the proof is `holds_of_check` applied to the check's
    acceptance. -/
theorem readEvalsA_sound (W : World) (ω : Oracle) (hω : W.Adm ω) (env : ExecEnv)
    (funs : FunEnv (DG W.calls W.gas)) (V : Vars) (σ : Store) (st : EvmState)
    (hI : Inv exLayout env (start0 0x64) σ V st) :
    ∃ R, TT funs V st (.stmts (readEvalsCode exLayout "evals" 4))
      (PostW W exLayout env none 2 (fun ω' => semL (ctx0 exLayout) env ω' (readEvalsA exLayout "evals" 4) V σ)
        R 0 0 ω) := by
  obtain ⟨R, h⟩ := accepts_ok readEvalsA_ok
  exact ⟨R, holds_of_check W (ctx0 exLayout) (fun _ _ h => by cases h) _ _ R h 0 rfl env funs
    (fun _ _ h => by cases h) V σ st ω hω hI⟩

end Proto.AC
