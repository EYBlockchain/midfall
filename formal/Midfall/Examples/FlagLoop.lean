import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Coverage.Seq
import Midfall.Ir.Blocks.Final

/-!
# Midfall.Examples.FlagLoop: a loop that keeps a failure flag, then `return`

## Purpose
Regression example for the cursor-loop rule's flag list (PLAN §3 decision 46,
`Midfall.Proofs.Coverage.Acc1.forCursorF`). The deployed verifier's precompile loops do not revert
at each failed call: they fold the failure into a flag, `success := and(success, …)`, and test the
flag once after the loop. The check accepts `return` only on a clean path, so the loop's triple must
carry "`success` is a flag" to its exit, for a symbolic number of iterations. This file proves that
the rule does so for a small loop of that shape, with symbolic count `n` and calldata pointer `p0`:

```yul
for { let end := add(ptr, 32·n) } lt(ptr, end) {} {
    mstore(0x2660, calldataload(ptr))
    if success {
        success := staticcall(gas(), 0x05, 0x2600, 0xc0, 0x2600, 0x20)
        success := and(success, eq(returndatasize(), 0x20))
    }
    ptr := add(ptr, 0x20)
}
if iszero(success) { revert(0, 0) }
mstore(RETURN_MPTR, 1)
return(RETURN_MPTR, 0x20)
```

The last two lines are the return block `Midfall.Ir.finalPC`. Layer: examples (SPEC §3).

| Slot | Use |
| --- | --- |
| `fr[0 … 5]` (`0x2600 …`) | the precompile frame, meaningful at the start |
| `fr[3]` | written each iteration: the calldata word at `ptr` |
| `fr[0]` | the precompile's answer |
| `out[0]` (`0x80`) | the returned word |

## Main definitions
* `flL`, `flC`: the layout (`fr` at `0x2600`, six words; `out` at `0x80`, one word) and the
  context (no helper).
* `flBody j`, `flLoop n`, `flP n`: iteration `j`, the loop, and the loop followed by the flag test
  and the return block.
* `flS p0`: the start state: `success` a flag (an earlier call's result), `ptr = p0`, the frame
  meaningful.

## Main statements
* `fl_body`: the exact check of iteration `j` from the rule's head bound.
* `fl_loop`: **the loop is accepted and ends with `success` still a flag**, for every `n`.
* `flP_accepts`: **the loop, the test and `return` are accepted**, for every `n` and `p0`.

## Proof strategy
`fl_loop` is `Acc1.forCursorF` with the flag list `["success"]`; its one obligation per iteration
is `fl_body`, an exact evaluation of the check (the slot sets are concrete and computed by
`decide`). The test `if iszero(success) { revert(0, 0) }` makes the path clean
(`check_guard_unknown`, `skipS`), and the return block is `Acc1.store_lit` and `Acc1.ret_lit`.

## Assumptions
`p0 + 32 n < 2^256` (the cursor comparison is exact).

## References
SPEC §5.8, §18.8; PLAN §3 decision 46. The return block is the deployed contract's lines
3489–3492 (`Midfall.Ir.finalPC`); the loop is a small model of the flag loops, not a printed
block.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Coverage

/-- The layout: `fr` (the precompile frame) at `0x2600` with six words, `out` at `0x80` with one;
    every other name the empty region. -/
def flL : Layout where
  region r := if r = .fr then ⟨0x2600, 6⟩ else if r = .out then ⟨0x80, 1⟩ else ⟨0, 0⟩
  bounded r := by
    by_cases h : r = .fr
    · simp [h]
    · by_cases h' : r = .out <;> simp [h, h']

/-- The context: `flL`, no helper. -/
def flC : Ctx := ⟨flL, []⟩

/-- The precompile call of an iteration: six words at `fr[0]` to `modexp`, one word back. -/
abbrev flIO : CallIO := cio 0x05 (al 0x2600) .fr 0 6 (al 0x2600) .fr 0 1

/-- Iteration `j`: copy the calldata word at `ptr` into `fr[3]`; if no call has failed yet, call
    the precompile (site `j`) into `success`; advance `ptr`. -/
def flBody (j : Nat) : List ACode :=
  [.store (al 0x2660) .fr 3 (.cd (av "ptr")),
   .ifNZ (av "success") [.callFlag j "success" flIO],
   .assign "ptr" (aadd (av "ptr") (al 0x20))]

/-- The loop over `n` calldata words from `ptr`. -/
def flLoop (n : Nat) : ACode :=
  .forN n [.letE "end" (.op2 .add (.var "ptr") (.lit (32 * n)))]
    (.op2 .lt (.var "ptr") (.var "end")) (fun _ => []) flBody

/-- The loop, the flag test, and the return block (`RETURN_MPTR = 0x80`). -/
def flP (n : Nat) : List ACode :=
  flLoop n :: ACode.guard (.op1 .iszero (av "success")) :: toACodeL (finalPC 0x80)

/-- The frame's six words meaningful (written before the loop). -/
def flD : DSet := DSet.all.write flL .fr 0 6

/-- The start state: `success` and `ptr` in scope, `ptr = p0`, the frame meaningful; a failure
    may be pending, recorded in the flag `success`. -/
def flS (p0 : Nat) : SState :=
  { ns := ["success", "ptr"], K := [("ptr", BitVec.ofNat 256 p0)], D := flD, clean := false,
    flags := ["success"] }

/-- The names the loop changes. -/
def flN : List String := ["success", "ptr"]

/-- The rule's head bound for this loop. -/
abbrev flQ (n p0 j : Nat) : SState :=
  cursorQ (flS p0) "ptr" "end" p0 32 n flN (fun _ => []) (fun _ => flD) ["success"] j

/-- Writing a frame word, or the answer word, keeps the frame meaningful; and joining the frame
    with itself is the frame (computed). -/
theorem flD_write3 : flD.write flL .fr 3 1 = flD := by decide +kernel
/-- See `flD_write3`. -/
theorem flD_write0 : flD.write flL .fr 0 1 = flD := by decide +kernel
/-- See `flD_write3`. -/
theorem flD_join : flD.join flD = flD := by decide +kernel

/-- The precompile call's slot checks hold whenever the frame is meaningful. -/
theorem fl_io (ns : List String) (K : List (String × U256)) (cl : Bool) (fl : List String) :
    ioOk flL { ns := ns, K := K, D := flD, clean := cl, flags := fl } flIO = true := by
  have h6 : ((List.range 6).all fun j => DSet.has flL flD .fr (0 + j)) = true := by decide +kernel
  have h1 : ((List.range 1).all fun j => DSet.has flL flD .fr (0 + j)) = true := by decide +kernel
  simp only [ioOk, AExpr.ok, AExpr.stat, Bool.true_and, h6, h1]
  simp [flL, Layout.addr, Layout.isRom, Layout.isTab, CallIO.lenE, AExpr.ok, AExpr.stat]

/-- **The check of iteration `j`, exactly**, from the rule's head bound: the frame stays
    meaningful, `ptr` advances by 32, `success` is still a flag and the path is not clean. -/
theorem fl_body (n p0 j : Nat) :
    (ACode.block (flBody j)).check flC none (flQ n p0 j) = .ok
      ⟨some
        { ns := ["end", "success", "ptr"],
          K := [("ptr", BitVec.ofNat 256 (p0 + 32 * j) + 0x20#256),
            ("end", BitVec.ofNat 256 (p0 + 32 * n))],
          D := flD, clean := false, flags := ["success"] },
        none⟩ := by
  -- Strategy: unfold the check statement by statement; the slot facts are the computed
  -- `flD_write3`, `flD_write0`, `flD_join`, `fl_io`; the known values by `simp`.
  have hs3 : slotOk flL .fr 3 = true := by decide
  have ha3 : BitVec.ofNat 256 (flL.addr .fr 3) = BitVec.ofNat 256 0x2660 := by decide
  have hvf : ∀ y, flL.varFree y = true := fun _ => rfl
  have hro : ∀ q, flL.isRom q = false := fun _ => rfl
  simp [ACode.check, checkL, flBody, flC, cursorQ, flS, flN, keepK, AExpr.ok, AExpr.stat, hs3,
    ha3, flD_write3, atE, bindE, exitBlock, exitTo, bodyS, skipS, skipClean, isFlagE, joinO,
    joinS, look_cons, fl_io, kset, setFlag, CallIO.after, flD_write0, kjoin, fjoin, Op2.eval,
    Except.map, flD_join, hvf, hro]

/-- **The flag loop is accepted for every `n`, and `success` is still a flag at its exit**: from
    every state above `flS p0`, the check accepts the loop, and a normal exit is above a state
    that is not clean but has `success` as a flag.

    Hypothesis: `hov`, the cursor comparison is exact.

    What it does not say: that no call failed (only that a failure, if any, is recorded in
    `success`).

    Used by `flP_accepts`. -/
theorem fl_loop (n p0 : Nat) (hov : p0 + 32 * n < 2 ^ 256) :
    Acc1 flC none (flS p0) (flLoop n)
      { ns := ["success", "ptr"], K := scopeK ["success", "ptr"] (flQ n p0 n).K, D := flD,
        clean := false, flags := ["success"] } := by
  -- Strategy: `Acc1.forCursorF` with the flag list `["success"]`; the iteration by `fl_body`.
  refine Acc1.forCursorF (S := flS p0) "ptr" "end" p0 32 flN
    (fun _ => []) (fun _ => flD) ["success"] flBody (fun i => ?_) (by simp [flS]) (by simp [flS])
    rfl (by simp [flS, look_cons]) hov (by decide) (fun _ _ h => by cases h) (fun _ h => by cases h)
    (DLe.refl _ _) (fun j y hy => ?_) (fun y hy => by simp_all [flS]) (fun j _ => ?_)
  · rw [show emitL (flBody i) = emitL (flBody 0) from rfl]
    decide +kernel
  · simp only [flBody, assignsL, ACode.assigns, List.append_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> decide
  · refine ⟨_, fl_body n p0 j, rfl, ?_, ?_, DLe.refl _ _, Or.inr ⟨rfl, fun y hy => hy⟩⟩
    · simp [look_cons, BitVec.ofNat_add_ofNat, Nat.mul_add, Nat.add_assoc]
    · intro _ h; cases h

/-- **The flag loop, the flag test and `return` are accepted**, for every number of iterations
    `n` and calldata pointer `p0`.

    In words: from every state above `flS p0` (in particular from a clean one), the check accepts
    the loop that folds each precompile call's failure into `success`, then
    `if iszero(success) { revert(0, 0) }`, then `mstore(RETURN_MPTR, 1)` and `return`; every run
    ends in `return` or a revert.

    Hypothesis: `hov`, the cursor comparison is exact.

    What it does not say: anything about the meaning; and it needs the flag list: from the flag-free
    rule (`Acc1.forCursor`) the exit would not record `success` as a flag, the test would not make
    the path clean, and `return` would be rejected. -/
theorem flP_accepts (n p0 : Nat) (hov : p0 + 32 * n < 2 ^ 256) (T : SState) :
    Acc flC none (flS p0) (flP n) T := by
  -- Strategy: `fl_loop`; the test by `check_guard_unknown` (the flag makes the skip path clean);
  -- the return block by `Acc1.store_lit` and `Acc1.ret_lit`.
  refine Acc.cons (fl_loop n p0 hov) (Acc.cons (Acc1.of_check ⟨_, check_guard_unknown
    (by simp [AExpr.ok]) (by simp [AExpr.stat, cursorQ, flS, scopeK, look_cons, keepK, flN]), rfl,
      SLe.refl _ _⟩) (Acc.cons (Acc1.store_lit (by decide) (by decide) rfl)
    (Acc.cons (T1 := T) (Acc1.ret_lit ?_ (by decide) (by decide) ?_) (Acc.nil (SLe.refl _ _)))))
  · simp [stPost, skipS, skipClean, isFlagE]
  · exact (DSet.has_write_iff ..).mpr (Or.inl ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩)

end Midfall.Examples
