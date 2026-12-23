import Midfall.Examples.ExcA

/-!
# Midfall.Examples.ExcB

## Purpose
Pushes the helper `batch_invert` of the deployed `Halo2VerifierFee12345B8.sol` (lines 443–525),
which makes its `modexp` call through the flag shape (`ret := staticcall(…)`,
`ret := and(ret, eq(returndatasize(), 0x20))`) and returns the flag, through the merged code type,
called on a statically known range of three words (`X_N_MPTR … +0x60`, scratch
`BATCH_INV_SCRATCH_MPTR`) by a caller written as at line 1262: the call, a read of the inverted
words BEFORE the test (as lines 1266ff do), then `if iszero(success) { revert(0, 0) }`.

## Main definitions
* `excBL`: the layout: `xn` (`X_N_MPTR = 0x6ce0`, 3 words), `scr`
  (`BATCH_INV_SCRATCH_MPTR = 0xa1e0`, 7 words: one prefix product, then the 6-word modexp frame).
* `biYul`, `excBYul`: hand transcriptions of the helper and of the caller.
* `biI`, `excBIR`: the IR values. The single-element fast path (lines 462–479) and the
  reversed-range branch are dead on this range (their conditions are statically false); they are
  annotated but not checked (the check follows the known branch).
* `excBS0`: the caller's start state (`success`, `r`; `r` known; not clean; `success` a flag).

## Main statements
* `bi_erase`, `excB_erase`, `excB_ok` (kernel), `excB_sites`.
* `excB_ordinary`, `excB_mayFail`: soundness in the two worlds, by the general theorems.

## Proof strategy
`rfl` / `decide +kernel`; the general theorems.

## Assumptions
As `Midfall.Examples.ExcA`.

## References
Deployed contract lines 443–525 and 1248–1314. Transcribed from prototype round 4a,
`Proto/Code/ExcB.lean`.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- The regions `batch_invert` touches on this range. -/
def excBRegion (r : RegionName) : Region :=
  if r = .ex "xn" then ⟨0x6ce0, 3⟩
  else if r = .ex "scr" then ⟨0xa1e0, 7⟩
  else ⟨0, 0⟩

/-- The layout. -/
def excBL : Layout where
  region := excBRegion
  bounded := by
    intro r
    simp only [excBRegion]
    by_cases h1 : r = .ex "xn" <;> by_cases h2 : r = .ex "scr" <;> simp [h1, h2]

/-! ### Hand transcription -/

section Yul

/-- The six `mstore`s of a modexp frame at `p` for base `x` and modulus `r`. -/
def frameYul (p x : String) : List (Stmt EVM.Op) :=
  [.exprStmt (yb .mstore [yb .add [yv p, yn 0x00], yn 0x20]),
   .exprStmt (yb .mstore [yb .add [yv p, yn 0x20], yn 0x20]),
   .exprStmt (yb .mstore [yb .add [yv p, yn 0x40], yn 0x20]),
   .exprStmt (yb .mstore [yb .add [yv p, yn 0x60], yv x]),
   .exprStmt (yb .mstore [yb .add [yv p, yn 0x80], yb .sub [yv "r", yn 2]]),
   .exprStmt (yb .mstore [yb .add [yv p, yn 0xa0], yv "r"])]

/-- Lines 443–525: the body of
    `function batch_invert(success, mptr_start, mptr_end, scratch_mptr, r) -> ret`. -/
def biYul : List (Stmt EVM.Op) :=
  [.assign ["ret"] (yv "success"),
   .cond (yb .iszero [yv "ret"]) [.leave],
   .cond (yb .lt [yv "mptr_end", yv "mptr_start"]) [.assign ["ret"] (yn 0), .leave],
   .letDecl ["count_bytes"] (some (yb .sub [yv "mptr_end", yv "mptr_start"])),
   .cond (yb .iszero [yv "count_bytes"]) [.leave],
   .cond (yb .eq [yv "count_bytes", yn 0x20])
     ([.letDecl ["x"] (some (yb .mload [yv "mptr_start"])),
       .cond (yb .iszero [yv "x"]) [.assign ["ret"] (yn 0), .leave],
       .letDecl ["single_scratch"] (some (yv "scratch_mptr"))] ++
      frameYul "single_scratch" "x" ++
      scFlagYul "ret" 0x05 (yv "single_scratch") 0xc0 (yv "single_scratch") 0x20 ++
      [.cond (yv "ret") [.exprStmt (yb .mstore [yv "mptr_start", yb .mload [yv "single_scratch"]])],
       .leave]),
   .letDecl ["gp_mptr"] (some (yv "scratch_mptr")),
   .letDecl ["gp"] (some (yb .mload [yv "mptr_start"])),
   .letDecl ["mptr"] (some (yb .add [yv "mptr_start", yn 0x20])),
   .forLoop [] (yb .lt [yv "mptr", yb .sub [yv "mptr_end", yn 0x20]]) []
     [.assign ["gp"] (yb .mulmod [yv "gp", yb .mload [yv "mptr"], yv "r"]),
      .exprStmt (yb .mstore [yv "gp_mptr", yv "gp"]),
      .assign ["mptr"] (yb .add [yv "mptr", yn 0x20]),
      .assign ["gp_mptr"] (yb .add [yv "gp_mptr", yn 0x20])],
   .assign ["gp"] (yb .mulmod [yv "gp", yb .mload [yv "mptr"], yv "r"]),
   .cond (yb .iszero [yv "gp"]) [.assign ["ret"] (yn 0), .leave]] ++
  frameYul "gp_mptr" "gp" ++
  scFlagYul "ret" 0x05 (yv "gp_mptr") 0xc0 (yv "gp_mptr") 0x20 ++
  [.letDecl ["all_inv"] (some (yb .mload [yv "gp_mptr"])),
   .letDecl ["first_mptr"] (some (yv "mptr_start")),
   .letDecl ["second_mptr"] (some (yb .add [yv "first_mptr", yn 0x20])),
   .assign ["gp_mptr"] (yb .sub [yv "gp_mptr", yn 0x20]),
   .forLoop [] (yb .lt [yv "second_mptr", yv "mptr"]) []
     [.letDecl ["inv"] (some (yb .mulmod [yv "all_inv", yb .mload [yv "gp_mptr"], yv "r"])),
      .assign ["all_inv"] (yb .mulmod [yv "all_inv", yb .mload [yv "mptr"], yv "r"]),
      .exprStmt (yb .mstore [yv "mptr", yv "inv"]),
      .assign ["mptr"] (yb .sub [yv "mptr", yn 0x20]),
      .assign ["gp_mptr"] (yb .sub [yv "gp_mptr", yn 0x20])],
   .letDecl ["inv_first"] (some (yb .mulmod [yv "all_inv", yb .mload [yv "second_mptr"], yv "r"])),
   .letDecl ["inv_second"] (some (yb .mulmod [yv "all_inv", yb .mload [yv "first_mptr"], yv "r"])),
   .exprStmt (yb .mstore [yv "first_mptr", yv "inv_first"]),
   .exprStmt (yb .mstore [yv "second_mptr", yv "inv_second"])]

/-- The caller, as at line 1262 (three elements): the end pointer, the call, a read of the first
    inverted word before the test, the test. -/
def excBYul : List (Stmt EVM.Op) :=
  [.letDecl ["mptr_end"] (some (yb .add [yn 0x6ce0, yn 0x40])),
   .assign ["success"] (.call "batch_invert"
     [yv "success", yn 0x6ce0, yb .add [yv "mptr_end", yn 0x20], yn 0xa1e0, yv "r"]),
   .letDecl ["l_last"] (some (yb .mload [yn 0x6ce0])),
   .cond (yb .iszero [yv "success"]) [yrev]]

end Yul

/-! ### The IR -/

/-- The helper table. -/
def excBF : Fns :=
  [("batch_invert", ⟨["success", "mptr_start", "mptr_end", "scratch_mptr", "r"], ["ret"], biYul⟩)]

/-- The context. -/
def excBC : Ctx := ⟨excBL, excBF⟩

/-- The six stores of a modexp frame at `p` (region `R`, first word `i`) for base `x`. -/
def frameI (p x : String) (R : RegionName) (i : Nat) : List ACode :=
  [.store (aadd (av p) (al 0x00)) R i (al 0x20),
   .store (aadd (av p) (al 0x20)) R (i + 1) (al 0x20),
   .store (aadd (av p) (al 0x40)) R (i + 2) (al 0x20),
   .store (aadd (av p) (al 0x60)) R (i + 3) (av x),
   .store (aadd (av p) (al 0x80)) R (i + 4) (.op2 .sub (av "r") (al 2)),
   .store (aadd (av p) (al 0xa0)) R (i + 5) (av "r")]

/-- Iteration `j` of the forward pass: element `1 + j`, prefix product to `scr[j]`. -/
def fwdI (j : Nat) : List ACode :=
  [.assign "gp" (.op3 .mulmod (av "gp") (.load (av "mptr") (.ex "xn") (1 + j)) (av "r")),
   .store (av "gp_mptr") (.ex "scr") j (av "gp"),
   .assign "mptr" (aadd (av "mptr") (al 0x20)),
   .assign "gp_mptr" (aadd (av "gp_mptr") (al 0x20))]

/-- The (single) iteration of the backward pass: element 2, prefix product `scr[0]`. -/
def bwdI : List ACode :=
  [.letE "inv" (.op3 .mulmod (av "all_inv") (.load (av "gp_mptr") (.ex "scr") 0) (av "r")),
   .assign "all_inv" (.op3 .mulmod (av "all_inv") (.load (av "mptr") (.ex "xn") 2) (av "r")),
   .store (av "mptr") (.ex "xn") 2 (av "inv"),
   .assign "mptr" (.op2 .sub (av "mptr") (al 0x20)),
   .assign "gp_mptr" (.op2 .sub (av "gp_mptr") (al 0x20))]

/-- `batch_invert`'s body annotated for the range `xn[0..2]`, scratch `scr`; the dead fast path's
    call is site `s`, the live call site `s + 1`. -/
def biI (s : Nat) : List ACode :=
  [.assign "ret" (av "success"),
   .ifNZ (.op1 .iszero (av "ret")) [.leave],
   .ifNZ (.op2 .lt (av "mptr_end") (av "mptr_start")) [.assign "ret" (al 0), .leave],
   .letE "count_bytes" (.op2 .sub (av "mptr_end") (av "mptr_start")),
   .ifNZ (.op1 .iszero (av "count_bytes")) [.leave],
   .ifNZ (.op2 .eq (av "count_bytes") (al 0x20))
     ([.letE "x" (.load (av "mptr_start") (.ex "xn") 0),
       .ifNZ (.op1 .iszero (av "x")) [.assign "ret" (al 0), .leave],
       .letE "single_scratch" (av "scratch_mptr")] ++
      frameI "single_scratch" "x" (.ex "scr") 0 ++
      [.callFlag s "ret"
         (cio 0x05 (av "single_scratch") (.ex "scr") 0 6 (av "single_scratch") (.ex "scr") 0 1),
       .ifNZ (av "ret")
         [.store (av "mptr_start") (.ex "xn") 0 (.load (av "single_scratch") (.ex "scr") 0)],
       .leave]),
   .letE "gp_mptr" (av "scratch_mptr"),
   .letE "gp" (.load (av "mptr_start") (.ex "xn") 0),
   .letE "mptr" (aadd (av "mptr_start") (al 0x20)),
   .forN 1 [] (.op2 .lt (av "mptr") (.op2 .sub (av "mptr_end") (al 0x20))) (fun _ => []) fwdI,
   .assign "gp" (.op3 .mulmod (av "gp") (.load (av "mptr") (.ex "xn") 2) (av "r")),
   .ifNZ (.op1 .iszero (av "gp")) [.assign "ret" (al 0), .leave]] ++
  frameI "gp_mptr" "gp" (.ex "scr") 1 ++
  [.callFlag (s + 1) "ret" (cio 0x05 (av "gp_mptr") (.ex "scr") 1 6 (av "gp_mptr") (.ex "scr") 1 1),
   .letE "all_inv" (.load (av "gp_mptr") (.ex "scr") 1),
   .letE "first_mptr" (av "mptr_start"),
   .letE "second_mptr" (aadd (av "first_mptr") (al 0x20)),
   .assign "gp_mptr" (.op2 .sub (av "gp_mptr") (al 0x20)),
   .forN 1 [] (.op2 .lt (av "second_mptr") (av "mptr")) (fun _ => []) (fun _ => bwdI),
   .letE "inv_first" (.op3 .mulmod (av "all_inv") (.load (av "second_mptr") (.ex "xn") 1) (av "r")),
   .letE "inv_second" (.op3 .mulmod (av "all_inv") (.load (av "first_mptr") (.ex "xn") 0) (av "r")),
   .store (av "first_mptr") (.ex "xn") 0 (av "inv_first"),
   .store (av "second_mptr") (.ex "xn") 1 (av "inv_second")]

/-- **The caller as an IR value.** -/
def excBIR : List ACode :=
  [.letE "mptr_end" (aadd (al 0x6ce0) (al 0x40)),
   .call false ["success"] "batch_invert"
     [av "success", al 0x6ce0, aadd (av "mptr_end") (al 0x20), al 0xa1e0, av "r"] (biI 0),
   .letE "l_last" (.load (al 0x6ce0) (.ex "xn") 0),
   .guard (.op1 .iszero (av "success"))]

/-- The caller's start state: as `excAS0` (not clean, `success` a flag). -/
def excBS0 : SState :=
  { ns := ["success", "r"], K := [("r", BitVec.ofNat 256 frMod)], D := DSet.all, clean := false,
    flags := ["success"] }

/-! ### The closed facts and the theorems -/

/-- Erasure of the helper instance is the printed body. -/
theorem bi_erase (s : Nat) : emitL (biI s) = biYul := rfl

/-- Erasure of the caller is the transcription. -/
theorem excB_erase : emitL excBIR = excBYul := rfl

/-- **The check accepts** (kernel evaluation). -/
theorem excB_ok : accepts (checkL excBC none excBS0 0 excBIR) = true := by decide +kernel

/-- The site pass: the dead fast-path call is site 0, the live call site 1. -/
theorem excB_sites : sitesL excBIR 0 = some 2 := by decide +kernel

/-- **`batch_invert` on three elements, ordinary world**, by `holds_ordinary` alone. -/
theorem excB_ordinary (P : Precompiles) (gf : EvmState → U256) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (hF : FunsOk excBF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excBL env excBS0 σ V st) :
    ∃ R, TT funs V st (.stmts excBYul)
      (Post excBL env none 2 (semL excBC env (Oracle.ordinary P) excBIR V σ) R) := by
  obtain ⟨R, h⟩ := accepts_ok excB_ok
  refine ⟨R, ?_⟩
  rw [← excB_erase]
  exact holds_ordinary P gf excBC excBIR excBS0 R h 2 excB_sites env
    funs hF V σ st hI

/-- **`batch_invert` on three elements, may-fail world**, by `holds_mayFail` alone. -/
theorem excB_mayFail (P : Precompiles) (env : ExecEnv)
    (funs : FunEnv (DG (Midfall.Ir.mayFail P) ExternalGas.any)) (hF : FunsOk excBF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excBL env excBS0 σ V st) :
    ∃ R, TT funs V st (.stmts excBYul)
      (fun V' st' o => ∃ c, Post excBL env none 2
        (semL excBC env (Oracle.chosen P c) excBIR V σ) R V' st' o) := by
  obtain ⟨R, h⟩ := accepts_ok excB_ok
  refine ⟨R, ?_⟩
  rw [← excB_erase]
  exact holds_mayFail P excBC excBIR excBS0 R h 2 excB_sites env funs hF
    V σ st hI

end Midfall.Examples
