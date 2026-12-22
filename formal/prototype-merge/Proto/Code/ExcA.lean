import Proto.Code.Mono
import Proto.Code.Excerpt

/-!
# Proto.Code.ExcA: the verifier's tail, with its five precompile calls, through the code type

## Purpose
Pushes the last lines of the deployed `Halo2VerifierFee12345B8.sol` main body (lines 3426–3492:
the randomized batching of the KZG and accumulator pairings, two `G1MSM` and two `G1ADD` calls
guarded by `if success`, the `if iszero(success) { revert(0, 0) }` test, the final `ec_pairing`
call, and `return(RETURN_MPTR, 0x20)`) and the helper `ec_pairing` (lines 529–548, one
`PAIRING` call) through the merged code type: IR value, erasure against a hand transcription,
check (kernel-evaluated), site pass, and the three headline theorems applied with no lemma about
the excerpt:
* soundness in the ordinary world (both halves, round 3's form),
* soundness in the may-fail world (all runs, some choice of failing calls),
* failure monotonicity (a may-fail run that returns gives the ordinary runs' return).

## Main definitions
* `excAL`: the layout: `m` (`0x80`, 44 words: `RETURN_MPTR`, the batch buffer at `0x100`, the
  pairing scratch at `0x300`), `g2` (`G2_BASE_MPTR = 0x2900`, 16 words: the two G2 points),
  `acc` (`ACC_LHS_MPTR = 0x6be0`, 8 words: accumulator lhs, rhs), `pair` (`PAIRING_LHS_MPTR =
  0x6f20`, 8 words: pairing lhs, rhs).
* `ecpYul`, `excAYul`: the hand transcription of `ec_pairing` and of the tail.
* `ecpI`, `excAIR`: the IR values.
* `excAS0`: the static state at line 3426: `success`, `r` in scope, `r = FR_MODULUS` known, NOT
  clean, `success` a flag, every slot meaningful.

## Main statements
* `excA_erase`, `ecp_erase`: erasure is the hand transcription (`rfl`).
* `excA_ok`: the check accepts the tail (`decide +kernel`).
* `excA_sites`: the site pass numbers the five calls `0 … 4`.
* `excA_ordinary`, `excA_mayFail`, `excA_monotone`: the three theorems.

## Proof strategy
`rfl` / `decide +kernel` for the closed facts; the general theorems for the rest.

## Assumptions
The invariant at the start (`Inv excAL env excAS0 σ V st`); `FunsOk` for a function environment
holding `ec_pairing` as printed (`excAF_ok`). Constants of the contract are inlined as literals
(the compiled Yul has literals).

## References
Deployed contract lines 529–548 and 3426–3492; SPEC §3.3.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-! ### The layout -/

/-- The regions the tail touches. -/
def excARegion (r : RegionName) : Region :=
  if r = "m" then ⟨0x80, 44⟩
  else if r = "g2" then ⟨0x2900, 16⟩
  else if r = "acc" then ⟨0x6be0, 8⟩
  else if r = "pair" then ⟨0x6f20, 8⟩
  else ⟨0, 0⟩

/-- The tail's layout. -/
def excAL : Layout where
  region := excARegion
  bounded := by
    intro r
    simp only [excARegion]
    by_cases h1 : r = "m" <;> by_cases h2 : r = "g2" <;> by_cases h3 : r = "acc" <;>
      by_cases h4 : r = "pair" <;> simp [h1, h2, h3, h4]

/-- The domain tag `"pairing-batch-acc-kzg"`, left-aligned (line 3430). -/
def domTag : Nat := 0x70616972696e672d62617463682d6163632d6b7a670000000000000000

/-! ### Hand transcription of the printed Yul -/

section Yul

/-- `x := staticcall(gas(), A, inp, nin, out, nout)`, `x := and(x, eq(returndatasize(), nout))`. -/
def scFlagYul (x : String) (A : Nat) (inp : Expr EVM.Op) (nin : Nat) (out : Expr EVM.Op)
    (nout : Nat) : List (Stmt EVM.Op) :=
  [.assign [x] (yb .staticcall [yb .gas [], yn A, inp, yn nin, out, yn nout]),
   .assign [x] (yb .and [yv x, yb .eq [yb .returndatasize [], yn nout]])]

/-- Lines 529–548: the body of `function ec_pairing(success, lhs_mptr, rhs_mptr) -> ret`. -/
def ecpYul : List (Stmt EVM.Op) :=
  [.assign ["ret"] (yv "success"),
   .cond (yb .iszero [yv "ret"]) [.leave],
   .letDecl ["scratch"] (some (yn 0x0300)),
   .exprStmt (yb .mcopy [yv "scratch", yv "lhs_mptr", yn 0x80]),
   .exprStmt (yb .mcopy [yb .add [yv "scratch", yn 0x80], yn 0x2900, yn 0x100]),
   .exprStmt (yb .mcopy [yb .add [yv "scratch", yn 0x180], yv "rhs_mptr", yn 0x80]),
   .exprStmt (yb .mcopy [yb .add [yv "scratch", yn 0x200], yn 0x2a00, yn 0x100])] ++
  scFlagYul "ret" 0x0f (yv "scratch") 0x0300 (yv "scratch") 0x20 ++
  [.assign ["ret"] (yb .and [yv "ret", yb .mload [yv "scratch"]]),
   .cond (yb .iszero [yv "ret"]) [yrev],
   .assign ["ret"] (yn 1)]

/-- Lines 3426–3492 of the main body, comments dropped. -/
def excAYul : List (Stmt EVM.Op) :=
  [.block ([
     .letDecl ["batch_ptr"] (some (yn 0x0100)),
     .exprStmt (yb .mstore [yv "batch_ptr", yn domTag]),
     .exprStmt (yb .mcopy [yb .add [yv "batch_ptr", yn 0x20], yn 0x6fa0, yn 0x80]),
     .exprStmt (yb .mcopy [yb .add [yv "batch_ptr", yn 0xa0], yn 0x6f20, yn 0x80]),
     .exprStmt (yb .mcopy [yb .add [yv "batch_ptr", yn 0x0120], yn 0x6c60, yn 0x80]),
     .exprStmt (yb .mcopy [yb .add [yv "batch_ptr", yn 0x01a0], yn 0x6be0, yn 0x80]),
     .letDecl ["acc_pair_alpha"] (some (yb .mod [yb .keccak256 [yv "batch_ptr", yn 0x0220], yv "r"])),
     .cond (yb .iszero [yv "acc_pair_alpha"]) [.assign ["acc_pair_alpha"] (yn 1)],
     .exprStmt (yb .mcopy [yv "batch_ptr", yn 0x6c60, yn 0x80]),
     .exprStmt (yb .mstore [yb .add [yv "batch_ptr", yn 0x80], yv "acc_pair_alpha"]),
     .cond (yv "success") (scFlagYul "success" 0x0c (yv "batch_ptr") 0xa0 (yv "batch_ptr") 0x80),
     .exprStmt (yb .mcopy [yb .add [yv "batch_ptr", yn 0x80], yn 0x6fa0, yn 0x80]),
     .cond (yv "success") (scFlagYul "success" 0x0b (yv "batch_ptr") 0x0100 (yn 0x6fa0) 0x80),
     .exprStmt (yb .mcopy [yv "batch_ptr", yn 0x6be0, yn 0x80]),
     .exprStmt (yb .mstore [yb .add [yv "batch_ptr", yn 0x80], yv "acc_pair_alpha"]),
     .cond (yv "success") (scFlagYul "success" 0x0c (yv "batch_ptr") 0xa0 (yv "batch_ptr") 0x80),
     .exprStmt (yb .mcopy [yb .add [yv "batch_ptr", yn 0x80], yn 0x6f20, yn 0x80]),
     .cond (yv "success") (scFlagYul "success" 0x0b (yv "batch_ptr") 0x0100 (yn 0x6f20) 0x80)]),
   .cond (yb .iszero [yv "success"]) [yrev],
   .assign ["success"] (.call "ec_pairing" [yv "success", yn 0x6fa0, yn 0x6f20]),
   .exprStmt (yb .mstore [yn 0x80, yn 1]),
   .exprStmt (yb .ret [yn 0x80, yn 0x20])]

end Yul

/-! ### The helper table and the IR -/

/-- The helper table: `ec_pairing` as printed. -/
def excAF : Fns := [("ec_pairing", ⟨["success", "lhs_mptr", "rhs_mptr"], ["ret"], ecpYul⟩)]

/-- The tail's context: no hand-proved blocks. -/
def excAC : Ctx := ⟨excAL, excAF, fun _ => none⟩

/-- A call reading `inW` words at `inR[inI]` (address expression `inE`) and writing `outW` words
    at `outR[outI]` (address expression `outE`). -/
abbrev cio (A : Nat) (inE : AExpr) (inR : RegionName) (inI inW : Nat) (outE : AExpr)
    (outR : RegionName) (outI outW : Nat) : CallIO := ⟨A, inE, inR, inI, inW, outE, outR, outI, outW⟩

/-- `ec_pairing`'s body annotated at the tail's call site (`lhs_mptr = PAIRING_RHS_MPTR`,
    `rhs_mptr = PAIRING_LHS_MPTR`); its call is site `s`. -/
def ecpI (s : Nat) : List ACode :=
  [.assign "ret" (av "success"),
   .ifNZ (.op1 .iszero (av "ret")) [.leave],
   .letE "scratch" (al 0x0300),
   .copyM (av "scratch") "m" 20 (av "lhs_mptr") "pair" 4 4,
   .copyM (aadd (av "scratch") (al 0x80)) "m" 24 (al 0x2900) "g2" 0 8,
   .copyM (aadd (av "scratch") (al 0x180)) "m" 32 (av "rhs_mptr") "pair" 0 4,
   .copyM (aadd (av "scratch") (al 0x200)) "m" 36 (al 0x2a00) "g2" 8 8,
   .callFlag s "ret" (cio 0x0f (av "scratch") "m" 20 24 (av "scratch") "m" 20 1),
   .assign "ret" (.op2 .and (av "ret") (.load (av "scratch") "m" 20)),
   .guard (.op1 .iszero (av "ret")),
   .assign "ret" (al 1)]

/-- `if success { success := staticcall(…) … }` at site `s`. -/
def ifCall (s A : Nat) (inW : Nat) (outE : AExpr) (outR : RegionName) (outI : Nat) : ACode :=
  .ifNZ (av "success") [.callFlag s "success" (cio A (av "batch_ptr") "m" 4 inW outE outR outI 4)]

/-- **The tail as an IR value.** Batch buffer word `k` is `m[4 + k]`. -/
def excAIR : List ACode :=
  [.block [
     .letE "batch_ptr" (al 0x0100),
     .store (av "batch_ptr") "m" 4 (al domTag),
     .copyM (aadd (av "batch_ptr") (al 0x20)) "m" 5 (al 0x6fa0) "pair" 4 4,
     .copyM (aadd (av "batch_ptr") (al 0xa0)) "m" 9 (al 0x6f20) "pair" 0 4,
     .copyM (aadd (av "batch_ptr") (al 0x0120)) "m" 13 (al 0x6c60) "acc" 4 4,
     .copyM (aadd (av "batch_ptr") (al 0x01a0)) "m" 17 (al 0x6be0) "acc" 0 4,
     .letE "acc_pair_alpha" (.op2 .mod (.keccak (av "batch_ptr") (al 0x0220) "m" 4 17) (av "r")),
     .ifNZ (.op1 .iszero (av "acc_pair_alpha")) [.assign "acc_pair_alpha" (al 1)],
     .copyM (av "batch_ptr") "m" 4 (al 0x6c60) "acc" 4 4,
     .store (aadd (av "batch_ptr") (al 0x80)) "m" 8 (av "acc_pair_alpha"),
     ifCall 0 0x0c 5 (av "batch_ptr") "m" 4,
     .copyM (aadd (av "batch_ptr") (al 0x80)) "m" 8 (al 0x6fa0) "pair" 4 4,
     ifCall 1 0x0b 8 (al 0x6fa0) "pair" 4,
     .copyM (av "batch_ptr") "m" 4 (al 0x6be0) "acc" 0 4,
     .store (aadd (av "batch_ptr") (al 0x80)) "m" 8 (av "acc_pair_alpha"),
     ifCall 2 0x0c 5 (av "batch_ptr") "m" 4,
     .copyM (aadd (av "batch_ptr") (al 0x80)) "m" 8 (al 0x6f20) "pair" 0 4,
     ifCall 3 0x0b 8 (al 0x6f20) "pair" 0],
   .guard (.op1 .iszero (av "success")),
   .call false ["success"] "ec_pairing" [av "success", al 0x6fa0, al 0x6f20] (ecpI 4),
   .store (al 0x80) "m" 0 (al 1),
   .ret (al 0x80) "m" 0]

/-- The static state at line 3426: `success`, `r` in scope, `r = FR_MODULUS` known, not clean
    (calls earlier in the body may have failed untested), `success` a flag (every earlier call
    and-ed its result into it), every slot meaningful. -/
def excAS0 : SState := ⟨["success", "r"], [("r", BitVec.ofNat 256 frMod)], DSet.all, false, ["success"]⟩

/-! ### The closed facts -/

/-- **Erasure of the helper instance is the printed body** (at any site). -/
theorem ecp_erase (s : Nat) : emitL excAC.OT (ecpI s) = ecpYul := rfl

/-- **Erasure is the hand transcription.** -/
theorem excA_erase : emitL excAC.OT excAIR = excAYul := rfl

/-- **The check accepts the tail** (kernel evaluation). -/
theorem excA_ok : accepts (checkL excAC none excAS0 0 excAIR) = true := by
  decide +kernel

/-- **The site pass numbers the five calls `0 … 4`.** -/
theorem excA_sites : sitesL excAIR 0 = some 5 := by decide +kernel

/-- Lookup of `ec_pairing` in its scope. -/
theorem excAF_ok {c : ExternalCalls} {g : ExternalGas} (rest : FunEnv (DG c g)) :
    FunsOk excAF ((excAF.map fun p => (p.1, p.2.decl (c := c) (g := g))) :: rest) := by
  intro f sig h
  refine ⟨_, ?_, fun _ => rfl⟩
  simp only [lookupFun, find_decl excAF f sig h]

/-! ### The three theorems, applied -/

/-- **The tail in the ordinary world.** From any state described by `excAS0`, with `ec_pairing`
    declared as printed, every run of lines 3426–3492 (calls answering as `P`, `gas()` as `gf`)
    ends as the meaning at `Oracle.ordinary P` says (by `return` of the word `1`, or by
    `revert(0, 0)` exactly when the meaning rejects), and such a run exists. No lemma about the
    excerpt is used. -/
theorem excA_ordinary (P : Precompiles) (gf : EvmState → U256) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (hF : FunsOk excAF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excAL env excAS0 σ V st) :
    ∃ R, TT funs V st (.stmts excAYul)
      (Post excAL env none 2 (semL excAC env (Oracle.ordinary P) excAIR V σ) R) := by
  obtain ⟨R, h⟩ := accepts_ok excA_ok
  refine ⟨R, ?_⟩
  rw [← excA_erase]
  exact holds_ordinary P gf excAC (fun _ _ h => by cases h) excAIR excAS0 R h 5 excA_sites env
    funs hF V σ st hI

/-- **The tail in the may-fail world.** Every run in which any of the five calls may fail ends as
    the meaning says for some choice of failing calls; a run exists. -/
theorem excA_mayFail (P : Precompiles) (env : ExecEnv)
    (funs : FunEnv (DG (Proto.AC.mayFail P) ExternalGas.any)) (hF : FunsOk excAF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excAL env excAS0 σ V st) :
    ∃ R, TT funs V st (.stmts excAYul)
      (fun V' st' o => ∃ c, Post excAL env none 2
        (semL excAC env (Oracle.chosen P c) excAIR V σ) R V' st' o) := by
  obtain ⟨R, h⟩ := accepts_ok excA_ok
  refine ⟨R, ?_⟩
  rw [← excA_erase]
  exact holds_mayFail P excAC (fun _ _ h => by cases h) excAIR excAS0 R h 5 excA_sites env funs hF
    V σ st hI

/-- **Failure monotonicity for the tail.** If a run in the may-fail world returns the bytes `d`,
    then every ordinary run returns `d`, and one exists. By `failure_monotone_of_check` alone. -/
theorem excA_monotone (P : Precompiles) (gf : EvmState → U256) (env : ExecEnv)
    (funsMF : FunEnv (DG (Proto.AC.mayFail P) ExternalGas.any)) (hFmf : FunsOk excAF funsMF)
    (funsO : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (hFo : FunsOk excAF funsO)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excAL env excAS0 σ V st) (d : List UInt8)
    {V' : Vars} {st' : EvmState}
    (hrun : Step (DG (Proto.AC.mayFail P) ExternalGas.any) funsMF V st (.stmts excAYul)
      (.sres V' st' .halt))
    (hret : st'.halted = some (.ret, d)) :
    (∀ V'' st'' o, Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funsO V st (.stmts excAYul)
        (.sres V'' st'' o) → o = .halt ∧ st''.halted = some (.ret, d)) ∧
      ∃ V'' st'', Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funsO V st (.stmts excAYul)
        (.sres V'' st'' .halt) ∧ st''.halted = some (.ret, d) := by
  obtain ⟨R, h⟩ := accepts_ok excA_ok
  rw [← excA_erase] at hrun ⊢
  exact failure_monotone_of_check P gf excAC (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    OGhost.empty excAIR excAS0 R h 5 excA_sites env funsMF hFmf funsO hFo V σ st hI d hrun hret

end Proto.AC
