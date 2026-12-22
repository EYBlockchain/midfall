import Proto.Code.ExcB

/-!
# Proto.Code.ExcC: `scalar_inv` (a reverting modexp call) in a three-iteration loop

## Purpose
Pushes the helper `scalar_inv` of the deployed `Halo2VerifierFee12345B8.sol` (lines 322–340: zero
test, the six-word EIP-198 frame at `0x2600`, `if iszero(staticcall(…)) { revert(0, 0) }`,
`if iszero(eq(returndatasize(), 0x20)) { revert(0, 0) }`, `inv := mload(p)`) through the merged
code type, called from a synthetic loop that inverts three words in place:

```
for { let ptr := 0x6ce0 } lt(ptr, 0x6d40) { ptr := add(ptr, 0x20) } {
    let v := scalar_inv(mload(ptr))
    mstore(ptr, v)
}
```

The loop is not in the contract (the contract calls `scalar_inv` outside loops); it exercises
the site pass across iterations (iteration `j`'s call is site `j`) and a reverting call made
while the caller is not clean (allowed: a reverting call does not need the earlier failures
tested, it neither reads nor sets the failure ghost).

## Main definitions
* `excCL`: the layout: `xs` (`0x6ce0`, 3 words), `fr` (`0x2600`, 6 words: the frame).
* `siYul`, `excCYul`, `siI`, `excCIR`, `excCS0`.

## Main statements
* `si_erase`, `excC_erase`, `excC_ok` (kernel), `excC_sites`, `excC_ordinary`, `excC_mayFail`.

## Proof strategy
`rfl` / `decide +kernel`; the general theorems.

## Assumptions
As `Proto.Code.ExcA`.

## References
Deployed contract lines 322–340.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- The regions. -/
def excCRegion (r : RegionName) : Region :=
  if r = "xs" then ⟨0x6ce0, 3⟩
  else if r = "fr" then ⟨0x2600, 6⟩
  else ⟨0, 0⟩

/-- The layout. -/
def excCL : Layout where
  region := excCRegion
  bounded := by
    intro r
    simp only [excCRegion]
    by_cases h1 : r = "xs" <;> by_cases h2 : r = "fr" <;> simp [h1, h2]

section Yul

/-- Lines 322–340: the body of `function scalar_inv(x) -> inv`. -/
def siYul : List (Stmt EVM.Op) :=
  [.cond (yb .iszero [yv "x"]) [yrev],
   .letDecl ["p"] (some (yn 0x2600)),
   .exprStmt (yb .mstore [yb .add [yv "p", yn 0x00], yn 0x20]),
   .exprStmt (yb .mstore [yb .add [yv "p", yn 0x20], yn 0x20]),
   .exprStmt (yb .mstore [yb .add [yv "p", yn 0x40], yn 0x20]),
   .exprStmt (yb .mstore [yb .add [yv "p", yn 0x60], yv "x"]),
   .exprStmt (yb .mstore [yb .add [yv "p", yn 0x80], yb .sub [yn frMod, yn 2]]),
   .exprStmt (yb .mstore [yb .add [yv "p", yn 0xa0], yn frMod]),
   .cond (yb .iszero [yb .staticcall [yb .gas [], yn 0x05, yv "p", yn 0xc0, yv "p", yn 0x20]]) [yrev],
   .cond (yb .iszero [yb .eq [yb .returndatasize [], yn 0x20]]) [yrev],
   .assign ["inv"] (yb .mload [yv "p"])]

/-- The synthetic loop. -/
def excCYul : List (Stmt EVM.Op) :=
  [.forLoop [.letDecl ["ptr"] (some (yn 0x6ce0))] (yb .lt [yv "ptr", yn 0x6d40])
     [.assign ["ptr"] (yb .add [yv "ptr", yn 0x20])]
     [.letDecl ["v"] (some (.call "scalar_inv" [yb .mload [yv "ptr"]])),
      .exprStmt (yb .mstore [yv "ptr", yv "v"])]]

end Yul

/-- The helper table. -/
def excCF : Fns := [("scalar_inv", ⟨["x"], ["inv"], siYul⟩)]

/-- The context. -/
def excCC : Ctx := ⟨excCL, excCF, fun _ => none⟩

/-- `scalar_inv`'s body; its call is site `s`. -/
def siI (s : Nat) : List ACode :=
  [.guard (.op1 .iszero (av "x")),
   .letE "p" (al 0x2600),
   .store (aadd (av "p") (al 0x00)) "fr" 0 (al 0x20),
   .store (aadd (av "p") (al 0x20)) "fr" 1 (al 0x20),
   .store (aadd (av "p") (al 0x40)) "fr" 2 (al 0x20),
   .store (aadd (av "p") (al 0x60)) "fr" 3 (av "x"),
   .store (aadd (av "p") (al 0x80)) "fr" 4 (.op2 .sub (al frMod) (al 2)),
   .store (aadd (av "p") (al 0xa0)) "fr" 5 (al frMod),
   .callRevert s (cio 0x05 (av "p") "fr" 0 6 (av "p") "fr" 0 1),
   .assign "inv" (.load (av "p") "fr" 0)]

/-- Iteration `j`: invert `xs[j]`, the call is site `j`. -/
def invBody (j : Nat) : List ACode :=
  [.call true ["v"] "scalar_inv" [.load (av "ptr") "xs" j] (siI j),
   .store (av "ptr") "xs" j (av "v")]

/-- **The loop as an IR value.** -/
def excCIR : List ACode :=
  [.forN 3 [.letE "ptr" (al 0x6ce0)] (.op2 .lt (av "ptr") (al 0x6d40))
     (fun _ => [.assign "ptr" (aadd (av "ptr") (al 0x20))]) invBody]

/-- The start state: as `excAS0` (not clean, `success` a flag). -/
def excCS0 : SState := ⟨["success", "r"], [("r", BitVec.ofNat 256 frMod)], DSet.all, false, ["success"]⟩

/-- Erasure of the helper instance is the printed body. -/
theorem si_erase (s : Nat) : emitL excCC.OT (siI s) = siYul := rfl

/-- Erasure of the loop is the transcription. -/
theorem excC_erase : emitL excCC.OT excCIR = excCYul := rfl

/-- **The check accepts** (kernel evaluation). -/
theorem excC_ok : accepts (checkL excCC none excCS0 0 excCIR) = true := by decide +kernel

/-- The site pass: iteration `j`'s call is site `j`. -/
theorem excC_sites : sitesL excCIR 0 = some 3 := by decide +kernel

/-- **The loop, ordinary world**, by `holds_ordinary` alone. -/
theorem excC_ordinary (P : Precompiles) (gf : EvmState → U256) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (hF : FunsOk excCF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excCL env excCS0 σ V st) :
    ∃ R, TT funs V st (.stmts excCYul)
      (Post excCL env none 2 (semL excCC env (Oracle.ordinary P) excCIR V σ) R) := by
  obtain ⟨R, h⟩ := accepts_ok excC_ok
  refine ⟨R, ?_⟩
  rw [← excC_erase]
  exact holds_ordinary P gf excCC (fun _ _ h => by cases h) excCIR excCS0 R h 3 excC_sites env
    funs hF V σ st hI

/-- **The loop, may-fail world**, by `holds_mayFail` alone. -/
theorem excC_mayFail (P : Precompiles) (env : ExecEnv)
    (funs : FunEnv (DG (Proto.AC.mayFail P) ExternalGas.any)) (hF : FunsOk excCF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excCL env excCS0 σ V st) :
    ∃ R, TT funs V st (.stmts excCYul)
      (fun V' st' o => ∃ c, Post excCL env none 2
        (semL excCC env (Oracle.chosen P c) excCIR V σ) R V' st' o) := by
  obtain ⟨R, h⟩ := accepts_ok excC_ok
  refine ⟨R, ?_⟩
  rw [← excC_erase]
  exact holds_mayFail P excCC (fun _ _ h => by cases h) excCIR excCS0 R h 3 excC_sites env funs hF
    V σ st hI

end Proto.AC
