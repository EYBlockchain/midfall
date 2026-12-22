import Midfall.Examples.ExcC

/-!
# Midfall.Examples.Probe: flags survive a loop of helper calls that make no flag call

## Purpose
The probe for decision 1 of the production merge (flags across helper calls). After the loop of
`Midfall.Examples.ExcC`, which calls `scalar_inv` (a helper whose only precompile call reverts on
failure) three times, the caller makes a flag call guarded by its earlier flag:

```
for { let ptr := 0x6ce0 } lt(ptr, 0x6d40) { ptr := add(ptr, 0x20) } {
    let v := scalar_inv(mload(ptr))
    mstore(ptr, v)
}
if success {
    success := staticcall(gas(), 0x05, 0x2600, 0xc0, 0x2600, 0x20)
    success := and(success, eq(returndatasize(), 0x20))
}
```

The `if` body is clean only if `success` is still a flag after the loop. Round 4a's call rule
dropped every caller flag at each helper call, so it rejected this code; with
`callClean`/`callFlags` a call whose instance makes no flag call keeps
the caller's flags (minus the names it assigns), and the code is accepted.

## Main definitions
* `probeYul`, `probeIR`: the code, by hand as Yul and as an IR value.

## Main statements
* `probe_erase` (`rfl`), `probe_ok` (kernel), `probe_sites` (kernel).
* `probe_needs_flag` (kernel): from the same state with no flags the check rejects (the `if` body is
  then not clean), so acceptance does rest on the flag carried through the loop.
* `probe_ordinary`, `probe_mayFail`: soundness in the two worlds, by the general theorems only.

## Proof strategy
`rfl` / `decide +kernel`; `holds_ordinary`, `holds_mayFail`.

## Assumptions
As `Midfall.Examples.ExcC`.

## References
SPEC §5.4 (flags), §18.3. Synthetic code built from deployed contract lines 322–340 and the
flag-call shape of lines 443–525.
-/
set_option autoImplicit false

namespace Midfall.Examples
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- The code, transcribed by hand: `Midfall.Examples.ExcC`'s loop, then the guarded flag call. -/
def probeYul : List (Stmt EVM.Op) :=
  excCYul ++
  [.cond (yv "success")
    [.assign ["success"] (yb .staticcall [yb .gas [], yn 0x05, yn 0x2600, yn 0xc0, yn 0x2600,
        yn 0x20]),
     .assign ["success"] (yb .and [yv "success", yb .eq [yb .returndatasize [], yn 0x20]])]]

/-- The code as an IR value; the flag call is site 3 (the loop's calls are sites 0, 1, 2). -/
def probeIR : List ACode :=
  excCIR ++
  [.ifNZ (av "success") [.callFlag 3 "success" (cio 0x05 (al 0x2600) "fr" 0 6 (al 0x2600) "fr" 0
      1)]]

/-- Erasure is the transcription. -/
theorem probe_erase : emitL probeIR = probeYul := rfl

/-- **The check accepts the probe** from `excCS0` (`success` a flag; kernel evaluation). -/
theorem probe_ok : accepts (checkL excCC none excCS0 0 probeIR) = true := by decide +kernel

/-- **Without the flag, the check rejects**: the same code from the same state with no flags. -/
theorem probe_needs_flag :
    accepts (checkL excCC none { excCS0 with flags := [] } 0 probeIR) = false := by
  decide +kernel

/-- The site pass: four call sites. -/
theorem probe_sites : sitesL probeIR 0 = some 4 := by decide +kernel

/-- **The probe, ordinary world**, by `holds_ordinary` alone. -/
theorem probe_ordinary (P : Precompiles) (gf : EvmState → U256) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (hF : FunsOk excCF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excCL env excCS0 σ V st) :
    ∃ R, TT funs V st (.stmts probeYul)
      (Post excCL env none 2 (semL excCC env (Oracle.ordinary P) probeIR V σ) R) := by
  obtain ⟨R, h⟩ := accepts_ok probe_ok
  refine ⟨R, ?_⟩
  rw [← probe_erase]
  exact holds_ordinary P gf excCC probeIR excCS0 R h 4 probe_sites env
    funs hF V σ st hI

/-- **The probe, may-fail world**, by `holds_mayFail` alone. -/
theorem probe_mayFail (P : Precompiles) (env : ExecEnv)
    (funs : FunEnv (DG (Midfall.Ir.mayFail P) ExternalGas.any)) (hF : FunsOk excCF funs)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv excCL env excCS0 σ V st) :
    ∃ R, TT funs V st (.stmts probeYul)
      (fun V' st' o => ∃ c, Post excCL env none 2
        (semL excCC env (Oracle.chosen P c) probeIR V σ) R V' st' o) := by
  obtain ⟨R, h⟩ := accepts_ok probe_ok
  refine ⟨R, ?_⟩
  rw [← probe_erase]
  exact holds_mayFail P excCC probeIR excCS0 R h 4 probe_sites env funs
    hF V σ st hI

end Midfall.Examples
