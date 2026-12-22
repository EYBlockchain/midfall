import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Shell: the two assembly blocks outside the main one

## Purpose
The verifier contract has three assembly blocks. The main block of `verifyProof` is the subject of
the other files of this directory. This file has the two small ones:
* the **argument guard**, the first block of `verifyProof`: the two head words of the calldata must
  be the ones the canonical encoding of `(bytes, uint256[])` has, or the call reverts;
* the **probe**, the body of `require_eip2537_precompiles`, run once by the constructor: it executes
  `MCOPY` and calls three curve precompiles on zero inputs, and reverts if one is missing or
  answers in an unexpected way, so that the contract cannot be deployed where it could not work.
Both are decorated code like every block, so they can be printed and checked. The guard is part of
what the theorems are about (`Midfall.Spec.Artifacts.headCode`); the probe runs at deployment only
and no theorem mentions it. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `abiGuardPC`: the argument guard.
* `layoutGuardPC`: the guard of the `raised` layout, the first statement of its main block and of
  its probe.
* `ProbePlan`: the addresses and the length the probe uses. `probePC`: the probe (3 calls).
* `zeroLoop`, `requireInfinity`: the parts it repeats.

## Main statements
* `abiGuardPC_toACode`, `layoutGuardPC_toACode`: the guards with the decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

**What the probe does not test.** The verifier also calls the `modexp` precompile (`0x05`), which
the probe leaves out. All inputs are zero (the point at infinity, the scalar 0), so anything at
`0x0b` or `0x0c` that always returns 128 zero bytes passes.

## References
SPEC §2.1, §12. Templates, under `proofs/solidity-verifier/templates`:
`contracts/Halo2Verifier.sol:74-78` (guard; deployed lines 299–303),
`partials/verifier/PrecompileSmoke.sol:4-53` (probe; deployed lines 199–248). Region names:
`Midfall.Ir.Blocks.Regions`.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-! ### The argument guard -/

/-- **The argument guard** (`Halo2Verifier.sol:75-77`): revert unless the first head word is `0x40`
    (the proof starts right after the two head words) and the second, counted from the end of the
    4-byte selector, points at the number of public inputs, whose calldata position is
    `numInstanceC` (`NUM_INSTANCE_CPTR`). The assembly reads calldata at fixed positions; this is
    what makes those positions the arguments Solidity was given. The positions `0x04` and `0x24` and
    the value `0x40` are fixed by the ABI (`artifacts.rs:252-254`). -/
def abiGuardPC (numInstanceC : Nat) : List PCode :=
  [.ifNZ (.op1 .iszero (.op2 .and (.op2 .eq (.cd (ph 0x04)) (ph 0x40))
      (.op2 .eq (.cd (ph 0x24)) (.op2 .sub (pn "NUM_INSTANCE_CPTR" numInstanceC) (ph 0x04)))))
    [.revert0] false]

/-- The guard, decorations dropped: the value of `Midfall.Spec.Artifacts.headCode`. -/
theorem abiGuardPC_toACode (n : Nat) : toACodeL (abiGuardPC n) =
    [.ifNZ (.op1 .iszero (.op2 .and (.op2 .eq (.cd (.lit 0x04)) (.lit 0x40))
      (.op2 .eq (.cd (.lit 0x24)) (.op2 .sub (.lit n) (.lit 0x04))))) [.revert0]] := rfl

/-! ### The layout guard -/

/-- **The layout guard**: revert when the free-memory pointer is above `low`, the address where
    generated scratch starts (`TRANSCRIPT_MPTR`). solc may keep variables between `0x80` and the
    pointer; with this test they end at or below `low`, where no generated code reads or writes. Not
    in the Rust template: only the `raised` layout has it (SPEC §12.1; PLAN §3 decision 33). -/
def layoutGuardPC (low : Nat) : List PCode :=
  [.pre [c' "solc keeps variables that do not fit on the stack in memory below",
         c' "the free-memory pointer. Stop if they could reach the generated",
         c' "scratch, which starts at TRANSCRIPT_MPTR."]
     (.ifNZ (.op2 .gt (.load (ph 0x40) "fmp" 0) (pn "TRANSCRIPT_MPTR" low)) [.revert0] true)]

/-- The guard with the decorations dropped. -/
theorem layoutGuardPC_toACode (low : Nat) : toACodeL (layoutGuardPC low) =
    [.ifNZ (.op2 .gt (.load (.lit 0x40) "fmp" 0) (.lit low)) [.revert0]] := rfl

/-! ### The probe -/

/-- **What the probe is generated from.** -/
structure ProbePlan where
  /-- The address of the low scratch, which is word 0 of the region `out`
      (`memory.constructor_smoke_scratch_mptr`, `memory.rs:614-619`). -/
  scratch : Nat
  /-- The address of the scratch of the longest multiplication, which is word 0 of the region `inv`
      (`memory.constructor_g1msm_smoke_scratch_mptr`, `memory.rs:761-766`). -/
  msmScratch : Nat
  /-- The number of terms, a point and a scalar each, of the longest multi-scalar multiplication
      (`constructor_g1msm_smoke_input_bytes / 160`, `memory.rs:595-605`). -/
  msmTerms : Nat

/-- `for { let off := 0 } lt(off, 32·n) { off := add(off, 0x20) } { mstore(add(base, off), 0) }`:
    write 0 to the first `n` words of the region `r`, whose address is the variable `base`. -/
def zeroLoop (base : String) (r : RegionName) (n : Nat) : PCode :=
  .forN n [.letE "off" (pd 0)] (.op2 .lt (pv "off") (ph (32 * n)))
    (fun _ => [.assign "off" (padd (pv "off") (ph 0x20))])
    (fun i => [.store (padd (pv base) (pv "off")) r i (pd 0)]) .line

/-- `if or(or(…), or(…)) { revert(0, 0) }`: revert unless the four words at `scratch` are 0, the
    point at infinity. The offsets are written out in the template, not taken from its constants
    (`PrecompileSmoke.sol:26`, `:42`). -/
def requireInfinity : PCode :=
  let word := fun (i : Nat) => PExpr.load (padd (pv "scratch") (ph (32 * i))) "out" i
  .ifNZ (.op2 .or (.op2 .or (.load (pv "scratch") "out" 0) (word 1)) (.op2 .or (word 2) (word 3)))
    [.revert0] false

/-- **The probe** (`PrecompileSmoke.sol:5-52`), its calls numbered from `s`; three calls. In order:
    store a word, copy it with `MCOPY` and compare; zero `0x300` bytes, the longest of the low
    inputs; add infinity to infinity (`0x0b`); multiply `P.msmTerms` points at infinity by 0
    (`0x0c`), the length being the longest the contract will ever ask for; check the pairing of two
    pairs of points at infinity (`0x0f`), which must answer 1. Each call must also return exactly
    the expected number of bytes. -/
def probePC (P : ProbePlan) (s : Nat) : List PCode :=
  let scratch := pv "scratch"
  [.pre [c' "Scratch is reused for every runtime-prerequisite probe."]
     (.letE "scratch" (ph P.scratch)),
   -- the opcode
   .pre [.blank,
         c' "MCOPY must be available because the verifier uses it for",
         c' "proof-time point/scratch staging. Execute the opcode here so a",
         c' "non-Cancun fork fails during deployment instead of later proofs."]
     (.store scratch "out" 0 (ph 0x1234)),
   .copyM (padd scratch (ph 0x20)) "out" 1 scratch "out" 0 1 .hexEven,
   .ifNZ (.op1 .iszero (.op2 .eq (.load (padd scratch (ph 0x20)) "out" 1) (ph 0x1234)))
     [.revert0] true,
   .pre [.blank,
         c' "Start the EIP-2537 probes with the identity encoding for G1/G2:",
         c' "all-zero padded words."]
     (zeroLoop "scratch" "out" 24),
   -- the addition
   .pre [.blank,
         c' "G1ADD(identity, identity) -> identity, 128-byte return.",
         c' "This catches chains where the precompile is missing or returns a",
         c' "non-standard success shape."]
     (.callRevert s { addr := 0x0b, inE := scratch, inR := "out", inI := 0, inW := 8,
                      outE := scratch, outR := "out", outI := 0, outW := 4 }),
   requireInfinity,
   -- the longest multi-scalar multiplication
   .pre [.blank,
         c' "Worst-case generated G1MSM with all identity/zero terms ->",
         c' "identity, 128-byte return. This exercises the largest MSM input",
         c' "length rendered by this verifier instead of only a one-pair",
         c' "smoke call."]
     (.letE "msm_scratch" (ph P.msmScratch)),
   zeroLoop "msm_scratch" "inv" (5 * P.msmTerms),
   .pre [c' "The production verifier uses G1MSM both for commitments and as",
         c' "the subgroup validator for absorbed proof points."]
     (.callRevert (s + 1) { addr := 0x0c, inE := pv "msm_scratch", inR := "inv", inI := 0,
                            inW := 5 * P.msmTerms, outE := scratch, outR := "out", outI := 0,
                            outW := 4 }),
   requireInfinity,
   -- the pairing
   .pre [.blank,
         c' "PAIRING_CHECK([(identity_g1, identity_g2), (identity_g1, identity_g2)])",
         c' "-> true, 32-byte return. This matches the runtime two-pair KZG",
         c' "pairing input size and catches absent pairing precompiles,",
         c' "short return data, and obviously incompatible semantics."]
     (.callRevert (s + 2) { addr := 0x0f, inE := scratch, inR := "out", inI := 0, inW := 24,
                            outE := scratch, outR := "out", outI := 0, outW := 1 }),
   .ifNZ (.op1 .iszero (.op2 .eq (.load scratch "out" 0) (pd 1))) [.revert0] true]

end Midfall.Ir
