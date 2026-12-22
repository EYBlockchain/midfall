import CompPoly.Fields.BLS12_381.Basic
import Midfall.Reference.Common.Curve
import Midfall.Reference.Common.Codec
import Midfall.Reference.Exec.Arith

/-!
# Midfall.Spec.Assumptions.Pairing: the two BLS12-381 moduli

## Purpose
The one place where numbers specific to BLS12-381 enter the library: the scalar field modulus
`r` and the base field modulus `pBase`. Layer: Spec, named assumptions (SPEC §3). Everything
else is stated over an abstract `AdmissiblePairing` (`Midfall/Reference/Common/Curve.lean`),
because no Lean library has BLS12-381 (CompPoly has only the scalar field, ArkLib and Mathlib
have no pairing). Imported by the other files of `Spec/Assumptions/`, by
`Midfall/Reference/Exec/Accumulator.lean`, and by the conformance runner.

## Main definitions
* `r`: the scalar field modulus, taken from CompPoly's `BLS12_381.scalarFieldSize`.
* `pBase`: the base field modulus, a literal.
* `pBaseKats_ok`: a Boolean check that `pBase` and `r` have the expected size and residues.

## Main statements
* `fr_eq_compPoly`: the library's scalar field at `r` is CompPoly's `BLS12_381.ScalarField`,
  by `rfl`.

## Proof strategy
Not applicable (`rfl`).

## Assumptions
No hypothesis is introduced; the file fixes two numbers.
* `r` stands for the order of BLS12-381's G1 (the scalar field of Rust's `midnight_curves::Fq`,
  `curves/src/bls12_381/fq.rs:502-503`). It is CompPoly's definition, so the two cannot drift.
  If it were wrong, every statement instantiated at `r` would be about another field.
* `pBase` stands for the base field modulus of BLS12-381, the field EIP-2537 coordinates live
  in (EIP-2537, "Fine points and encoding of base elements"; Rust `curves/src/bls12_381/fp.rs:832`;
  the contract's `BLS_P_HI` and `BLS_P_MINUS_ONE_LO`,
  `proofs/solidity-verifier/templates/partials/verifier/Constants.sol:176-177`). If it were
  wrong, the coordinate range checks of the calldata decoder (`g1WordsOk`) and of the codec
  laws (`G1CodecLaws.eipShape`) would disagree with the contract and the precompiles.
The facts about these numbers that proofs need (primality of `pBase`, the two-adicity of `r`)
are in `BasePrime.lean` and `TwoAdicity.lean`.

## References
docs/SPEC.md §2.6; `CompPoly/Fields/BLS12_381/Basic.lean:22` in the CompPoly package; the Rust
and template lines above.
-/

namespace Midfall.Assumptions

open Midfall
open Midfall.Halo2

/-- The BLS12-381 scalar field modulus. Rust: `curves/src/bls12_381/fq.rs:502-503` (the scalar
    field is `midnight_curves::Fq`). Taken from CompPoly rather than restated, so the two cannot
    drift (`CompPoly/Fields/BLS12_381/Basic.lean:22`). -/
abbrev r : ℕ := BLS12_381.scalarFieldSize

-- CompPoly already provides `Fact (Nat.Prime scalarFieldSize)`

/-- Midfall's generic scalar field at the BLS12-381 modulus is definitionally
    CompPoly's `BLS12_381.ScalarField`: the library's own definition agrees with the
    ecosystem's. -/
theorem fr_eq_compPoly : (Fr r) = (BLS12_381.ScalarField) := rfl

/-- The BLS12-381 base field modulus p (the field EIP-2537 points' coordinates
    live in). CompPoly does not have it, so it is a literal here; it is the value of Rust's
    `curves/src/bls12_381/fp.rs:832`. A wrong p would make the padded-coordinate validity
    tests disagree with the contract and the precompiles. Used by the calldata decoder's
    `g1WordsOk`, by `G1CodecLaws.eipShape`, and by `BasePrime.lean`, which proves it prime. -/
def pBase : ℕ :=
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab

/-- A check on the two moduli: `pBase` has 381 bits, is 3 mod 4 and ends in `...ffffaaab`,
    as BLS12-381's base modulus does; `r` has 255 bits and is 1 mod 4. The generator agrees:
    `Constants.sol:176-177` renders p - 1 as `BLS_P_HI || BLS_P_MINUS_ONE_LO`, ending in
    `...ffffffffaaaa`. A modulus is not just a big number, and a transcription slip (or the
    modulus of another curve) is invisible to the eye. -/
-- A Boolean rather than a theorem: `decide` cannot reduce a 381-bit comparison in reasonable
-- time in the kernel, and `native_decide` is not used in this library. The `#guard` below
-- checks it when the file is compiled: the build fails on `false`.
def pBaseKats_ok : Bool :=
  pBase < 2 ^ 381 && pBase ≥ 2 ^ 380 && pBase % 4 = 3 &&
  -- the two BLS moduli share a 50-digit prefix; only the tails differ
  pBase % 0x100000000 = 0xffffaaab &&
  r < 2 ^ 255 && r ≥ 2 ^ 254 && r % 4 = 1

#guard pBaseKats_ok
end Midfall.Assumptions
