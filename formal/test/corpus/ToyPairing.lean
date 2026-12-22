import Midfall.Spec.Assumptions.TwoAdicity
import Midfall.Spec.Exclusions

/-!
# ToyPairing: a pairing in which the Reference verifier can be executed

## Purpose
`Reference.readMsgs` and `prepareMsgs` are stated for abstract groups with a pairing, and the
library has no executable BLS12-381 pairing. The facts about the read schedule do not depend on the
group, so the test runs the verifier over the scalar field itself: a point is its discrete
logarithm. Everything else (field, transcript, key, queries, multi-open) is the real code.

## Main definitions
* `Toy`: the additive group of `ZMod r`, written multiplicatively, with the pairing `a · b`.
* `toyCodec`: a point is its logarithm in 48 (or 128) big-endian bytes.
* `toyEnv`: the verifier's environment with this codec and BLS12-381's field constants.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
docs/adr/0004 (abstract groups); `Midfall/Reference/Common/Curve.lean`.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Assumptions

/-- The group: `ZMod r` under addition, written multiplicatively. -/
abbrev Toy := Multiplicative (ZMod r)

/-- It has `r` elements. -/
instance : PrimeOrderWith Toy r :=
  ⟨by rw [Nat.card_eq_of_bijective Multiplicative.toAdd Multiplicative.toAdd.bijective,
    Nat.card_zmod]⟩

/-- The scalar field acts by multiplication. -/
instance : Module (ZMod r) (Additive Toy) := inferInstanceAs (Module (ZMod r) (ZMod r))

/-- The pairing is the product of the logarithms. -/
def toyE : Additive Toy →ₗ[ZMod r] Additive Toy →ₗ[ZMod r] Additive Toy where
  toFun a :=
    { toFun := fun b => (show ZMod r from a) * (show ZMod r from b)
      map_add' := fun _ _ => mul_add (R := ZMod r) _ _ _
      map_smul' := fun _ _ => mul_left_comm (G := ZMod r) _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => add_mul (R := ZMod r) _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => mul_assoc (G := ZMod r) _ _ _

/-- The generators are the points of logarithm 1. -/
instance : AdmissiblePairing Toy Toy Toy where
  e := toyE
  g₁ := .ofAdd 1
  g₂ := .ofAdd 1
  hG₁ := by intro h; exact one_ne_zero (α := ZMod r) h
  hG₂ := by intro h; exact one_ne_zero (α := ZMod r) h
  hNonDeg := by intro h; exact one_ne_zero (α := ZMod r) ((mul_one (1 : ZMod r)).symm.trans h)
  decEqG₁ := inferInstanceAs (DecidableEq (ZMod r))
  decEqGₜ := inferInstanceAs (DecidableEq (ZMod r))

/-- Read a logarithm from `n` big-endian bytes; refused if it is not below `r`. -/
def toyRead (n : Nat) (b : Bytes) : Option Toy :=
  if b.size = n ∧ bytesToNatBE b < r then some (.ofAdd (bytesToNatBE b : ZMod r)) else none

/-- The codec: the logarithm, big-endian. -/
def toyCodec : G1Codec Toy where
  ofCompressed? := toyRead g1CompressedWidth
  toCompressed P := natToBytesBE (ZMod.val (Multiplicative.toAdd P)) g1CompressedWidth
  toEip P := natToBytesBE (ZMod.val (Multiplicative.toAdd P)) g1EipWidth
  ofEip? := toyRead g1EipWidth

/-- The environment: this codec, BLS12-381's field constants, no dummy queries. -/
def toyEnv : VerifierEnv r Toy Toy Toy where
  g1 := toyCodec
  field := frFc
  delta := frDelta
  dummyQueries := false

end Midfall.Corpus
