import AtePairing
import ToyPairing
import Conformance.Bls12_381
import Midfall.Spec.Setting

/-!
# Curves: the setting of the theorems, computed with the real curves

## Purpose
The Reference verifier and the theorems speak of any `Setting`: groups with a pairing, a point format,
a key and a setup. `curves I` is the one that is meant for the input `I`: the points of BLS12-381, and
the pairing of `AtePairing`. A test can run the Reference in it on a real proof.

## Main definitions
* `curves`: for the logic, some setting, about which nothing is known. For the compiler,
  `curvesImpl`.
* `curvesImpl`: the setting made of the arithmetic of the byte model of the precompiles.

## Main statements
None (a test).

## Proof strategy
Not applicable. That the points form a group of order `r`, and that the pairing is bilinear, is not
proved here. `curvesImpl` leaves these proofs out (`lcProof`), which Lean allows only in `unsafe` code.
The logic does not see it: for Lean `curves I` is an unknown setting, which exists because the toy
setting does. So no axiom is added, and no theorem can be drawn from the missing proofs. A run says
what the programs compute, as every test does.

## Assumptions
Lean's compiler, and the arithmetic of `Midfall/Spec/Externals.lean` and `AtePairing.lean`.

## References
`Midfall/Spec/Setting.lean`; docs/adr/0004 (abstract groups).
-/

set_option autoImplicit false

namespace Midfall.Accumulator

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Corpus Midfall.Yul

/-- A point of the first group. -/
structure Pt1 where
  p : P1
  deriving DecidableEq

/-- A point of the second group. -/
structure Pt2 where
  p : P2

/-- A value of the pairing. -/
structure PtT where
  v : Fp12
  deriving DecidableEq

section
set_option linter.unusedVariables false

unsafe instance : Group Pt1 where
  mul a b := ⟨affineAdd fpOps a.p b.p⟩
  one := ⟨(0, 0)⟩
  inv a := ⟨affineNeg fpOps a.p⟩
  mul_assoc := lcProof
  one_mul := lcProof
  mul_one := lcProof
  inv_mul_cancel := lcProof

unsafe instance : Group Pt2 where
  mul a b := ⟨affineAdd fp2Ops a.p b.p⟩
  one := ⟨((0, 0), (0, 0))⟩
  inv a := ⟨affineNeg fp2Ops a.p⟩
  mul_assoc := lcProof
  one_mul := lcProof
  mul_one := lcProof
  inv_mul_cancel := lcProof

/-- The inverse by `Fp12.conj`, which is right on the values of the pairing. -/
unsafe instance : Group PtT where
  mul a b := ⟨a.v.mul b.v⟩
  one := ⟨Fp12.one⟩
  inv a := ⟨a.v.conj⟩
  mul_assoc := lcProof
  one_mul := lcProof
  mul_one := lcProof
  inv_mul_cancel := lcProof

/-! A `Prop`-valued instance would be a theorem, which may not be unsafe: these are definitions. -/

@[instance] unsafe def order1 : PrimeOrderWith Pt1 r := ⟨lcProof⟩
@[instance] unsafe def order2 : PrimeOrderWith Pt2 r := ⟨lcProof⟩
@[instance] unsafe def orderT : PrimeOrderWith PtT r := ⟨lcProof⟩

unsafe instance : Module (ZMod r) (Additive Pt1) where
  smul s P := .ofMul ⟨fastSmul s.val P.toMul.p⟩
  one_smul := lcProof
  mul_smul := lcProof
  smul_zero := lcProof
  smul_add := lcProof
  add_smul := lcProof
  zero_smul := lcProof

unsafe instance : Module (ZMod r) (Additive Pt2) where
  smul s P := .ofMul ⟨affineSmul fp2Ops s.val P.toMul.p⟩
  one_smul := lcProof
  mul_smul := lcProof
  smul_zero := lcProof
  smul_add := lcProof
  add_smul := lcProof
  zero_smul := lcProof

unsafe instance : Module (ZMod r) (Additive PtT) where
  smul s x := .ofMul ⟨x.toMul.v.pow s.val⟩
  one_smul := lcProof
  mul_smul := lcProof
  smul_zero := lcProof
  smul_add := lcProof
  add_smul := lcProof
  zero_smul := lcProof

/-- The pairing. -/
unsafe def pairing : Additive Pt1 →ₗ[ZMod r] Additive Pt2 →ₗ[ZMod r] Additive PtT where
  toFun a :=
    { toFun := fun b => .ofMul ⟨ate a.toMul.p b.toMul.p⟩, map_add' := lcProof, map_smul' := lcProof }
  map_add' := lcProof
  map_smul' := lcProof

unsafe instance : AdmissiblePairing Pt1 Pt2 PtT where
  e := pairing
  g₁ := ⟨gen1⟩
  g₂ := ⟨gen2⟩
  hG₁ := lcProof
  hG₂ := lcProof
  hNonDeg := lcProof
  decEqG₁ := inferInstance
  decEqGₜ := inferInstance
end

/-- **The format of the points**, that of the conformance tests, with the check that the point has
    order `r` (`g1InSubgroup`), which Rust makes too (`curves/src/bls12_381/g1.rs:369-371`) and that file leaves out. -/
def codec : G1Codec Pt1 :=
  let c := Instances.g1AffineCodec
  let point (P : Instances.G1Affine) : Option Pt1 :=
    let q : P1 := if P.isInfinity then (0, 0) else (P.x.val, P.y.val)
    if fastSmul blsR q = (0, 0) then some ⟨q⟩ else none
  let affine (Q : Pt1) : Instances.G1Affine :=
    if Q.p = (0, 0) then ⟨true, 0, 0⟩ else ⟨false, Q.p.1, Q.p.2⟩
  { ofCompressed? := fun b => (c.ofCompressed? b).bind point
    toCompressed := fun Q => c.toCompressed (affine Q)
    toEip := fun Q => c.toEip (affine Q)
    ofEip? := fun b => (c.ofEip? b).bind point }

/-- **The pairing check on bytes**, for the model of the precompile: 384 bytes for each pair. The model
    asks it only about points that it has checked. -/
def product (input : Bytes) : Bool :=
  let pairs := (List.range (input.size / 384)).mapM fun i => do
    return ((← g1Of? (bytesSlice input (384 * i) 128)),
      (← g2Of? (bytesSlice input (384 * i + 128) 256)))
  pairs.elim false productIsOne

/-- **The setting for an input.** A commitment that is not a point becomes the generator; the runner
    checks beforehand that there is none (`undecoded`). -/
unsafe def curvesImpl (I : GenInput) : Setting :=
  let s : Pt2 := ⟨(g2Of? I.srs.sG2).getD gen2⟩
  let g : Pt2 := ⟨(g2Of? I.srs.g2).getD gen2⟩
  { G₁ := Pt1
    G₂ := Pt2
    Gₜ := PtT
    E := { g1 := codec, field := frFc, delta := frDelta, dummyQueries := false }
    c₂ := ⟨fun Q => g2PointBytes Q.p⟩
    vk := I.vk.mapG fun b => (codec.ofEip? b).getD ⟨gen1⟩
    params := ParamsVerifierKZG.ofParams g s
    product := product }

/-- There is a setting: that of the toy pairing. -/
instance : Nonempty (GenInput → Setting) :=
  ⟨fun I =>
    { G₁ := Toy
      G₂ := Toy
      Gₜ := Toy
      E := toyEnv
      c₂ := ⟨fun _ => .empty⟩
      vk := I.vk.mapG fun _ => 1
      params := ParamsVerifierKZG.ofParams 1 1
      product := fun _ => false }⟩

/-- **The setting of the curves.** See the module's text for what Lean knows about it: nothing. -/
@[implemented_by curvesImpl]
opaque curves : GenInput → Setting

/-- The encodings in the input that are not points of the two groups. -/
def undecoded (I : GenInput) : Nat :=
  let bad1 := (I.vk.fixedCommitments ++ I.vk.permutation.commitments).filter
    fun b => (codec.ofEip? b).isNone
  let bad2 := [I.srs.g2, I.srs.sG2].filter fun b => ((g2Of? b).map g2PointValid) != some true
  bad1.size + bad2.length

end Midfall.Accumulator
