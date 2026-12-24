import Midfall.Reference.Verdict
import Mathlib.Tactic.NormNum.Prime

/-!
# Witness.ToyGroup: a prime-generic toy pairing, a toy codec and hash, and a test prover

Moved from the prototype `security-prototypes/toy-accept/Base.lean` (kept there). Layer I (T8).

## Purpose
Everything an accepted run of the Reference verifier needs that the library does not have:

* `ToyG p := Multiplicative (ZMod p)`: a group in which a point is its discrete logarithm, with
  the pairing "product of logarithms". It is `test/corpus/ToyPairing.lean` with the prime as a
  parameter; all instance fields are proved.
* `toyCodec`, `toyHash`, `toyEnv`: a codec (the logarithm, big-endian) and a hash that the
  kernel can evaluate.
* `Poly`: polynomials as coefficient lists, with the few operations a prover needs.
* `prove`: a test fixture that computes every message the verifier reads, in order, for a key
  whose polynomials are known. It is not a port of the Rust prover. It commits with the known
  setup scalar `tau` (the commitment of `f` is `f(tau)`), and it finds the challenges and the
  multi-open's structure by running the verifier's own functions.

## How `prove` uses the verifier
The schedule (which message is read when, which challenge is squeezed when) is the verifier's.
`prove` does not copy it. For each round it runs the verifier's stage on the messages it already
has, followed by zero bytes, and reads the challenge the stage squeezed: a challenge depends only
on what was absorbed before it, so the padding does not change it.

For the multi-open the fixture needs `q_i(z)` for the combined polynomials `q_i` at two points,
`z = tau` (the commitments) and `z = x3` (the evaluations `q_evals_on_x3`). Commitments are
evaluations at `tau`, and everything the verifier does with commitments is linear, so running
the verifier's own query assembly on "commitments at `z`" (every polynomial evaluated at `z`
instead of `tau`) gives `q_i(z)`.

`f_com` and the final opening `pi` are computed from `tau`:
`f(tau) = sum_i x2^i (q_i(tau) - r_i(tau)) / Z_i(tau)` and `pi = (P(tau) - v) / (tau - x3)`.
These are the commitments of the honest quotient polynomials exactly when the evaluations in the
proof are the true ones, which they are here: every evaluation is computed from a polynomial.
(With a false evaluation the same two formulas give a forgery; that is finding D6, and it is why
the control mutates the messages after the prover ran, not before.)
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- The toy group: `ZMod p` under addition, written multiplicatively. A point is its
    discrete logarithm. -/
abbrev ToyG (p : ℕ) := Multiplicative (ZMod p)

section Generic

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- It has `p` elements. -/
instance toyPrimeOrder : PrimeOrderWith (ToyG p) p :=
  ⟨by rw [Nat.card_eq_of_bijective Multiplicative.toAdd Multiplicative.toAdd.bijective,
    Nat.card_zmod]⟩

/-- The scalar field acts by multiplication. -/
instance toyModule : Module (ZMod p) (Additive (ToyG p)) :=
  inferInstanceAs (Module (ZMod p) (ZMod p))

/-- The pairing is the product of the logarithms. -/
def toyE : Additive (ToyG p) →ₗ[ZMod p] Additive (ToyG p) →ₗ[ZMod p] Additive (ToyG p) where
  toFun a :=
    { toFun := fun b => (show ZMod p from a) * (show ZMod p from b)
      map_add' := fun _ _ => mul_add (R := ZMod p) _ _ _
      map_smul' := fun _ _ => mul_left_comm (G := ZMod p) _ _ _ }
  map_add' _ _ := LinearMap.ext fun _ => add_mul (R := ZMod p) _ _ _
  map_smul' _ _ := LinearMap.ext fun _ => mul_assoc (G := ZMod p) _ _ _

/-- The generators are the points of logarithm 1. -/
instance toyPairing : AdmissiblePairing (ToyG p) (ToyG p) (ToyG p) where
  e := toyE
  g₁ := .ofAdd 1
  g₂ := .ofAdd 1
  hG₁ := by intro h; exact one_ne_zero (α := ZMod p) h
  hG₂ := by intro h; exact one_ne_zero (α := ZMod p) h
  hNonDeg := by intro h; exact one_ne_zero (α := ZMod p) ((mul_one (1 : ZMod p)).symm.trans h)
  decEqG₁ := inferInstanceAs (DecidableEq (ZMod p))
  decEqGₜ := inferInstanceAs (DecidableEq (ZMod p))

/-- Read a logarithm from `n` big-endian bytes; refused if it is not below `p`. -/
def toyRead (n : Nat) (b : Bytes) : Option (ToyG p) :=
  if b.size = n ∧ bytesToNatBE b < p then some (.ofAdd (bytesToNatBE b : ZMod p)) else none

/-- The codec: the logarithm, big-endian, in 48 bytes on the wire and `eipWidth` bytes in the
    transcript. `eipWidth = 128` is the real layout's width; a smaller one is a cheaper toy
    (the verifier never reads the width of the absorbed form). -/
def toyCodec (eipWidth : Nat := g1EipWidth) : G1Codec (ToyG p) where
  ofCompressed? := toyRead g1CompressedWidth
  toCompressed P := natToBytesBE (ZMod.val (Multiplicative.toAdd P)) g1CompressedWidth
  toEip P := natToBytesBE (ZMod.val (Multiplicative.toAdd P)) eipWidth
  ofEip? := toyRead eipWidth

/-- A toy transcript hash: a polynomial hash of the bytes modulo 1000003. Any fixed function
    is allowed, because the statements quantify over the hash. -/
def toyHash : Hash := fun b =>
  BitVec.ofNat 256 (b.data.toList.foldl (fun acc x => (acc * 131 + x.toNat + 7) % 1000003) 5381)

/-- The environment: the toy codec, the given field constants and `delta`, no dummy queries. -/
def toyEnv (fc : FieldConsts (Fr p)) (delta : Fr p) (eipWidth : Nat := g1EipWidth) :
    VerifierEnv p (ToyG p) (ToyG p) (ToyG p) where
  g1 := toyCodec eipWidth
  field := fc
  delta := delta
  dummyQueries := false

/-! ## Polynomials as coefficient lists (lowest degree first) -/

/-- Horner evaluation. -/
def Poly.eval (f : List (Fr p)) (z : Fr p) : Fr p := f.foldr (fun c acc => c + z * acc) 0

/-- Sum. -/
def Poly.add : List (Fr p) → List (Fr p) → List (Fr p)
  | [], g => g
  | f, [] => f
  | a :: f, b :: g => (a + b) :: Poly.add f g

/-- Product by a scalar. -/
def Poly.scale (c : Fr p) (f : List (Fr p)) : List (Fr p) := f.map (c * ·)

/-- Product. -/
def Poly.mul (f g : List (Fr p)) : List (Fr p) :=
  f.foldr (fun a acc => Poly.add (Poly.scale a g) (0 :: acc)) []

/-- `f(w X)`. -/
def Poly.rot (w : Fr p) (f : List (Fr p)) : List (Fr p) :=
  (f.foldl (fun (st : List (Fr p) × Fr p) c => (st.1 ++ [c * st.2], st.2 * w)) ([], 1)).1

/-- The polynomial of degree below `n` with the given values on the domain `omega^i`
    (missing values are zero). -/
def Poly.interp (omegaInv : Fr p) (n : Nat) (vals : List (Fr p)) : List (Fr p) :=
  (List.range n).map fun j =>
    (n : Fr p)⁻¹ * ((List.range n).foldl
      (fun acc i => acc + vals.getD i 0 * omegaInv ^ (i * j)) 0)

/-- Quotient and remainder of the division by `X^n - 1`. -/
def Poly.divVanishing (n : Nat) (f : List (Fr p)) : List (Fr p) × List (Fr p) := Id.run do
  let a := f.toArray
  let D := a.size
  if D ≤ n then return ([], f)
  let mut q : Array (Fr p) := Array.replicate (D - n) 0
  for i in [0 : D - n] do
    let k := D - n - 1 - i
    q := q.set! k (a[k + n]! + q.getD (k + n) 0)
  let r := (List.range n).map fun k => a[k]! + q.getD k 0
  return (q.toList, r)

/-- Is it the zero polynomial? -/
def Poly.isZero (f : List (Fr p)) : Bool := f.all (· == 0)

/-- The commitment of `f` under the setup scalar `z`: the point of logarithm `f(z)`. -/
def com (z : Fr p) (f : List (Fr p)) : ToyG p := Multiplicative.ofAdd (Poly.eval f z)

/-- The logarithm of a point. -/
def dlog (P : ToyG p) : Fr p := Multiplicative.toAdd P

/-- The wire bytes of a message list, as `prepareMsgs` builds them. -/
def wire (E : VerifierEnv p (ToyG p) (ToyG p) (ToyG p)) (ms : List (Msg (Fr p) (ToyG p))) :
    Bytes :=
  ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (msgWire E m))

/-- Equality of messages, for `#guard`. -/
def msgBeq : Msg (Fr p) (ToyG p) → Msg (Fr p) (ToyG p) → Bool
  | .g1 a, .g1 b => dlog a == dlog b
  | .fr a, .fr b => a == b
  | _, _ => false

/-- A message as `(isPoint, value)`, to print it. -/
def msgView : Msg (Fr p) (ToyG p) → Bool × Nat
  | .g1 a => (true, (dlog a).val)
  | .fr a => (false, a.val)

/-- Back from the printed form. -/
def msgOfView : Bool × Nat → Msg (Fr p) (ToyG p)
  | (true, v) => .g1 (Multiplicative.ofAdd (v : ZMod p))
  | (false, v) => .fr (v : ZMod p)

/-! ## The key with its polynomials, and the witness -/

/-- A verifying key together with what a prover knows: the setup scalar and the fixed and
    permutation polynomials behind the key's commitments. -/
structure Setup (p : ℕ) [Fact (Nat.Prime p)] where
  E : VerifierEnv p (ToyG p) (ToyG p) (ToyG p)
  H : Hash
  feat : Features
  vk : VerifyingKey (Fr p) (ToyG p)
  tau : Fr p
  fixedPolys : Array (List (Fr p))
  sigmaPolys : Array (List (Fr p))

/-- What the prover commits to besides the advice columns, with the evaluations it will send,
    for one argument. The polynomials are given as functions of the challenges by the caller
    (`Witness`); here they are already fixed. -/
structure ArgPolys (p : ℕ) [Fact (Nat.Prime p)] where
  /-- permutation product polynomials, one per chunk of columns -/
  permProducts : List (List (Fr p)) := []
  /-- per lookup: multiplicities, helpers, accumulator -/
  lookups : List (List (Fr p) × List (List (Fr p)) × List (Fr p)) := []
  /-- per trash argument: the trash polynomial -/
  trash : List (List (Fr p)) := []

/-- The expression callbacks over polynomials: a query is the column's polynomial composed
    with the rotation. -/
def polyCallbacks (d : EvaluationDomain (Fr p))
    (adv fix inst : Array (List (Fr p))) (challenges : Array (Fr p)) :
    Expression.Callbacks (Fr p) (List (Fr p)) :=
  { constant := fun c => [c]
    selectorColumn := fun _ => []
    fixedColumn := fun q => Poly.rot (d.rotateOmega 1 q.rotation) (fix.getD q.columnIndex [])
    adviceColumn := fun q => Poly.rot (d.rotateOmega 1 q.rotation) (adv.getD q.columnIndex [])
    instanceColumn := fun q =>
      Poly.rot (d.rotateOmega 1 q.rotation) (inst.getD q.columnIndex [])
    challenge := fun c => [challenges.getD c.index 0]
    negated := fun a => Poly.scale (-1) a
    sum := Poly.add
    product := Poly.mul
    scaled := fun a f => Poly.scale f a }

/-- 8192 zero bytes: enough for every read of the keys used here. A zero scalar and a zero
    logarithm both decode. -/
def pad : Bytes := ByteArray.mk (Array.replicate 8192 0)

end Generic

end Midfall.Security.Witness
