import Midfall.Spec.Externals

/-!
# AtePairing: the pairing of BLS12-381, computed

## Purpose
The library has no pairing: its theorems take one as a parameter, and its tests have so far used the
known secret of a test setup in its place. A real Nightfall proof is made with the setup of a
ceremony, whose secret nobody knows. To run the verifier on such a proof one has to compute.

The arithmetic of `Fp`, `Fp2` and of the points is that of the byte model of the precompiles
(`Midfall/Spec/Externals.lean`). New here are the field `Fp12` and Miller's loop.

## Main definitions
* `Fp12`: six coefficients in `Fp2`, for the powers of `w`, where `w ^ 6 = 1 + v`.
* `miller`: Miller's loop for one pair of points, before the final exponentiation.
* `finalExp`: the power `(p ^ 12 - 1) / r`.
* `fastSmul`: multiples of a point of the first curve, faster than in the byte model.
* `ate P Q`: the pairing of two points. `productIsOne`: whether a product of pairings is 1.

## Main statements
None (a test). `ateKats` compares values: `e` is not 1 on the generators, and it is linear on both
sides on a few multiples. A wrong line function or a wrong exponent fails there.

## Proof strategy
Not applicable. Nothing is proved about this function, in particular not that it is bilinear.

## Assumptions
Used only on points of the two groups of order `r`; the callers check this.

## Conventions
* The curve over `Fp2` is `y ^ 2 = x ^ 3 + 4 (1 + v)`. Its point `(x, y)` stands for the point
  `(x / w ^ 2, y / w ^ 3)` of `y ^ 2 = x ^ 3 + 4` over `Fp12`.
* The number that generates the curve is negative, `z = -0xd201000000010000`. The loop runs over
  `|z|` and leaves out the inversion at the end. The result is the inverse of the usual pairing.
  Every question asked here is whether a product is 1, for which this does not matter.
* Lines are multiplied by `w ^ 3`, which lies in a proper subfield: the last power sends it to 1.

## References
EIP-2537, "Pairing"; `docs/SPEC.md` §2.6.
-/

set_option autoImplicit false

namespace Midfall.Accumulator

open Midfall.Yul

/-- An element of `Fp2`: `(a, b)` is `a + b v`, with `v ^ 2 = -1`. -/
abbrev Fp2 := Nat × Nat

/-- A point of the curve over `Fp`; `(0, 0)` is infinity. -/
abbrev P1 := Nat × Nat

/-- A point of the curve over `Fp2`; `((0, 0), (0, 0))` is infinity. -/
abbrev P2 := Fp2 × Fp2

/-- `Fp12`: the coefficients of `1, w, …, w ^ 5`. -/
abbrev Fp12 := Array Fp2

/-- One. -/
def Fp12.one : Fp12 := #[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)]

/-- The product: that of polynomials in `w`, then `w ^ 6 = 1 + v`. The sums are reduced once, at the
    end: the numbers have arbitrary size. -/
def Fp12.mul (a b : Fp12) : Fp12 :=
  -- c.1 and c.2 are sums of at most 12 products; `m` makes the differences positive
  let m := 16 * blsP * blsP
  let coef (k : Nat) : Fp2 := (List.range 6).foldl (init := (0, 0)) fun c i =>
    let j := (k + 6 - i) % 6
    let x := a.getD i (0, 0)
    let y := b.getD j (0, 0)
    let re := x.1 * y.1 + blsP * blsP - x.2 * y.2
    let im := x.1 * y.2 + x.2 * y.1
    -- i + j is k, or k + 6: then the product is multiplied by 1 + v
    if i + j = k then (c.1 + re, c.2 + im) else (c.1 + (m + re - im), c.2 + re + im)
  (Array.range 6).map fun k => let c := coef k; (c.1 % blsP, c.2 % blsP)

/-- `a ^ n`, from the highest bit of `n`. -/
def Fp12.pow (a : Fp12) (n : Nat) : Fp12 :=
  (List.range (Nat.log2 n + 1)).foldr (init := Fp12.one) fun i acc =>
    let s := acc.mul acc
    if n.testBit i then s.mul a else s

/-- The line through the points `T` and `U` of the second curve (the tangent, if they are equal), at
    the point `P` of the first, times `w ^ 3`; and the sum `T + U`. The cases with a vertical line do
    not occur for points of order `r` within the loop; they would give `none`. -/
def line (T U : P2) (P : P1) : Option (Fp12 × P2) := do
  let F := fp2Ops
  let xx := F.mul T.1 T.1
  let (n, d) := if T = U then (F.add xx (F.add xx xx), F.add T.2 T.2)
    else (F.sub U.2 T.2, F.sub U.1 T.1)
  let l := F.mul n (← F.inv d)
  let x := F.sub (F.sub (F.mul l l) T.1) U.1
  let y := F.sub (F.mul l (F.sub T.1 x)) T.2
  -- (l x_T - y_T) - l x_P w ^ 2 + y_P w ^ 3
  return (#[F.sub (F.mul l T.1) T.2, (0, 0), F.neg (F.mul l (P.1, 0)), (P.2 % blsP, 0), (0, 0),
    (0, 0)], (x, y))

/-- `|z|`, the length of the loop. -/
def ateLoop : Nat := 0xd201000000010000

/-- **Miller's loop** for one pair: 1 if one of the points is infinity. `none` cannot occur for points
    of order `r`. -/
def miller (P : P1) (Q : P2) : Option Fp12 :=
  if P = (0, 0) ∨ Q = ((0, 0), (0, 0)) then some Fp12.one else
  let step (st : Fp12 × P2) (i : Nat) : Option (Fp12 × P2) := do
    let (l, T) ← line st.2 st.2 P
    let f := (st.1.mul st.1).mul l
    if ateLoop.testBit i then
      let (l, T) ← line T Q P
      return (f.mul l, T)
    else return (f, T)
  ((List.range (Nat.log2 ateLoop)).reverse.foldlM step (Fp12.one, Q)).map (·.1)

/-- `a ^ (p ^ 6)`: this map is the identity on `Fp2` and sends `w` to `-w`. On the values of the
    pairing it is the inverse. -/
def Fp12.conj (a : Fp12) : Fp12 := a.mapIdx fun i c => if i % 2 = 1 then fp2Ops.neg c else c

/-- `(1 + v) ^ ((p ^ 2 - 1) / 6)`, the number `g` with `w ^ (p ^ 2) = g w`. -/
def frobeniusFactor : Fp2 :=
  let n := (blsP ^ 2 - 1) / 6
  (List.range (Nat.log2 n + 1)).foldr (init := (1, 0)) fun i acc =>
    let s := fp2Ops.mul acc acc
    if n.testBit i then fp2Ops.mul s (1, 1) else s

/-- `a ^ (p ^ 2)`: the coefficient of `w ^ i` is multiplied by `g ^ i`. -/
def Fp12.frobenius2 (a : Fp12) : Fp12 :=
  (a.foldl (init := ((#[] : Fp12), ((1, 0) : Fp2))) fun st c =>
    (st.1.push (fp2Ops.mul c st.2), fp2Ops.mul st.2 frobeniusFactor)).1

/-- The inverse, `none` for 0. With `n = a conj(a) = x + y w ^ 2 + z w ^ 4`, the inverse is
    `conj(a) / n`, and `n` is inverted by the formula for a cubic extension `t ^ 3 = 1 + v`. -/
def Fp12.inv (a : Fp12) : Option Fp12 := do
  let F := fp2Ops
  let xi (c : Fp2) : Fp2 := F.mul c (1, 1)
  let n := a.mul a.conj
  let (x, y, z) := (n.getD 0 (0, 0), n.getD 2 (0, 0), n.getD 4 (0, 0))
  let p := F.sub (F.mul x x) (xi (F.mul y z))
  let q := F.sub (xi (F.mul z z)) (F.mul x y)
  let s := F.sub (F.mul y y) (F.mul x z)
  let d ← F.inv (F.add (F.mul x p) (xi (F.add (F.mul z q) (F.mul y s))))
  return a.conj.mul #[F.mul p d, (0, 0), F.mul q d, (0, 0), F.mul s d, (0, 0)]

/-- **The final exponentiation**, the power `(p ^ 12 - 1) / r`: it makes the value of the loop
    independent of the choices in it. The exponent is
    `(p ^ 6 - 1) (p ^ 2 + 1) ((p ^ 4 - p ^ 2 + 1) / r)`; the first two factors cost next to nothing.
    `#[]` for 0, which is no value of the loop. -/
def finalExp (f : Fp12) : Fp12 := (f.inv).elim #[] fun i =>
  let a := f.conj.mul i
  (a.frobenius2.mul a).pow ((blsP ^ 4 - blsP ^ 2 + 1) / blsR)

/-- **The pairing** of a point of the first and a point of the second group (its inverse: see
    Conventions). -/
def ate (P : P1) (Q : P2) : Fp12 := (miller P Q).elim #[] finalExp

/-- **Is the product of the pairings 1?** One exponentiation for all pairs. `false` for points outside
    the groups on which the loop breaks off. -/
def productIsOne (pairs : List (P1 × P2)) : Bool :=
  match pairs.mapM fun e => miller e.1 e.2 with
  | some fs => finalExp (fs.foldl Fp12.mul Fp12.one) == Fp12.one
  | none => false

/-- The generator of the first group (EIP-2537, `H1`). -/
def gen1 : P1 :=
  (0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
   0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1)

/-- The generator of the second group (EIP-2537, `H2`). -/
def gen2 : P2 :=
  ((0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
    0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e),
   (0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
    0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be))

/-! ### Multiples of a point -/

/-- **`n P` with one inversion in all**, where `affineSmul` makes one for each step: `(X, Y, Z)` stands
    for the point `(X / Z ^ 2, Y / Z ^ 3)`, and `Z = 0` for infinity. The formulas are the usual ones
    for `y ^ 2 = x ^ 3 + b`. `ateKats` compares the two functions. -/
def fastSmul (n : Nat) (P : P1) : P1 :=
  if P = (0, 0) then P else
  let p := blsP
  let double : Nat × Nat × Nat → Nat × Nat × Nat := fun (x, y, z) =>
    let yy := y * y % p
    let s := 4 * x * yy % p
    let m := 3 * x * x % p
    let x' := (m * m + 2 * (p - s)) % p
    (x', (m * (s + p - x') + 8 * (p * p - yy * yy)) % p, 2 * y * z % p)
  -- the sum with P: equal points are doubled, opposite ones give infinity
  let addP : Nat × Nat × Nat → Nat × Nat × Nat := fun (x, y, z) =>
    if z = 0 then (P.1, P.2, 1) else
    let zz := z * z % p
    let h := (P.1 * zz + p - x) % p
    let k := (P.2 * zz % p * z + p - y) % p
    if h = 0 then (if k = 0 then double (x, y, z) else (1, 1, 0)) else
    let hh := h * h % p
    let hhh := h * hh % p
    let v := x * hh % p
    let x' := (k * k + (p - hhh) + 2 * (p - v)) % p
    (x', (k * (v + p - x') + (p * p - y * hhh)) % p, z * h % p)
  let (x, y, z) := (List.range (Nat.log2 n + 1)).foldr (init := (1, 1, 0)) fun i Q =>
    let Q := double Q
    if n.testBit i then addP Q else Q
  match if z = 0 then none else fpInv z with
  | none => (0, 0)
  | some i => let ii := i * i % p; (x * ii % p, y * (ii * i % p) % p)

/-- **Known answers**: each line says what must be true, and whether it is. -/
def ateKats : List (String × Bool) :=
  let m1 (n : Nat) := affineSmul fpOps n gen1
  let m2 (n : Nat) := affineSmul fp2Ops n gen2
  let e := ate gen1 gen2
  [("e of the generators is not 1", e != Fp12.one),
   ("its power r is 1", e.pow blsR == Fp12.one),
   ("the last power is (p ^ 12 - 1) / r",
     (miller gen1 gen2).map (·.pow ((blsP ^ 12 - 1) / blsR)) == some e),
   ("conj is the inverse on values of the pairing", e.mul e.conj == Fp12.one),
   ("e(5 G1, 7 G2) = e(G1, G2) ^ 35", ate (m1 5) (m2 7) == e.pow 35),
   ("e(35 G1, G2) = e(G1, 35 G2)", ate (m1 35) gen2 == ate gen1 (m2 35)),
   ("e(6 G1, 7 G2) e(-42 G1, G2) = 1", productIsOne [(m1 6, m2 7), (m1 (blsR - 42), gen2)]),
   ("e(6 G1, 7 G2) e(-41 G1, G2) is not 1",
     !productIsOne [(m1 6, m2 7), (m1 (blsR - 41), gen2)]),
   ("fastSmul is affineSmul",
     [0, 1, 2, 3, 4, 7, 255, blsR - 1, blsR, blsR + 1, blsP, 2 ^ 254 + 12345].all fun n =>
       [gen1, m1 5, (0, 2), (0, 0)].all fun P => fastSmul n P == affineSmul fpOps n P)]

end Midfall.Accumulator
