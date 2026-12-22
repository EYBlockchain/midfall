import CompPoly.Fields.PrattCertificate
import Midfall.Spec.Assumptions.Pairing

/-!
# Midfall.Spec.Assumptions.BasePrime: the BLS12-381 base modulus is prime

## Purpose
A primality certificate for the 381-bit base modulus `pBase`, and with it the instance
`Fact (Nat.Prime pBase)` that makes `ZMod pBase` a field. Without a field, the facts that make
the affine point operations of the precompile model a group law (closure of the on-curve set,
associativity, agreement with Mathlib's `AffinePoint.add`) cannot be stated. Layer: Spec, named
assumptions (SPEC §3), although this file proves its fact rather than assuming it. Imported by
`Eip2537.lean`, which uses `pBase_prime`.

## Main definitions
* `basePrimeKats_ok`: a Boolean re-check of the top factorisations and of `pBase`'s residue
  and size.

## Main statements
* `pBase_prime`: `pBase` is prime; the instance `Fact (Nat.Prime pBase)` follows.
* `prime_…`: the primality of each large factor in the certificate tree.
* `gcd_r_pBase_sub_one`, `r_not_dvd_pBase_sub_one`: the scalar modulus `r` does not divide
  `pBase - 1`; `gcd_three_pBase_sub_one` shows the statement is specific to `r` (3 does divide).

## Proof strategy
`Nat.Prime pBase` is decidable, but `decide` proves it by trial division up to its square root,
which is out of reach at 381 bits, and `native_decide` is not used in this library. The route
CompPoly takes for the 255-bit scalar modulus (`CompPoly/Fields/BLS12_381/Basic.lean:27`) is a
Lucas/Pratt certificate: a witness `a` with a^(p-1) = 1 and a^((p-1)/q) ≠ 1 for every prime
q | p-1 certifies p, and the only input it needs is the factorisation of p - 1:

    pBase - 1 = 2 * 3^2 * 11 * 23 * 47 * 10177 * 859267 * 52437899
                  * 2584487767265781317813
                  * 15778400344354997994418419698270088123916926905054652752758194827714659

Each large factor's own predecessor is factored the same way, down to primes below 2^40 that
`pratt` settles directly. The factorisations came from an external table (FactorDB), which is
data and not proof: each product is re-checked by `norm_num` and each factor's primality is
certified by its own theorem, so a wrong entry makes the file fail to build rather than weaken
the statement. Each node costs a handful of `reduce_mod_char` computations of `a^e` in `ZMod p`,
so the cost grows with the number of nodes, not with the size of the prime.

## Assumptions
None. The certificate proves the primality; nothing is assumed. If `pBase` were not the
BLS12-381 base modulus (see `Pairing.lean`), the theorem would still hold of the number written
there but would be about the wrong field.

## References
docs/SPEC.md §2.6; `Midfall/Spec/Assumptions/Pairing.lean` (`pBase`); CompPoly's
`PrattCertificate` and `Fields/BLS12_381/Basic.lean`.
-/

namespace Midfall.Assumptions

/-! ### The certificate tree, smallest node first -/
set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `9272813673901` (44 bits) is prime: a Lucas/Pratt certificate with witness
    `2` over the factorisation `2 ^ 2 * 3 * 5 ^ 2 * 7 * 7577 * 582767 = 9272813673901 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_9272813673901 : Nat.Prime 9272813673901 := by
  -- Pratt certificate: `PrattCertificate'.out` with the witness, whose power is checked by
  -- `reduce_mod_char`. `.split` over the listed factorisation of `p - 1` (the product checked by
  -- `norm_num`) leaves one goal per prime-power factor; each is closed by `.prime` with the
  -- factor's primality (`pratt`, or the certificate theorem above for a large factor) and the
  -- witness's order condition (`reduce_mod_char; decide`).
  refine PrattCertificate'.out (p := 9272813673901) ⟨2, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 2, 3, 5 ^ 2, 7, 7577, 582767] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr <;> rw [hr]
  · exact .prime 2 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7577 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 582767 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `1928745244171409` (51 bits) is prime: a Lucas/Pratt certificate with witness
    `3` over the factorisation `2 ^ 4 * 13 * 9272813673901 = 1928745244171409 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_1928745244171409 : Nat.Prime 1928745244171409 := by
  refine PrattCertificate'.out (p := 1928745244171409) ⟨3, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 4, 13, 9272813673901] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr <;> rw [hr]
  · exact .prime 2 4 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 13 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 9272813673901 1 _ prime_9272813673901 (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `7259797099061183477` (63 bits) is prime: a Lucas/Pratt certificate with witness
    `2` over the factorisation `2 ^ 2 * 941 * 1928745244171409 = 7259797099061183477 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_7259797099061183477 : Nat.Prime 7259797099061183477 := by
  refine PrattCertificate'.out (p := 7259797099061183477) ⟨2, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 2, 941, 1928745244171409] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr <;> rw [hr]
  · exact .prime 2 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 941 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1928745244171409 1 _ prime_1928745244171409 (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `2584487767265781317813` (72 bits) is prime: a Lucas/Pratt certificate with witness
    `2` over the factorisation `2 ^ 2 * 89 * 7259797099061183477 = 2584487767265781317813 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_2584487767265781317813 : Nat.Prime 2584487767265781317813 := by
  refine PrattCertificate'.out (p := 2584487767265781317813) ⟨2, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 2, 89, 7259797099061183477] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr <;> rw [hr]
  · exact .prime 2 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 89 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 7259797099061183477 1 _ prime_7259797099061183477 (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `64881703735777` (46 bits) is prime: a Lucas/Pratt certificate with witness
    `5` over the factorisation `2 ^ 5 * 3 ^ 7 * 927093389 = 64881703735777 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_64881703735777 : Nat.Prime 64881703735777 := by
  refine PrattCertificate'.out (p := 64881703735777) ⟨5, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 5, 3 ^ 7, 927093389] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr <;> rw [hr]
  · exact .prime 2 5 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 7 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 927093389 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `92691255082156974996979` (77 bits) is prime: a Lucas/Pratt certificate with witness
    `3` over the factorisation `2 * 3 * 31 * 467 * 16447 * 64881703735777 = 92691255082156974996979 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_92691255082156974996979 : Nat.Prime 92691255082156974996979 := by
  -- Pratt certificate: `PrattCertificate'.out` with the witness, whose power is checked by
  -- `reduce_mod_char`. `.split` over the listed factorisation of `p - 1` (the product checked by
  -- `norm_num`) leaves one goal per prime-power factor; each is closed by `.prime` with the
  -- factor's primality (`pratt`, or the certificate theorem above for a large factor) and the
  -- witness's order condition (`reduce_mod_char; decide`).
  refine PrattCertificate'.out (p := 92691255082156974996979) ⟨3, (by reduce_mod_char), ?_⟩
  refine .split [2, 3, 31, 467, 16447, 64881703735777] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr <;> rw [hr]
  · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 31 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 467 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 16447 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 64881703735777 1 _ prime_64881703735777 (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `3819663927398918131021` (72 bits) is prime: a Lucas/Pratt certificate with witness
    `6` over the factorisation `2 ^ 2 * 3 ^ 2 * 5 * 19 * 113 * 755057 * 13090036741 = 3819663927398918131021 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_3819663927398918131021 : Nat.Prime 3819663927398918131021 := by
  -- Pratt certificate: `PrattCertificate'.out` with the witness, whose power is checked by
  -- `reduce_mod_char`. `.split` over the listed factorisation of `p - 1` (the product checked by
  -- `norm_num`) leaves one goal per prime-power factor; each is closed by `.prime` with the
  -- factor's primality (`pratt`, or the certificate theorem above for a large factor) and the
  -- witness's order condition (`reduce_mod_char; decide`).
  refine PrattCertificate'.out (p := 3819663927398918131021) ⟨6, (by reduce_mod_char), ?_⟩
  refine .split [2 ^ 2, 3 ^ 2, 5, 19, 113, 755057, 13090036741] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr <;> rw [hr]
  · exact .prime 2 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 5 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 19 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 113 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 755057 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 13090036741 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `1125266252156850182658904441386709967` (120 bits) is prime: a Lucas/Pratt certificate with witness
    `5` over the factorisation `2 * 3373 * 43670061551 * 3819663927398918131021 = 1125266252156850182658904441386709967 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_1125266252156850182658904441386709967 : Nat.Prime 1125266252156850182658904441386709967 := by
  refine PrattCertificate'.out (p := 1125266252156850182658904441386709967) ⟨5, (by reduce_mod_char), ?_⟩
  refine .split [2, 3373, 43670061551, 3819663927398918131021] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr <;> rw [hr]
  · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3373 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 43670061551 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3819663927398918131021 1 _ prime_3819663927398918131021 (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `15778400344354997994418419698270088123916926905054652752758194827714659` (234 bits) is prime: a Lucas/Pratt certificate with witness
    `2` over the factorisation `2 * 3 * 53 * 475709467 * 92691255082156974996979 * 1125266252156850182658904441386709967 = 15778400344354997994418419698270088123916926905054652752758194827714659 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem prime_15778400344354997994418419698270088123916926905054652752758194827714659 : Nat.Prime 15778400344354997994418419698270088123916926905054652752758194827714659 := by
  -- Pratt certificate: `PrattCertificate'.out` with the witness, whose power is checked by
  -- `reduce_mod_char`. `.split` over the listed factorisation of `p - 1` (the product checked by
  -- `norm_num`) leaves one goal per prime-power factor; each is closed by `.prime` with the
  -- factor's primality (`pratt`, or the certificate theorem above for a large factor) and the
  -- witness's order condition (`reduce_mod_char; decide`).
  refine PrattCertificate'.out (p := 15778400344354997994418419698270088123916926905054652752758194827714659) ⟨2, (by reduce_mod_char), ?_⟩
  refine .split [2, 3, 53, 475709467, 92691255082156974996979, 1125266252156850182658904441386709967] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr <;> rw [hr]
  · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 53 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 475709467 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 92691255082156974996979 1 _ prime_92691255082156974996979 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 1125266252156850182658904441386709967 1 _ prime_1125266252156850182658904441386709967 (by reduce_mod_char; decide) (by norm_num)

set_option maxHeartbeats 400000000 in
set_option maxRecDepth 1000000 in
/-- `4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787` (381 bits) is prime: a Lucas/Pratt certificate with witness
    `2` over the factorisation `2 * 3 ^ 2 * 11 * 23 * 47 * 10177 * 859267 * 52437899 * 2584487767265781317813 * 15778400344354997994418419698270088123916926905054652752758194827714659 = 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787 - 1`.
    The product is checked by `norm_num` and each prime factor's primality is the theorem
    named for it above, or `by pratt` once it is below 2^40, so the factorisation is
    re-verified here and not trusted. -/
theorem pBase_prime : Nat.Prime pBase := by
  -- Pratt certificate: `PrattCertificate'.out` with the witness, whose power is checked by
  -- `reduce_mod_char`. `.split` over the listed factorisation of `p - 1` (the product checked by
  -- `norm_num`) leaves one goal per prime-power factor; each is closed by `.prime` with the
  -- factor's primality (`pratt`, or the certificate theorem above for a large factor) and the
  -- witness's order condition (`reduce_mod_char; decide`).
  unfold pBase
  refine PrattCertificate'.out (p := 4002409555221667393417789825735904156556882819939007885332058136124031650490837864442687629129015664037894272559787) ⟨2, (by reduce_mod_char), ?_⟩
  refine .split [2, 3 ^ 2, 11, 23, 47, 10177, 859267, 52437899, 2584487767265781317813, 15778400344354997994418419698270088123916926905054652752758194827714659] (fun r hr => ?_) (by norm_num)
  simp at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr | hr | hr <;> rw [hr]
  · exact .prime 2 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 3 2 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 11 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 23 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 47 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 10177 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 859267 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 52437899 1 _ (by pratt) (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 2584487767265781317813 1 _ prime_2584487767265781317813 (by reduce_mod_char; decide) (by norm_num)
  · exact .prime 15778400344354997994418419698270088123916926905054652752758194827714659 1 _ prime_15778400344354997994418419698270088123916926905054652752758194827714659 (by reduce_mod_char; decide) (by norm_num)

/-- The instance the curve files need: with it `ZMod pBase` is a `Field`, so Mathlib's
    affine elliptic-curve group law is available at the real base modulus. -/
instance : Fact (Nat.Prime pBase) := ⟨pBase_prime⟩

/-- An elaboration check: `ZMod pBase` is a `Field`, which is what Mathlib's affine
    elliptic-curve group law needs. It does not say that the group law on the precompile
    model's frame type is built: Mathlib's `WeierstrassCurve` is the general five-coefficient
    form whose point type carries a `Nonsingular` proof per point, so connecting `affineAdd` to
    it is work of its own, not a one-line import. -/
example : Field (ZMod pBase) := inferInstance


/-! ### The scalar modulus is not a factor of p - 1 -/

/-- **gcd(r, p-1) = 1.** A first step towards the point-count argument (the `r`-torsion of
    `E(Fp)` and the Weil pairing). `decide` settles it: the gcd is a handful of `Nat.mod` steps
    on 381-bit numbers, with no search, no assumption, and no use of the factorisation. -/
theorem gcd_r_pBase_sub_one : Nat.gcd r (pBase - 1) = 1 := by decide

/-- The same fact in the form the n-torsion structure theorem wants: `r` does not divide `p - 1`,
    so the `r`-torsion of `E(Fp)` cannot be a free `ZMod r`-module of rank 2 sitting inside
    `Fpˣ`. This is the first hypothesis of the Weil-pairing argument. -/
theorem r_not_dvd_pBase_sub_one : ¬ r ∣ pBase - 1 := by
  intro h
  have h1 : Nat.gcd r (pBase - 1) = r := Nat.gcd_eq_right h
  rw [gcd_r_pBase_sub_one] at h1
  exact Nat.Prime.ne_one (Fact.out : Nat.Prime r) h1.symm

/-- **The statement is about `r`, not about primes in general.** `3` is a factor of `p - 1`
    (the certificate above factors out `3 ^ 2`), so "the gcd of a small prime with `p - 1` is 1"
    is false, and `gcd_r_pBase_sub_one` is not an accident of shape. -/
theorem gcd_three_pBase_sub_one : Nat.gcd 3 (pBase - 1) = 3 := by decide

/-- The certificate as a computation. The first conjunct re-checks the top-level
    factorisation; the next three the levels below it; the last three pin the number itself
    (3 mod 4, 381 bits), so a certificate for the wrong prime cannot pass. The `#guard` below
    checks it when the file is compiled: the build fails on `false`. -/
def basePrimeKats_ok : Bool :=
  (2 * 3 ^ 2 * 11 * 23 * 47 * 10177 * 859267 * 52437899 * 2584487767265781317813 *
    15778400344354997994418419698270088123916926905054652752758194827714659 ==
    pBase - 1) &&
  (2 ^ 2 * 89 * 7259797099061183477 == 2584487767265781317813 - 1) &&
  (2 * 3 * 53 * 475709467 * 92691255082156974996979 *
    1125266252156850182658904441386709967 ==
    15778400344354997994418419698270088123916926905054652752758194827714659 - 1) &&
  (2 ^ 2 * 941 * 1928745244171409 == 7259797099061183477 - 1) &&
  pBase % 4 == 3 && pBase < 2 ^ 381 && pBase >= 2 ^ 380

#guard basePrimeKats_ok
end Midfall.Assumptions
