import MidfallSecurity.Core.Count
import Midfall.Reference.Common.Codec
import Midfall.Reference.Exec.Arith
import Midfall.Spec.Assumptions.Codec
import Mathlib.NumberTheory.Bertrand

/-!
# Core.Sampler: from a count of field elements to a count of digests (CRUDE)

## What this file is
SECURITY-SPEC §5.2: `digestMult p`, the fibres of the real `frOfDigest` and of the real `truncate`,
and the count-to-probability step as a pure count on `H256`.

## What it is for
Layer G divides the digest count by `2 ^ 256` once.

## Where it sits
Imports `Core/Count.lean`, the Reference's `frOfDigest`, `truncate`, the digit list `lowDigits` of
`Spec/Assumptions/Codec.lean` (to read the repr), and Mathlib's Bertrand postulate (for the
counterexample).

## The main declarations
`digestMult`, `card_frOfDigest_fibre_le`, `atMost_frOfDigest_preimage`, `truncMult` (bytes kept
capped at 32, C4), `card_truncate_fibre_le`, and the lemmas behind it: `truncate_eq_mod` (the cut
as `x.val % 256 ^ m`), `atMost_mod_fibre`, `atMost_truncate_fibre` (the bound with the width
written out); `card_truncate_fibre_le_of` (the pre-C4 conditional form, now a corollary);
`not_card_truncate_fibre_le` (the uncapped count is not a fibre bound: the record of C4).

## How to read it
A fibre bound times a count of bad field elements gives a count of bad digests
(`AtMost.preimage`). Both fibre bounds are injections into a range: a digest (or a field element)
of a fibre is fixed by its quotient by `p` (or by `2 ^ (8b)`).

## What it does not do
No probability. All proofs are done.
-/

set_option autoImplicit false

open Midfall.Halo2

namespace Midfall.Security

/-- The most digests that map to one field element: `⌈2^256 / p⌉` (three for BLS12-381). -/
def digestMult (p : ℕ) : ℕ := (2 ^ 256 + p - 1) / p

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **Each field element has at most `digestMult p` digests.**
    Proof: the fibre is `{d | d.toNat % p = c.val}`, an arithmetic progression in `[0, 2^256)`. -/
theorem card_frOfDigest_fibre_le (c : Fr p) :
    AtMost {d : H256 | (frOfDigest d : Fr p) = c} (digestMult p) := by
  -- Strategy: inject the fibre into `{0, …, digestMult p - 1}` by `d ↦ d.toNat / p`.
  -- 1. Into: `d.toNat < 2 ^ 256`, so `(d.toNat / p + 1) * p ≤ 2 ^ 256 + p - 1`, which is
  --    `d.toNat / p < digestMult p` (`Nat.le_div_iff_mul_le`).
  -- 2. Injective on the fibre: two digests of the fibre have the same residue modulo `p`
  --    (`ZMod.natCast_eq_natCast_iff'`); with the same quotient they have the same `toNat`
  --    (`Nat.div_add_mod`), hence are equal (`BitVec.eq_of_toNat_eq`).
  -- 3. `Set.encard_le_encard_of_injOn`; the range has `digestMult p` elements.
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hmaps : Set.MapsTo (fun d : H256 => d.toNat / p) {d : H256 | (frOfDigest d : Fr p) = c}
      (↑(Finset.range (digestMult p)) : Set ℕ) := by
    -- Step 1.
    intro d _
    simp only [Finset.coe_range, Set.mem_Iio, digestMult]
    have h1 : d.toNat / p * p ≤ d.toNat := Nat.div_mul_le_self _ _
    have h2 : d.toNat < 2 ^ 256 := d.isLt
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le hp, Nat.succ_mul]
    generalize d.toNat / p * p = a at h1 ⊢
    generalize (2 : ℕ) ^ 256 = N at h2 ⊢
    omega
  have hinj : Set.InjOn (fun d : H256 => d.toNat / p) {d : H256 | (frOfDigest d : Fr p) = c} := by
    -- Step 2.
    intro d₁ h₁ d₂ h₂ heq
    simp only [Set.mem_ofPred_eq, frOfDigest] at h₁ h₂ heq
    have hmod : d₁.toNat % p = d₂.toNat % p :=
      (ZMod.natCast_eq_natCast_iff' d₁.toNat d₂.toNat p).1 (h₁.trans h₂.symm)
    apply BitVec.eq_of_toNat_eq
    rw [← Nat.div_add_mod d₁.toNat p, ← Nat.div_add_mod d₂.toNat p, heq, hmod]
  -- Step 3.
  unfold AtMost
  calc {d : H256 | (frOfDigest d : Fr p) = c}.encard
      ≤ (↑(Finset.range (digestMult p)) : Set ℕ).encard :=
        Set.encard_le_encard_of_injOn hmaps hinj
    _ = digestMult p := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- **A count of bad field elements is a count of bad digests.** In words: if at most `d`
    challenges are bad, at most `d * digestMult p` digests give a bad challenge.
    Proof: `AtMost.preimage` with `card_frOfDigest_fibre_le`. -/
theorem atMost_frOfDigest_preimage {bad : Set (Fr p)} {d : ℕ} (h : AtMost bad d) :
    AtMost {dg : H256 | (frOfDigest dg : Fr p) ∈ bad} (d * digestMult p) :=
  -- The preimage of `bad`; each fibre over a bad value has at most `digestMult p` digests.
  h.preimage (fun dg : H256 => (frOfDigest dg : Fr p)) fun c _ => card_frOfDigest_fibre_le c

/-- The most field elements that `truncate numBits` sends to one value: `⌈p / 2^(8·b)⌉`, with
    `b = min ⌈⌈numBits / 8⌉ / 2⌉ 32` the number of bytes kept. The cap at 32 is the size of the
    repr (`frToRepr`): the cut cannot keep more bytes than the repr has (statement change C4,
    2026-12-27; without the cap the count was not a fibre bound, `not_card_truncate_fibre_le`). -/
def truncMult (p numBits : ℕ) : ℕ :=
  let b := min (divCeil (divCeil numBits 8) 2) 32
  (p + 2 ^ (8 * b) - 1) / 2 ^ (8 * b)

/-! ### The fibres of the cut, proved -/

/-- The first `b` of the `k` lowest base-256 digits of `n` are its `min b k` lowest digits.
    Used by `truncate_eq_mod`. -/
theorem take_lowDigits (n b k : ℕ) :
    (Midfall.Assumptions.lowDigits n k).take b = Midfall.Assumptions.lowDigits n (min b k) := by
  -- Induction on `k`, for every `n` and `b`; at a successor, split on `b`.
  induction k generalizing n b with
  | zero => simp [Midfall.Assumptions.lowDigits]
  | succ k ih =>
      cases b with
      | zero => simp [Midfall.Assumptions.lowDigits]
      | succ b =>
          rw [Nat.succ_min_succ]
          simp only [Midfall.Assumptions.lowDigits, List.take_succ_cons, ih]

/-- **The cut, as arithmetic.** In words: `truncate numBits x` is the value of `x` modulo
    `256 ^ m`, cast back into the field, where `m` is the number of bytes kept,
    `b = ⌈⌈numBits / 8⌉ / 2⌉`, clamped to the 32 bytes of the repr (`List.take` clamps where the
    Rust slice would panic). Generalises `truncate_eq_cutX3` (which is the case `numBits = 255`).
    Used by `atMost_truncate_fibre` and `not_card_truncate_fibre_le`. -/
theorem truncate_eq_mod (numBits : ℕ) (x : Fr p) :
    truncate numBits x =
      ((x.val % 256 ^ min (divCeil (divCeil numBits 8) 2) 32 : ℕ) : Fr p) := by
  -- The repr is the 32 lowest digits of `x.val` (`lowDigits_go`); keeping `b` of them is the
  -- `min b 32` lowest digits (`take_lowDigits`), which read back as the value modulo `256 ^ m`
  -- (`bytesToNatLE_natToBytesLE`).
  have hd : ∀ n k : ℕ, (natToBytesLE n k).data.toList = Midfall.Assumptions.lowDigits n k :=
    fun n k => by
      rw [natToBytesLE, natToBytesLowFirst, Midfall.Assumptions.lowDigits_go]
      rfl
  have h : ByteArray.mk (((frToRepr x).data.toList.take (divCeil (divCeil numBits 8) 2)).toArray) =
      natToBytesLE x.val (min (divCeil (divCeil numBits 8) 2) 32) := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [frToRepr, hd, hd, take_lowDigits]
  unfold truncate
  dsimp only
  rw [h, bytesToNatLE_natToBytesLE]

/-- **The fibres of a reduction modulo `M`.** In words: for `M > 0`, at most `⌈p / M⌉` field
    elements `x` have the same value of `x.val % M` (read back in the field).
    Used by `atMost_truncate_fibre`. -/
theorem atMost_mod_fibre (M : ℕ) (hM : 0 < M) (c : Fr p) :
    AtMost {x : Fr p | ((x.val % M : ℕ) : Fr p) = c} ((p + M - 1) / M) := by
  -- Strategy: inject the fibre into `{0, …, ⌈p / M⌉ - 1}` by `x ↦ x.val / M`.
  -- 1. Into: `x.val < p`, so `(x.val / M + 1) * M ≤ p + M - 1`.
  -- 2. Injective on the fibre: `x.val % M ≤ x.val < p`, so equal casts mean equal residues
  --    modulo `M`; with equal quotients, `x.val = y.val` (`Nat.div_add_mod`), so `x = y`.
  -- 3. `Set.encard_le_encard_of_injOn`.
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hmaps : Set.MapsTo (fun x : Fr p => x.val / M) {x : Fr p | ((x.val % M : ℕ) : Fr p) = c}
      (↑(Finset.range ((p + M - 1) / M)) : Set ℕ) := by
    -- Step 1.
    intro x _
    simp only [Finset.coe_range, Set.mem_Iio]
    have h1 : x.val / M * M ≤ x.val := Nat.div_mul_le_self _ _
    have h2 : x.val < p := ZMod.val_lt x
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le hM, Nat.succ_mul]
    generalize x.val / M * M = a at h1 ⊢
    omega
  have hinj : Set.InjOn (fun x : Fr p => x.val / M) {x : Fr p | ((x.val % M : ℕ) : Fr p) = c} := by
    -- Step 2.
    intro x hx y hy heq
    simp only [Set.mem_ofPred_eq] at hx hy heq
    have hlt : ∀ z : Fr p, z.val % M < p := fun z => (Nat.mod_le _ _).trans_lt (ZMod.val_lt z)
    have hmod : x.val % M = y.val % M := by
      have := (ZMod.natCast_eq_natCast_iff' (x.val % M) (y.val % M) p).1 (hx.trans hy.symm)
      rwa [Nat.mod_eq_of_lt (hlt x), Nat.mod_eq_of_lt (hlt y)] at this
    apply ZMod.val_injective
    rw [← Nat.div_add_mod x.val M, ← Nat.div_add_mod y.val M, heq, hmod]
  -- Step 3.
  unfold AtMost
  calc {x : Fr p | ((x.val % M : ℕ) : Fr p) = c}.encard
      ≤ (↑(Finset.range ((p + M - 1) / M)) : Set ℕ).encard :=
        Set.encard_le_encard_of_injOn hmaps hinj
    _ = ((p + M - 1) / M : ℕ) := by rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- **Each value of the cut has few preimages, for every width.**

    * In words: at most `⌈p / 2^k⌉` field elements are cut by `truncate numBits` to the same
      value, where `k = 8 * min b 32` is the number of bits the cut really keeps (the repr has 32
      bytes). This is `card_truncate_fibre_le` with `truncMult` written out, for every `p` and
      `numBits`.
    * Hypotheses: none.
    * Does not say: that the bound is attained.
    * Proof: `truncate_eq_mod`, `256 ^ m = 2 ^ (8m)`, then `atMost_mod_fibre`. -/
theorem atMost_truncate_fibre (numBits : ℕ) (c : Fr p) :
    AtMost {x : Fr p | truncate numBits x = c}
      ((p + 2 ^ (8 * min (divCeil (divCeil numBits 8) 2) 32) - 1) /
        2 ^ (8 * min (divCeil (divCeil numBits 8) 2) 32)) := by
  -- Rewrite the fibre with `truncate_eq_mod` and the modulus as a power of two.
  have hset : {x : Fr p | truncate numBits x = c} =
      {x : Fr p | ((x.val % 2 ^ (8 * min (divCeil (divCeil numBits 8) 2) 32) : ℕ) : Fr p) = c} := by
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, truncate_eq_mod, pow_mul]
    norm_num
  rw [hset]
  exact atMost_mod_fibre _ (by positivity) c

/-- **Each value of the cut has at most `truncMult` preimages.**

    * In words: at most `⌈p / 2^(8b)⌉` field elements are cut by `truncate numBits` to the same
      value, `b = min ⌈⌈numBits / 8⌉ / 2⌉ 32` the number of bytes kept. At the deployed
      `numBits = 255`, `b = 16`: at most `⌈p / 2^128⌉`.
    * Hypotheses: none (since C4, `truncMult` caps `b` at the 32 bytes of the repr).
    * Does not say: that the bound is attained.
    * Proof: `truncMult` unfolds to the bound of `atMost_truncate_fibre`. -/
theorem card_truncate_fibre_le (numBits : ℕ) (c : Fr p) :
    AtMost {x : Fr p | truncate numBits x = c} (truncMult p numBits) :=
  -- `truncMult p numBits` is, after its `let`, the bound of `atMost_truncate_fibre`.
  atMost_truncate_fibre numBits c

/-- **The fibre bound under a condition** (from before C4, kept for its users).

    * In words: as `card_truncate_fibre_le`. Before C4, `truncMult` did not cap the bytes at 32,
      and the bound held only when `b = ⌈⌈numBits / 8⌉ / 2⌉ ≤ 32` or `p ≤ 2 ^ 256`; since C4 it
      holds always.
    * Hypotheses: `hb`, no longer needed.
    * Does not say: anything more than `card_truncate_fibre_le`.
    * Proof: `card_truncate_fibre_le`. -/
theorem card_truncate_fibre_le_of (numBits : ℕ)
    (hb : divCeil (divCeil numBits 8) 2 ≤ 32 ∨ p ≤ 2 ^ 256) (c : Fr p) :
    AtMost {x : Fr p | truncate numBits x = c} (truncMult p numBits) :=
  -- The hypothesis is not needed since C4; it is passed to a constant function only so that the
  -- frozen signature keeps its name `hb`.
  (fun _ => card_truncate_fibre_le numBits c) hb

/-- **The uncapped count is not a fibre bound** (the record of statement change C4).

    * In words: there is a prime `q` and a value whose fibre under `truncate 520` has more than
      `⌈q / 2^(8·b)⌉` elements, `b = ⌈⌈520 / 8⌉ / 2⌉ = 33` the number of bytes asked for. That
      count is what `truncMult` was before C4 (2026-12-27), when `card_truncate_fibre_le` was
      false; C4 caps `b` at 32 in `truncMult`, and this theorem records why.
    * The counterexample: a prime `2 ^ 256 < q ≤ 2 ^ 257` (Bertrand's postulate). The uncapped
      count is `⌈q / 2^264⌉ = 1`; but the repr has only 32 bytes, so the cut is
      `x ↦ x.val % 2^256`, and both `0` and `2 ^ 256` are cut to `0`. (Where the Lean port clamps
      to 32 bytes, the Rust slice would panic; not reachable at the deployed `numBits = 255`.)
    * Does not say: anything about the capped `truncMult` (`card_truncate_fibre_le` bounds it).
    * Proof: as above; `Set.encard_pair` for the two preimages. -/
theorem not_card_truncate_fibre_le :
    ∃ (q : ℕ) (_ : Fact (Nat.Prime q)) (c : Fr q),
      ¬ AtMost {x : Fr q | truncate 520 x = c}
        ((q + 2 ^ (8 * divCeil (divCeil 520 8) 2) - 1) / 2 ^ (8 * divCeil (divCeil 520 8) 2)) := by
  -- Strategy.
  -- 1. Bertrand: a prime `q` with `2 ^ 256 < q ≤ 2 ^ 257`.
  -- 2. The uncapped count is `1`: `b = 33`, and `2 ^ 264 ≤ q + 2 ^ 264 - 1 < 2 * 2 ^ 264`.
  -- 3. `0` and `2 ^ 256` are distinct elements of `Fr q` (their values differ), both cut to `0`
  --    (`truncate_eq_mod`, with `min 33 32 = 32`).
  -- 4. A set with two elements has `encard ≥ 2 > 1`.
  obtain ⟨q, hq, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (2 ^ 256) (by positivity)
  have hfact : Fact (Nat.Prime q) := ⟨hq⟩
  have : NeZero q := ⟨hq.ne_zero⟩
  refine ⟨q, hfact, 0, fun h => ?_⟩
  -- Step 2. The powers of two stay symbolic (`generalize`): no large numeral is evaluated.
  have hb : divCeil (divCeil 520 8) 2 = 33 := by decide
  have hNM : 2 * 2 ^ 256 ≤ 2 ^ (8 * 33) := by
    rw [show 8 * 33 = 8 + 256 from rfl, pow_add]
    exact Nat.mul_le_mul_right _ (by decide)
  have hmult : (q + 2 ^ (8 * divCeil (divCeil 520 8) 2) - 1) / 2 ^ (8 * divCeil (divCeil 520 8) 2)
      = 1 := by
    rw [hb]
    have hq1 : 1 ≤ q := hq.one_lt.le
    apply Nat.div_eq_of_lt_le
    · generalize 2 ^ (8 * 33) = M at hNM ⊢
      omega
    · generalize 2 ^ (8 * 33) = M at hNM ⊢
      generalize 2 ^ 256 = N at hNM hhi
      omega
  rw [hmult] at h
  -- Step 3.
  set a : Fr q := ((2 ^ 256 : ℕ) : Fr q) with ha
  have hval : a.val = 2 ^ 256 := by
    rw [ha, ZMod.val_natCast, Nat.mod_eq_of_lt hlo]
  have hne : (0 : Fr q) ≠ a := by
    intro h0
    have h0' := congrArg ZMod.val h0
    rw [hval, ZMod.val_zero] at h0'
    exact pow_ne_zero 256 two_ne_zero h0'.symm
  have h32 : (256 : ℕ) ^ min 33 32 = 2 ^ 256 := by
    rw [min_eq_right (by decide : 32 ≤ 33)]
    calc (256 : ℕ) ^ 32 = (2 ^ 8) ^ 32 := rfl
      _ = 2 ^ 256 := by rw [← pow_mul]
  have hcut : ∀ x : Fr q, x.val % 2 ^ 256 = 0 → truncate 520 x = 0 := by
    intro x hx
    rw [truncate_eq_mod, hb, h32, hx, Nat.cast_zero]
  have hsub : ({0, a} : Set (Fr q)) ⊆ {x : Fr q | truncate 520 x = 0} := by
    intro x hx
    rcases hx with rfl | rfl
    · exact hcut 0 (by rw [ZMod.val_zero, Nat.zero_mod])
    · exact hcut a (by rw [hval, Nat.mod_self])
  -- Step 4.
  have h2 := (Set.encard_le_encard hsub).trans h
  rw [Set.encard_pair hne] at h2
  norm_num at h2

end Midfall.Security
