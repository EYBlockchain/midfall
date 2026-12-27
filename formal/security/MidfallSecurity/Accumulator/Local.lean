import Midfall.Reference.AccumulatorVerdict
import MidfallSecurity.Core.Count
import MidfallSecurity.Core.Batch

/-!
# Accumulator.Local: what the accumulator layer needs beyond Core

## What this file is
The batching weights and `batchErr` are Core's (`Core/Batch.lean`, SECURITY-SPEC §5.3); this
file adds what Core does not provide: `ncard_le_batchErr` (the supremum bounds each of its
sets), the number of bits `truncate` keeps, and the fibre count of `truncate`.

## What it is for
The fold bounds of T5 (`Accumulator/Fold.lean`) are stated with Core's `batchErr`.

## Where it sits
Imports the Reference accumulator verdict, `Core/Count` and `Core/Batch`. Used by every file of
`Accumulator/`.

## The main declarations
`ncard_le_batchErr`, `truncBits`, `truncate_fibre_atMost`.

## How to read it
`truncBits` and `truncate_fibre_atMost` are kept here rather than replaced by Core's `truncMult`
and `card_truncate_fibre_le` (`Core/Sampler.lean`): Core's count reads `8 · b` bits for
`b = ⌈⌈numBits / 8⌉ / 2⌉` bytes, but `truncate` cuts a 32-byte representation, so it keeps
`8 · min b 32` bits. The two agree for `numBits ≤ 512` (all deployed values); for larger
`numBits` and `p > 2 ^ 256` Core's bound is too small (see the docstring of `truncBits`).

## What it does not do
No bound on `batchErr` for three or more truncated weights (open, SPEC §10.1).
-/

set_option autoImplicit false

namespace Midfall.Security.Accumulator

open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **A non-zero error vector has at most `batchErr` bad challenges.**
    In words: Core's `batchErr` bounds each of the sets it is the supremum of.
    Hypotheses: `he`, the vector is not zero. Does not say: that the bound is small.
    Not in Core (`Core/Batch.lean` states only the two bounds on `batchErr`); used by
    `atMost_foldBad`. -/
theorem ncard_le_batchErr (F : Features) (fc : FieldConsts (Fr p)) (n : ℕ)
    (e : Fin n → Fr p) (he : e ≠ 0) :
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e j = 0}
      ≤ batchErr F fc n := by
  -- `le_ciSup` at `⟨e, he⟩`; the family is bounded above by `Nat.card (Fr p)`, since every set
  -- of a finite type has at most that many elements.
  unfold batchErr
  refine le_ciSup (f := fun e : {e : Fin n → Fr p // e ≠ 0} =>
    Set.ncard {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e.1 j = 0})
    ⟨Nat.card (Fr p), ?_⟩ ⟨e, he⟩
  rintro _ ⟨e', rfl⟩
  exact Set.ncard_le_card _

/-- The number of low bits `truncate numBits` keeps: `8 · min b 32` for
    `b = ⌈⌈numBits / 8⌉ / 2⌉` bytes, 128 for `numBits = 255`. The `min` is there because
    `truncate` takes the first `b` bytes of the 32-byte little-endian representation
    (`frToRepr`), so it can never keep more than 256 bits. Core's `truncMult` has the same
    `min` since proposal C4 (2026-12-27); before it, the uncapped count was wrong at
    `numBits > 512` (`not_card_truncate_fibre_le`). -/
def truncBits (numBits : ℕ) : ℕ := 8 * min (divCeil (divCeil numBits 8) 2) 32

/-- The first `b` little-endian digits of `n` written on `32` digits are its first `min b 32`
    digits. Used by `truncate_eq_mod`. -/
theorem take_lowDigits_32 (n b : ℕ) :
    (Midfall.Assumptions.lowDigits n 32).take b = Midfall.Assumptions.lowDigits n (min b 32) := by
  -- Two facts by induction on the number of digits: `lowDigits n k` has length `k`, and its
  -- first `k` digits are those of any longer expansion. Then case on `b ≤ 32`.
  have hlen : ∀ k n : ℕ, (Midfall.Assumptions.lowDigits n k).length = k := by
    intro k
    induction k with
    | zero => intro n; rfl
    | succ k ih => intro n; simp [Midfall.Assumptions.lowDigits, ih]
  have ht : ∀ (k n j : ℕ), (Midfall.Assumptions.lowDigits n (k + j)).take k =
      Midfall.Assumptions.lowDigits n k := by
    intro k
    induction k with
    | zero => intro n j; rfl
    | succ k ih =>
        intro n j
        rw [Nat.succ_add]
        simp only [Midfall.Assumptions.lowDigits, List.take_succ_cons, ih]
  by_cases hb : b ≤ 32
  · rw [min_eq_left hb, ← ht b n (32 - b), Nat.add_sub_cancel' hb]
  · rw [min_eq_right (by omega), List.take_of_length_le (by rw [hlen]; omega)]

/-- **`truncate` keeps the low `truncBits numBits` bits of the value.**
    In words: `truncate numBits r` is the residue of `r.val` modulo `2 ^ truncBits numBits`,
    read back into the field. Generalises `truncate_eq_cutX3` (the case `numBits = 255`,
    `Proofs/Algebra/Stages/TranscriptStep.lean`) to every `numBits`. -/
theorem truncate_eq_mod (numBits : ℕ) (r : Fr p) :
    truncate numBits r = ((r.val % 2 ^ truncBits numBits : ℕ) : Fr p) := by
  -- The 32 bytes of `frToRepr` are the digits of `r.val`; the kept bytes are its first
  -- `min b 32` digits (`take_lowDigits_32`), which read back as `r.val % 256 ^ min b 32`.
  have hd : ∀ n k : ℕ, (natToBytesLE n k).data.toList = Midfall.Assumptions.lowDigits n k :=
    fun n k => by
      rw [natToBytesLE, natToBytesLowFirst, Midfall.Assumptions.lowDigits_go]
      rfl
  have h : ∀ b : ℕ, ByteArray.mk (((frToRepr r).data.toList.take b).toArray) =
      natToBytesLE r.val (min b 32) := by
    intro b
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [frToRepr, hd, hd, take_lowDigits_32]
  have hpow : ∀ k : ℕ, (256 : ℕ) ^ k = 2 ^ (8 * k) := fun k => by
    rw [pow_mul]; norm_num
  rw [truncate, h, bytesToNatLE_natToBytesLE, hpow, truncBits]

/-- **Fibre of the 128-bit cut**: at most `⌈p / 2^k⌉` scalars truncate to a given value,
    `k = truncBits numBits`.
    Proof: `truncate numBits r = ((r.val % 2^k : ℕ) : Fr p)` (`truncate_eq_mod`); a residue class
    modulo `2^k` meets `[0, p)` in at most `⌈p / 2^k⌉` points. -/
theorem truncate_fibre_atMost (numBits : ℕ) (t : Fr p) :
    AtMost {r : Fr p | truncate numBits r = t}
      ((p + 2 ^ truncBits numBits - 1) / 2 ^ truncBits numBits) := by
  -- Strategy, with `M = 2 ^ k`: 1. on the fibre, `r.val % M = t.val`, because the residue is at
  -- most `r.val < p`, so its cast determines it; 2. hence `r ↦ r.val / M` is injective on the
  -- fibre (`Nat.div_add_mod`, `ZMod.val_injective`); 3. its image lies in
  -- `range ⌈p / M⌉`, since `r.val < p ≤ M · ⌈p / M⌉`.
  set M := 2 ^ truncBits numBits with hM
  have hM0 : 0 < M := Nat.pow_pos (by norm_num)
  have hp0 : 0 < p := (Fact.out : Nat.Prime p).pos
  set S := {r : Fr p | truncate numBits r = t} with hS
  -- Step 1.
  have hres : ∀ r ∈ S, r.val % M = t.val := by
    intro r hr
    simp only [hS, Set.mem_ofPred_eq, truncate_eq_mod] at hr
    have hlt : r.val % M < p := lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt r)
    rw [← hr, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  -- Step 2.
  have hinj : Set.InjOn (fun r : Fr p => r.val / M) S := by
    intro r hr r' hr' h
    apply ZMod.val_injective
    rw [← Nat.div_add_mod r.val M, ← Nat.div_add_mod r'.val M, hres r hr, hres r' hr']
    simp only at h
    rw [h]
  -- Step 3.
  have himg : (fun r : Fr p => r.val / M) '' S ⊆ ↑(Finset.range ((p + M - 1) / M)) := by
    rintro _ ⟨r, _, rfl⟩
    simp only [Finset.coe_range, Set.mem_Iio]
    apply Nat.div_lt_of_lt_mul
    have h1 := Nat.div_add_mod (p + M - 1) M
    have h2 := Nat.mod_lt (p + M - 1) hM0
    have h3 := ZMod.val_lt r
    generalize M * ((p + M - 1) / M) = A at h1 ⊢
    omega
  unfold AtMost
  rw [← hinj.encard_image]
  refine (Set.encard_le_encard himg).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

end Midfall.Security.Accumulator
