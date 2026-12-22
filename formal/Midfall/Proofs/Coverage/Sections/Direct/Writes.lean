import Midfall.Proofs.Coverage.Sections.Direct.Memory

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Writes: what a write keeps

## Purpose
The section of the direct quotient writes the sums, the powers of `y`, the vectors and tables, and
the result. Each write makes some words meaningful and must not lose those that were written before.
This file has one lemma for each of the five kinds of writes. Layer: coverage (SPEC §3, §11).

## Main definitions
* `Part D a n S`: the first `n` words of the area `a` are written.

## Main statements
* `Mem.write_sel`, `Mem.write_numer`: a bucket, the main sum.
* `Mem.write_spow`: a power of `y`.
* `Mem.write_area`, `Part.write`, `Mem.add`: words of an area; an area that is complete.
* `Mem.write_data`: a word of `data`.
* `Mem.join`: the slots that are meaningful at both of two ends.

## Proof strategy
A word that was meaningful is either one of the written ones or does not overlap them
(`has_write_same`, `has_write_keep`); which of the two is linear arithmetic on the addresses. The
lines are the same for each kind of slot, so they are one tactic, `keep`.

## Assumptions
None beyond `Fits`.

## Not covered
Nothing.

## References
PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct
open Midfall.Proofs.Quotient.Direct

variable {p : ℕ} {L : Layout} {D : Placed p} {z y : Nat} {As : List (Area (Fr p))} {S : DSet}

/-- `keep h, addrs, order` closes `(S.write L r i w).has L q j = true` from `h : S.has L q j = true`
    when the two do not overlap: `addrs` are the addresses of the regions; the inequalities are in
    the context. -/
macro "keep " h:term ", " a:term : tactic =>
  `(tactic| (refine has_write_keep $h ?_
             obtain ⟨a1, a2, a3, a4, a5, a6⟩ := $a
             simp only [a1, a2, a3, a4, a5, a6]
             omega))

/-- The words written so far of an area that is not complete. -/
def Part (L : Layout) (D : Placed p) (a : Area (Fr p)) (n : Nat) (S : DSet) : Prop :=
  ∀ i < n, S.has L "msm" (D.areaAt a + i) = true

/-- Addresses that are none of memory are not written. -/
theorem Fits.far (h : Fits L D) (hM : Mem L D z y As S) {r q : RegionName} {i w j : Nat}
    (hr : L.addr r i + 32 * w ≤ D.A.top) (hj : 2 ^ 256 ≤ L.addr q j) :
    (S.write L r i w).has L q j = true := by
  have := h.order
  exact has_write_keep (hM.far q j hj) (.inr (by omega))

/-- **A store into a bucket**: the next one, or one that was written before. -/
theorem Mem.write_sel (h : Fits L D) (hM : Mem L D z y As S) {i z' : Nat} (hi : i < D.A.nsel)
    (hiz : i ≤ z) (hz : z' ≤ z ∨ z' = i + 1) : Mem L D z' y As (S.write L "sel" i 1) := by
  have o := h.order
  have oy := L.bounded "spow"
  constructor
  · exact fun j hj => by keep hM.dat j hj, h.addrs
  · exact fun j hj => by keep hM.vk j hj, h.addrs
  · exact fun r j hj => h.far hM (by rw [h.addrs.2.2.1]; omega) hj
  · keep hM.r, h.addrs
  · intro j hj hjz
    by_cases e : j = i
    · subst e; exact has_write_same (Nat.le_refl _) (by omega)
    · keep hM.sel j hj (by omega), h.addrs
  · intro hn
    keep hM.numer (by omega), h.addrs
  · exact fun j hj => by keep hM.spow j hj, h.addrs
  · exact hM.sub
  · exact fun a ha j hj => by
      have := area_start D a
      keep hM.area a ha j hj, h.addrs

/-- **A store into the main sum**, when all buckets are zeroed. -/
theorem Mem.write_numer (h : Fits L D) (hM : Mem L D z y As S) (hz : D.A.nsel ≤ z) :
    Mem L D (D.A.nsel + 1) y As (S.write L "numer" 0 1) := by
  have o := h.order
  constructor
  · exact fun j hj => by keep hM.dat j hj, h.addrs
  · exact fun j hj => by keep hM.vk j hj, h.addrs
  · exact fun r j hj => h.far hM (by rw [h.addrs.2.2.2.1]; omega) hj
  · keep hM.r, h.addrs
  · exact fun j hj _ => by keep hM.sel j hj (by omega), h.addrs
  · exact fun _ => has_write_same (Nat.le_refl _) (by omega)
  · exact fun j hj => by keep hM.spow j hj, h.addrs
  · exact hM.sub
  · exact fun a ha j hj => by
      have := area_start D a
      keep hM.area a ha j hj, h.addrs

/-- **A store of the next power of `y`.** -/
theorem Mem.write_spow (h : Fits L D) (hM : Mem L D z y As S) (hy : y < D.P.m) :
    Mem L D z (y + 1) As (S.write L "spow" y 1) := by
  have o := h.order
  constructor
  · exact fun j hj => by keep hM.dat j hj, h.addrs
  · exact fun j hj => by keep hM.vk j hj, h.addrs
  · exact fun r j hj => h.far hM (by rw [h.addrs.2.2.2.2.1]; omega) hj
  · keep hM.r, h.addrs
  · exact fun j hj hj' => by keep hM.sel j hj hj', h.addrs
  · exact fun hn => by keep hM.numer hn, h.addrs
  · intro j hj
    by_cases e : j = y
    · subst e; exact has_write_same (Nat.le_refl _) (by omega)
    · keep hM.spow j (by omega), h.addrs
  · exact hM.sub
  · exact fun a ha j hj => by
      have := area_start D a
      keep hM.area a ha j hj, h.addrs

/-- **A write inside an area** keeps everything else, and the areas that were complete. -/
theorem Mem.write_area (h : Fits L D) (hM : Mem L D z y As S) (hy : y ≤ D.P.m)
    {a : Area (Fr p)} (ha : a ∈ D.areas) {k w : Nat} (hk : k + w ≤ a.size) :
    Mem L D z y As (S.write L "msm" (D.areaAt a + k) w) := by
  have o := h.order
  have e1 := area_end D ha
  have e2 := area_start D a
  constructor
  · exact fun j hj => by keep hM.dat j hj, h.addrs
  · exact fun j hj => by keep hM.vk j hj, h.addrs
  · exact fun r j hj => h.far hM (by rw [h.addrs.2.2.2.2.2]; omega) hj
  · keep hM.r, h.addrs
  · exact fun j hj hj' => by keep hM.sel j hj hj', h.addrs
  · exact fun hn => by keep hM.numer hn, h.addrs
  · exact fun j hj => by keep hM.spow j hj, h.addrs
  · exact hM.sub
  · intro b hb j hj
    by_cases e : b = a
    · subst e
      by_cases hin : k ≤ j ∧ j < k + w
      · exact has_write_same (by omega) (by omega)
      · keep hM.area b hb j hj, h.addrs
    · have := area_apart D (hM.sub b hb) ha e
      keep hM.area b hb j hj, h.addrs

/-- The next words of an area. -/
theorem Part.write (h : Fits L D) {a : Area (Fr p)} {n w : Nat} (hP : Part L D a n S) :
    Part L D a (n + w) (S.write L "msm" (D.areaAt a + n) w) := by
  intro j hj
  by_cases e : j < n
  · keep hP j e, h.addrs
  · exact has_write_same (by omega) (by omega)

/-- An area of which nothing is written. -/
theorem Part.zero {a : Area (Fr p)} : Part L D a 0 S := fun _ h => absurd h (Nat.not_lt_zero _)

/-- **An area that is complete.** -/
theorem Mem.add (hM : Mem L D z y As S) {a : Area (Fr p)} (ha : a ∈ D.areas)
    (hP : Part L D a a.size S) : Mem L D z y (As ++ [a]) S :=
  { hM with
    sub := fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · exact hM.sub b hb
      · rw [List.mem_singleton.mp hb]; exact ha
    area := fun b hb => by
      rcases List.mem_append.mp hb with hb | hb
      · exact hM.area b hb
      · rw [List.mem_singleton.mp hb]; exact hP }

/-- **A store into a word of `data`.** -/
theorem Mem.write_data (h : Fits L D) (hM : Mem L D z y As S) {a : Nat}
    (ha : InData D.A.toMainMap a) :
    Mem L D z y As (S.write L "data" (dataIx D.A.dataBase a) 1) := by
  have o := h.order
  obtain ⟨h1, h2, h3⟩ := ha
  have hw : dataIx D.A.dataBase a < (L.region "data").words := by rw [o.1, dataIx]; omega
  constructor
  · intro j hj
    by_cases e : j = dataIx D.A.dataBase a
    · subst e; exact has_write_same (Nat.le_refl _) (by omega)
    · keep hM.dat j hj, h.addrs
  · exact fun j hj => by keep hM.vk j hj, h.addrs
  · exact fun r j hj => h.far hM (by rw [h.addrs.1]; omega) hj
  · keep hM.r, h.addrs
  · exact fun j hj hj' => by keep hM.sel j hj hj', h.addrs
  · exact fun hn => by keep hM.numer hn, h.addrs
  · exact fun j hj => by keep hM.spow j hj, h.addrs
  · exact hM.sub
  · exact fun b hb j hj => by keep hM.area b hb j hj, h.addrs

/-- **The slots that are meaningful at both of two ends** of a function. -/
theorem Mem.join {S' : DSet} (hM : Mem L D z y As S) (hM' : Mem L D z y As S') :
    Mem L D z y As (S.join S') where
  dat := fun j hj => (DSet.has_join_iff ..).mpr ⟨hM.dat j hj, hM'.dat j hj⟩
  vk := fun j hj => (DSet.has_join_iff ..).mpr ⟨hM.vk j hj, hM'.vk j hj⟩
  far := fun r j hj => (DSet.has_join_iff ..).mpr ⟨hM.far r j hj, hM'.far r j hj⟩
  r := (DSet.has_join_iff ..).mpr ⟨hM.r, hM'.r⟩
  sel := fun j hj hz => (DSet.has_join_iff ..).mpr ⟨hM.sel j hj hz, hM'.sel j hj hz⟩
  numer := fun hz => (DSet.has_join_iff ..).mpr ⟨hM.numer hz, hM'.numer hz⟩
  spow := fun j hj => (DSet.has_join_iff ..).mpr ⟨hM.spow j hj, hM'.spow j hj⟩
  sub := hM.sub
  area := fun a ha j hj => (DSet.has_join_iff ..).mpr ⟨hM.area a ha j hj, hM'.area a ha j hj⟩

/-- Fewer areas. -/
theorem Mem.fewer {As' : List (Area (Fr p))} (hM : Mem L D z y As S) (h : ∀ a ∈ As', a ∈ As) :
    Mem L D z y As' S :=
  { hM with sub := fun a ha => hM.sub a (h a ha), area := fun a ha => hM.area a (h a ha) }

end Midfall.Proofs.Coverage.Direct
