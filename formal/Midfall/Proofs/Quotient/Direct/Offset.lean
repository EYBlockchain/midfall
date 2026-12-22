import Midfall.Gen.Plan.Direct.Place

/-!
# Midfall.Proofs.Quotient.Direct.Offset: things that lie one after the other

## Purpose
The direct quotient puts its vectors and tables one after the other in memory, and its coefficient
lists one after the other in the key's table. `offsetOf size l x` is where `x` starts. This file has
the two facts that every read and write needs: different things do not overlap and all end before
the sum of the sizes; and the word number `i` of a list is the word `offsetOf + i` of all lists
together. Coverage and algebra both use them. Layer: quotient compiler (SPEC §7).

## Main definitions
None.

## Main statements
* `offsetOf_end`: a thing ends before the sum of all sizes.
* `offsetOf_apart`: two different things do not overlap.
* `flatMap_offset`: word `i` of an element, in the concatenation.
* `area_end`, `area_apart`: the first two for the areas of a placed program.

## Proof strategy
Induction on the list: the head starts at 0, and everything else starts after it.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Place.lean` (`offsetOf`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient.Direct
open Midfall.Halo2 Midfall.Gen.Direct

section
variable {α : Type} [DecidableEq α] {size : α → Nat}

/-- The head starts at 0. -/
theorem offsetOf_head (x : α) (l : List α) : offsetOf size (x :: l) x = 0 := by
  simp [offsetOf]

/-- Everything else starts after the head. -/
theorem offsetOf_tail {x y : α} (l : List α) (h : y ≠ x) :
    offsetOf size (y :: l) x = size y + offsetOf size l x := by
  simp [offsetOf, h]

/-- **Every element ends before the sum of the sizes.** -/
theorem offsetOf_end {x : α} : ∀ {l : List α}, x ∈ l → offsetOf size l x + size x ≤ (l.map size).sum
  | y :: l, h => by
      by_cases e : y = x
      · subst e; simp [offsetOf_head]
      · have := offsetOf_end (l := l) (by simpa [Ne.symm e] using h)
        rw [offsetOf_tail l e, List.map_cons, List.sum_cons]
        omega

/-- **Two different elements do not overlap.** -/
theorem offsetOf_apart {x y : α} (hxy : x ≠ y) : ∀ {l : List α}, x ∈ l → y ∈ l →
    offsetOf size l x + size x ≤ offsetOf size l y ∨ offsetOf size l y + size y ≤ offsetOf size l x
  | z :: l, hx, hy => by
      by_cases ex : z = x
      · subst ex
        rw [offsetOf_head, offsetOf_tail l hxy]
        omega
      · by_cases ey : z = y
        · subst ey
          rw [offsetOf_head, offsetOf_tail l ex]
          omega
        · have := offsetOf_apart hxy (l := l) (by simpa [Ne.symm ex] using hx)
            (by simpa [Ne.symm ey] using hy)
          rw [offsetOf_tail l ex, offsetOf_tail l ey]
          omega

/-- **Word `i` of an element is word `offsetOf + i` of the concatenation.** -/
theorem flatMap_offset {β : Type} (f : α → List β) {x : α} {i : Nat} (hi : i < (f x).length) :
    ∀ {l : List α}, x ∈ l →
      (l.flatMap f)[offsetOf (fun a => (f a).length) l x + i]? = (f x)[i]?
  | y :: l, h => by
      by_cases e : y = x
      · subst e
        rw [offsetOf_head, Nat.zero_add, List.flatMap_cons, List.getElem?_append_left hi]
      · rw [offsetOf_tail l e, List.flatMap_cons, List.getElem?_append_right (by omega),
          show (f y).length + offsetOf (fun a => (f a).length) l x + i - (f y).length =
            offsetOf (fun a => (f a).length) l x + i by omega]
        exact flatMap_offset f hi (by simpa [Ne.symm e] using h)

end

section
variable {p : ℕ} (D : Placed p) {a b : Area (Fr p)}

/-- **An area ends before the end of all areas**, in words of the region `msm`. -/
theorem area_end (h : a ∈ D.areas) : D.areaAt a + a.size ≤ 2 + D.P.m + D.areaWords := by
  have := offsetOf_end (size := Area.size) h
  simp only [Placed.areaAt, Placed.areaWords]
  omega

/-- **Two different areas do not overlap.** -/
theorem area_apart (h : a ∈ D.areas) (h' : b ∈ D.areas) (hab : a ≠ b) :
    D.areaAt a + a.size ≤ D.areaAt b ∨ D.areaAt b + b.size ≤ D.areaAt a := by
  have := offsetOf_apart (size := Area.size) hab h h'
  simp only [Placed.areaAt]
  omega

/-- An area starts after the powers of `y`. -/
theorem area_start (a : Area (Fr p)) : 2 + D.P.m ≤ D.areaAt a := by
  simp [Placed.areaAt]

end

end Midfall.Proofs.Quotient.Direct
