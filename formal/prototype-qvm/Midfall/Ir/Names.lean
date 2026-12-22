import Std.Data.String.ToNat

/-!
# Midfall.Ir.Names: indexed names (`x4_pow_3`)

## Purpose
The generator prints families of variables whose names end in an index: `x4_pow_0`, `x4_pow_1`,
… A proof about such a block has to tell these names apart from each other and from the other
names in scope (`v`, `x4`, `r`). Proving `x4_pow_3 ≠ v` on strings by hand cost 39 lines in the
first slice (SPEC §18.7); this file proves the two facts once. Builders that print indexed
names build them with `idxName`, so no lemma has to relate an interpolated string to it. Layer 2
(`Ir`) of SPEC §5.3.

## Main definitions
* `idxName base k`: the name `base` followed by the decimal digits of `k`.
* `idxFree b s`: a test, decided by evaluation on concrete strings, that `s` is no indexed name
  with base `b`.

## Main statements
* `idxName_inj`: indexed names with the same base are equal only for equal indices.
* `idxName_ne`: if `idxFree b s` evaluates to `true`, no indexed name with base `b` is `s`.

## Proof strategy
`idxName_inj`: cancel the common prefix, then injectivity of `Nat.repr` (core's `Nat.repr_inj`).
`idxName_ne`: the characters of `idxName b k` are those of `b` followed by the non-empty list of
decimal digits of `k`; `idxFree` fails on exactly such lists, by one of its three conjuncts.

## Assumptions
None.

## References
SPEC §18.7 ("Names with an index are strings"); PLAN §3 decision 44. Proved in the second slice
(SPEC §18.8) and moved here.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- The name `base` followed by the decimal digits of `k` (`idxName "x4_pow_" 3 = "x4_pow_3"`).
    It is the same string as the interpolation `s!"{base}{k}"`. -/
def idxName (base : String) (k : Nat) : String := base ++ toString k

/-- The characters of a numeral are its decimal digits. Used by `idxName_ne`. -/
theorem toList_toString (k : Nat) : (toString k).toList = Nat.toDigits 10 k := by
  simp [toString, Nat.repr]

/-- **Indexed names are injective in the index**: `idxName b i = idxName b j` only if `i = j`.

    No hypothesis: the prefix cancels and decimal numerals are injective.

    What it does not say: anything about names with different bases (`"a1" ++ "1"` and
    `"a" ++ "11"` are the same string).

    Used by the opening family's triple and meaning (`Midfall.Proofs.Coverage.pw_notin`,
    `Midfall.Proofs.Algebra.look_pV`). -/
theorem idxName_inj {b : String} {i j : Nat} (h : idxName b i = idxName b j) : i = j := by
  simp only [idxName, String.append_right_inj] at h
  exact Nat.repr_inj.mp h

/-- `s` is no indexed name with base `b`: it does not start with `b`, or what follows `b` is empty
    or has a character that is not a decimal digit. A `Bool`, so that `idxFree "x4_pow_" "v"` is
    closed by `rfl` or `decide`. -/
def idxFree (b s : String) : Bool :=
  !(b.toList.isPrefixOf s.toList && b.toList.length < s.toList.length &&
    (s.toList.drop b.toList.length).all Char.isDigit)

/-- **The decidable test is sound**: if `idxFree b s` evaluates to `true`, then no indexed name
    with base `b` is `s`, whatever the index.

    Hypothesis: `h`, the test, closed by evaluation for concrete `b` and `s`.

    What it does not say: the converse (the test is exact, but that is not needed).

    Used wherever an indexed name is told apart from a fixed name: the `x4` block's triple, its
    meaning, and the slice's composition. -/
theorem idxName_ne {b s : String} (h : idxFree b s = true) (k : Nat) : idxName b k ≠ s := by
  -- Strategy: the characters of `idxName b k` are `b` followed by the non-empty digits of `k`;
  -- each of the three ways `idxFree` can hold contradicts that.
  rintro rfl
  have hd : (Nat.toDigits 10 k) ≠ [] := Nat.toDigits_ne_nil
  simp only [idxFree, idxName, String.toList_append, toList_toString, Bool.not_eq_true',
    Bool.and_eq_false_iff] at h
  rcases h with (h | h) | h
  · have : (b.toList.isPrefixOf (b.toList ++ Nat.toDigits 10 k)) = true :=
      List.isPrefixOf_iff_prefix.mpr (List.prefix_append _ _)
    rw [this] at h; cases h
  · simp only [List.length_append, decide_eq_false_iff_not] at h
    have := List.length_pos_iff.mpr hd; omega
  · simp only [List.drop_left, List.all_eq_false] at h
    obtain ⟨c, hc, hn⟩ := h
    rw [Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc] at hn
    exact absurd hn (by decide)

end Midfall.Ir
