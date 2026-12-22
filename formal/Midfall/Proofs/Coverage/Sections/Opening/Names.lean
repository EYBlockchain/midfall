import Midfall.Ir.Names
import Midfall.Proofs.Coverage.Sections.Cuts

/-!
# Midfall.Proofs.Coverage.Sections.Opening.Names: indexed names and fresh names

## Purpose
The multi-open section declares families of names, `dx_0, dx_1, …`, whose lengths depend on the
plan. The check asks that every declared name is new. This file has the lemmas that decide it for
all lengths at once. Layer: coverage (SPEC §3, §11).

## Main definitions
* `Scope ns`: the names in scope at the section's cut are of the fixed list, with `r` and `success`.
* `fam b n ns`: the scope `ns` with `b0 … b(n-1)` declared.
* `FreshB b ns`: no name of the family `b` is in the scope.

## Main statements
* `idxName_apart`: indexed names with two bases that pass the test `idxApart` are different.
* `fam_next`, `FreshB.fam`, `FreshB.cons`: how freshness passes under declarations.

## Proof strategy
A test on the characters of two bases, closed by evaluation. The case that needs care is a base that
begins with another one, `dx_` and `dx_inv_`: the longer goes on with a character that is no digit.

## Assumptions
None.

## Not covered
Names of helpers (their scopes are their own).

## References
`Midfall/Ir/Names.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open Midfall Midfall.Ir

/-! ### Names -/

/-- **The names around the section**: any of the names in scope at a cut, among them `r` and
    `success`. -/
structure Scope (ns : List String) : Prop where
  /-- Only names of the fixed list. -/
  sub : ∀ x ∈ ns, x ∈ allNames
  /-- `r` is one. -/
  r : "r" ∈ ns
  /-- `success` is one. -/
  success : "success" ∈ ns

/-- A name outside the fixed list is fresh. The hypothesis is closed by evaluation. -/
theorem Scope.fresh {ns : List String} (h : Scope ns) {x : String}
    (hx : x ∉ allNames := by decide) : x ∉ ns := fun hn => hx (h.sub x hn)

/-- An indexed name is fresh if its base is not that of a name of the fixed list. -/
theorem Scope.idxFresh {ns : List String} (h : Scope ns) {b : String} (k : Nat)
    (hb : (allNames.all fun s => idxFree b s) = true := by decide) : idxName b k ∉ ns := by
  intro hn
  exact idxName_ne (List.all_eq_true.mp hb _ (h.sub _ hn)) k rfl

/-! ### Two bases -/

/-- The test of `idxName_apart` on the characters of the two bases: at some position both have a
    character, not the same; or the longer one goes on with a character that is no digit. -/
def apart : List Char → List Char → Bool
  | c :: l, c' :: l' => c != c' || apart l l'
  | [], c' :: _ => !c'.isDigit
  | c :: _, [] => !c.isDigit
  | [], [] => false

/-- The test on two bases, closed by evaluation: `idxApart "dx_" "dx_inv_" = true`. -/
def idxApart (b b' : String) : Bool := apart b.toList b'.toList

/-- **Indexed names with two bases that pass the test are different**, whatever the indices. -/
theorem idxName_apart {b b' : String} (h : idxApart b b' = true) (j k : Nat) :
    idxName b j ≠ idxName b' k := by
  -- Strategy: on lists, by recursion along the common prefix; where it ends, a base's character
  -- faces another one, or a decimal digit.
  have dig : ∀ (n : Nat) (c : Char) (u : List Char), (toString n).toList = c :: u →
      c.isDigit = true := fun n c u e => by
    rw [toList_toString] at e
    exact Nat.isDigit_of_mem_toDigits (b := 10) (n := n) (by decide) (by decide) (by simp [e])
  have ne : ∀ n : Nat, (toString n).toList ≠ [] := fun n => by
    rw [toList_toString]; exact Nat.toDigits_ne_nil
  have key : ∀ (l l' : List Char), apart l l' = true →
      l ++ (toString j).toList ≠ l' ++ (toString k).toList := by
    intro l
    induction l with
    | nil =>
        intro l' h e
        cases l' with
        | nil => cases h
        | cons c l' =>
            have := dig j c _ (by simpa using e)
            simp [apart, this] at h
    | cons c l ih =>
        intro l' h e
        cases l' with
        | nil =>
            have := dig k c _ (by simpa using e.symm)
            simp [apart, this] at h
        | cons c' l' =>
            simp only [List.cons_append, List.cons.injEq] at e
            simp only [apart, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
            exact ih l' (h.resolve_left fun hn => hn e.1) e.2
  intro e
  exact key _ _ h (by simpa [idxName] using congrArg String.toList e)

/-! ### Families of indexed names -/

/-- The scope `ns` with the names `b0 … b(k-1)` declared in that order (the last is innermost). -/
def fam (b : String) : Nat → List String → List String
  | 0, ns => ns
  | k + 1, ns => idxName b k :: fam b k ns

/-- What is in scope then. -/
theorem mem_fam {b : String} {n : Nat} {ns : List String} {x : String} :
    x ∈ fam b n ns ↔ (∃ k < n, x = idxName b k) ∨ x ∈ ns := by
  induction n with
  | zero => simp [fam]
  | succ n ih =>
      rw [fam, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, hk, rfl⟩ | h)
        · exact Or.inl ⟨n, by omega, rfl⟩
        · exact Or.inl ⟨k, by omega, rfl⟩
        · exact Or.inr h
      · rintro (⟨k, hk, rfl⟩ | h)
        · by_cases e : k = n
          · exact Or.inl (e ▸ rfl)
          · exact Or.inr (Or.inl ⟨k, by omega, rfl⟩)
        · exact Or.inr (Or.inr h)

/-- A name of the family. -/
theorem fam_idx {b : String} {n k : Nat} (ns : List String) (h : k < n) :
    idxName b k ∈ fam b n ns := mem_fam.mpr (Or.inl ⟨k, h, rfl⟩)

/-- The names around stay in scope. -/
theorem fam_sub {b : String} (n : Nat) {ns : List String} {x : String} (h : x ∈ ns) :
    x ∈ fam b n ns := mem_fam.mpr (Or.inr h)

/-- The next name of the family is fresh if it was before the family. -/
theorem fam_next {b : String} {n : Nat} {ns : List String} (h : idxName b n ∉ ns) :
    idxName b n ∉ fam b n ns := by
  rw [mem_fam]
  rintro (⟨k, hk, e⟩ | hn)
  · have := idxName_inj e; omega
  · exact h hn

/-- A name that is not one of the family's, and not around, is fresh. -/
theorem fam_fresh {b : String} {n : Nat} {ns : List String} {x : String}
    (hb : ∀ k, idxName b k ≠ x) (h : x ∉ ns) : x ∉ fam b n ns := by
  rw [mem_fam]
  rintro (⟨k, _, e⟩ | hn)
  · exact hb k e.symm
  · exact h hn

/-- The family is a prefix in front of the scope: leaving a block drops it. -/
theorem fam_append (b : String) (n : Nat) (ns : List String) : ∃ xs, fam b n ns = xs ++ ns := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih => obtain ⟨xs, e⟩ := ih; exact ⟨idxName b n :: xs, by rw [fam, e]; rfl⟩

/-! ### Fresh names -/

/-- No name of the family `b` is in the scope. -/
def FreshB (b : String) (ns : List String) : Prop := ∀ k, idxName b k ∉ ns

/-- Around the section, for a base that is not that of a fixed name. -/
theorem Scope.freshB {ns : List String} (h : Scope ns) {b : String}
    (hb : (allNames.all fun s => idxFree b s) = true) : FreshB b ns := fun k => h.idxFresh k hb

/-- Below a declared fixed name. -/
theorem FreshB.cons {b s : String} {ns : List String} (hs : idxFree b s = true)
    (h : FreshB b ns) : FreshB b (s :: ns) := fun k hk => by
  rcases List.mem_cons.mp hk with e | hk
  · exact idxName_ne hs k e
  · exact h k hk

/-- Below a declared family with another base. -/
theorem FreshB.fam {b b' : String} {n : Nat} {ns : List String} (hb : idxApart b' b = true)
    (h : FreshB b ns) : FreshB b (fam b' n ns) := fun k =>
  fam_fresh (fun j => idxName_apart hb j k) (h k)

/-- A fixed name, below a declared fixed name. -/
theorem fresh_cons {x s : String} {ns : List String} (hs : x ≠ s) (h : x ∉ ns) : x ∉ s :: ns :=
  fun hx => (List.mem_cons.mp hx).elim hs h

end Midfall.Proofs.Coverage.Open
