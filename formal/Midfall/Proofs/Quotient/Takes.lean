import Midfall.Proofs.Quotient.Machine

/-!
# Midfall.Proofs.Quotient.Takes: choices that take constants, from two tables

## Purpose
The compiler uses a fused form only when its constants get one-byte positions in the table of
constants. So the choice of a form depends on the table. This file compares a choice from two
tables, one part of the other; `Grow.lean` uses it to compare the code of a gate alone with its code
in the program. Layer: `Proofs`.

## Main definitions
* `Below S T`: the table `S` is part of the table `T`, neither has a constant twice, and `T` has at
  most 256.
* `Full T S`: the constants of `T` and `S` are together more than 256.
* `Grown T S' T'`: `T'` has the constants of `T` and those of the code, and nothing else.
* `Agree`: how the results of one choice from the two tables are related.
* `Takes8`: a choice whose results agree.

## Main statements
* `slot8_takes`: one constant. `Takes8.bind`: one choice after another.
* `blockI_takes`, `fusedI_takes`: the choice of a limb block and of `modarith7`.

## Proof strategy
Every place where the table decides something is a call of `slot8`. So there is one lemma about
lengths (`slot_both`), and `Takes8` passes through the combinators. What makes the comparison work:
when a constant fits from `T`, it fits from the smaller `S`; and when it fits from `S` but not from
`T`, then `T` and the constants of the code are too many (`Full`).

## Assumptions
None.

## References
`Midfall/Gen/Plan/Quotient/Consts.lean`, `Midfall/Gen/Plan/Quotient/Fuse.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Halo2 (frWord)
open Midfall.Ir.Qvm Midfall.Gen.Quotient

/-! ### Two tables -/

/-- **`S` is a part of `T`**, no constant is twice in either, and `T` has at most 256. -/
structure Below (S T : List U256) : Prop where
  /-- Every constant of `S` is in `T`. -/
  sub : S ⊆ T
  /-- No constant is twice in `S`. -/
  small : S.Nodup
  /-- No constant is twice in `T`. -/
  large : T.Nodup
  /-- `T` has at most 256 constants. -/
  bound : T.length ≤ 256

/-- **The two tables have together more than 256 constants.** -/
def Full (T S : List U256) : Prop := 256 < (T ++ S).toFinset.card

/-- **The two steps add the same constants**: from `S` to `S'`, and from `T` to `T'`. -/
structure Grown (T S' T' : List U256) : Prop where
  /-- The new tables. -/
  below : Below S' T'
  /-- Nothing else is added to `T`. -/
  only : T' ⊆ T ++ S'

/-- Fullness is kept when the constants are kept. -/
theorem Full.mono {T S T' S' : List U256} (h : Full T S)
    (hs : ∀ w, w ∈ T ∨ w ∈ S → w ∈ T' ∨ w ∈ S') :
    Full T' S' :=
  lt_of_lt_of_le h (Finset.card_le_card fun w hw => by simpa using hs w (by simpa using hw))

/-- More constants of the code. -/
theorem Full.right {T S S' : List U256} (h : Full T S) (hs : S ⊆ S') : Full T S' :=
  h.mono fun _ hw => hw.imp_right fun h => hs h

/-- What `T'` has comes from `T` and from the code. -/
theorem Grown.from {T S1 T1 S2 : List U256} (h : Grown T S1 T1) (hs : S1 ⊆ S2) :
    ∀ w, w ∈ T1 ∨ w ∈ S2 → w ∈ T ∨ w ∈ S2 :=
  fun _ hw => hw.elim (fun hw => (List.mem_append.1 (h.only hw)).imp_right fun h => hs h) .inr

/-- Two steps. -/
theorem Grown.trans {T S1 T1 S2 T2 : List U256} (h : Grown T S1 T1) (h' : Grown T1 S2 T2)
    (hs : S1 ⊆ S2) : Grown T S2 T2 :=
  ⟨h'.below, fun w hw => List.mem_append.2 (h.from hs w (List.mem_append.1 (h'.only hw)))⟩

/-! ### Choices -/

/-- **The results of one choice, from `S` and from `T`**: none from both; some from the first only,
    and then the second table would get full; some from both, with the same new constants. -/
inductive Agree {β : Type} (T : List U256) :
    Option (β × List U256) → Option (β × List U256) → Prop
  /-- None from both. -/
  | none : Agree T none none
  /-- The larger table would get full. -/
  | full {x : β × List U256} : Full T x.2 → Agree T (some x) none
  /-- Some from both. -/
  | some {x y : β × List U256} : Grown T x.2 y.2 → Agree T (some x) (some y)

/-- **A choice that takes constants**: `f` from the smaller table and `f'` from the larger one,
    which may differ in positions. -/
structure Takes8 {β : Type} (f f' : List U256 → Option (β × List U256)) : Prop where
  /-- The table only grows. -/
  grow : ∀ S x, f S = some x → S ⊆ x.2
  /-- From a larger table, the new table is larger. -/
  mono : ∀ S T x y, S ⊆ T → f S = some x → f' T = some y → x.2 ⊆ y.2
  /-- The results agree. -/
  agree : ∀ S T, Below S T → Agree T (f S) (f' T)

/-- One choice after another. -/
theorem Takes8.bind {β γ : Type} {f f' : List U256 → Option (β × List U256)}
    {g g' : β × List U256 → Option (γ × List U256)} (h : Takes8 f f')
    (hg : ∀ b b', Takes8 (fun T => g (b, T)) (fun T => g' (b', T))) :
    Takes8 (fun T => (f T).bind g) (fun T => (f' T).bind g') := by
  refine ⟨fun S x hx => ?_, fun S T x y hST hx hy => ?_, fun S T hST => ?_⟩
  · obtain ⟨⟨b, S1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
    exact List.Subset.trans (h.grow _ _ h1) ((hg b b).grow _ _ h2)
  · obtain ⟨⟨b, S1⟩, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
    obtain ⟨⟨b', T1⟩, h1', h2'⟩ := Option.bind_eq_some_iff.1 hy
    exact (hg b b').mono _ _ _ _ (h.mono _ _ _ _ hST h1 h1') h2 h2'
  · have h1 := h.agree S T hST
    generalize f S = r at h1 ⊢
    generalize f' T = r' at h1 ⊢
    cases h1 with
    | none => exact .none
    | @full x hf =>
      cases h2 : g x with
      | none => rw [Option.bind_some, h2]; exact .none
      | some z => rw [Option.bind_some, h2]; exact .full (hf.right ((hg x.1 x.1).grow _ _ h2))
    | @some x y hG =>
      rw [Option.bind_some, Option.bind_some]
      have h2 := (hg x.1 y.1).agree _ _ hG.below
      have h3 := (hg x.1 y.1).grow x.2
      change Agree y.2 (g x) (g' y) at h2
      change ∀ z, g x = some z → _ at h3
      generalize g x = u at h2 h3 ⊢
      generalize g' y = u' at h2 ⊢
      cases h2 with
      | none => exact .none
      | full hf => exact .full (hf.mono (hG.from (h3 _ rfl)))
      | some hG' => exact .some (hG.trans hG' (h3 _ rfl))

/-- A choice that needs no constant. -/
theorem Takes8.pure {β : Type} (b b' : β) : Takes8 (fun T => some (b, T)) (fun T => some (b', T)) :=
  ⟨fun S x h => by cases h; exact List.Subset.refl _, fun S T x y h h1 h2 => by
    cases h1; cases h2; exact h, fun S T h => .some ⟨h, List.subset_append_left _ _⟩⟩

/-- The values do not matter. -/
theorem Takes8.map {β γ : Type} {f f' : List U256 → Option (β × List U256)} (h : Takes8 f f')
    (k k' : β → γ) : Takes8 (fun T => (f T).map fun x => (k x.1, x.2))
      (fun T => (f' T).map fun x => (k' x.1, x.2)) := by
  have := h.bind (g := fun x => some (k x.1, x.2)) (g' := fun x => some (k' x.1, x.2))
    fun b b' => .pure (k b) (k' b')
  simpa only [Option.map_eq_bind, Function.comp_def] using this

/-- **The position of a constant**, in a table without repetition. -/
theorem slot_cases {T T' : List U256} {w : U256} {c : Nat} (h : slot T w = .ok (c, T')) :
    (w ∈ T ∧ T' = T ∧ c < T.length) ∨ (w ∉ T ∧ T' = T ++ [w] ∧ c = T.length) := by
  unfold slot at h
  split at h
  · next i hi =>
    cases h
    obtain ⟨hl, he, -⟩ := List.idxOf?_eq_some_iff.1 hi
    exact .inl ⟨he ▸ List.getElem_mem hl, rfl, hl⟩
  · next hi =>
    split at h <;> cases h
    exact .inr ⟨by simpa using hi, rfl, rfl⟩

/-- A table with at most 256 constants has a position for one more. -/
theorem slot_ok {T : List U256} (hT : T.length ≤ 256) (w : U256) : ∃ r, slot T w = .ok r := by
  unfold slot
  split
  · exact ⟨_, rfl⟩
  · exact ⟨_, ite_eq_left (by omega)⟩

/-- **The same constant from two tables**: both positions have one byte and the new tables agree; or
    the position in the larger table has more than one byte, and that table is full. -/
theorem slot_both {S T S' : List U256} {w : U256} {c : Nat} (hST : Below S T)
    (h : slot S w = .ok (c, S')) : S ⊆ S' ∧ ∃ c' T', slot T w = .ok (c', T') ∧
      (c ≤ 255 ∧ c' ≤ 255 ∧ Grown T S' T' ∨ 255 < c' ∧ Full T S') := by
  -- Strategy: `w` is in both tables, in `T` only, or in none; the lengths decide.
  obtain ⟨h1, h2, h3, h4⟩ := hST
  have hl : S.length ≤ T.length := (List.subperm_of_subset h2 h1).length_le
  have hn : ∀ {l : List U256}, w ∉ l → l.Nodup → (l ++ [w]).Nodup := fun m h =>
    List.nodup_append_comm.1 (by simpa using ⟨m, h⟩)
  obtain ⟨⟨c', T'⟩, h'⟩ := slot_ok h4 w
  rcases slot_cases h with ⟨m, rfl, hc⟩ | ⟨m, rfl, hc⟩
  · refine ⟨List.Subset.refl _, _, _, h', ?_⟩
    rcases slot_cases h' with ⟨m', rfl, hc'⟩ | ⟨m', -, -⟩
    · exact .inl ⟨by omega, by omega, ⟨h1, h2, h3, h4⟩, List.subset_append_left _ _⟩
    · exact absurd (h1 m) m'
  · refine ⟨List.subset_append_left _ _, _, _, h', ?_⟩
    rcases slot_cases h' with ⟨m', rfl, hc'⟩ | ⟨m', rfl, hc'⟩
    · have hs : S ++ [w] ⊆ T' := by simpa using ⟨h1, m'⟩
      have hlt := (List.subperm_of_subset (hn m h2) hs).length_le
      simp only [List.length_append, List.length_singleton] at hlt
      exact .inl ⟨by omega, by omega, ⟨hs, hn m h2, h3, h4⟩, List.subset_append_left _ _⟩
    · by_cases ht : T.length ≤ 255
      · refine .inl ⟨by omega, by omega,
          ⟨fun x hx => ?_, hn m h2, hn m' h3, by simp; omega⟩, by simp⟩
        rw [List.mem_append] at hx ⊢; exact hx.imp_left fun h => h1 h
      · refine .inr ⟨by omega, lt_of_lt_of_le (b := (T ++ [w]).toFinset.card) ?_
          (Finset.card_le_card fun x hx => by simp at hx ⊢; tauto)⟩
        rw [List.toFinset_card_of_nodup (hn m' h3)]; simp; omega

/-- **A one-byte position.** -/
theorem slot8_takes (w : U256) : Takes8 (fun T => slot8 T w) (fun T => slot8 T w) := by
  have h0 : ∀ {T : List U256} {x : Nat × List U256}, slot8 T w = some x → slot T w = .ok x := by
    intro T x hx
    unfold slot8 at hx
    split at hx <;> [skip; cases hx]
    next h => split at hx <;> cases hx; exact h
  refine ⟨fun S x hx => (slot_correct (h0 hx)).2.subset, fun S T x y hST hx hy => ?_,
    fun S T hST => ?_⟩
  · have h1 := (slot_correct (h0 hy)).2.subset
    have h2 : w ∈ y.2 := List.mem_of_getElem? (slot_correct (h0 hy)).1
    rcases slot_cases (h0 hx) with ⟨-, h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact List.Subset.trans hST h1
    · exact List.append_subset.2 ⟨List.Subset.trans hST h1, by simpa using h2⟩
  · have hl := (List.subperm_of_subset hST.small hST.sub).length_le
    obtain ⟨⟨c, S'⟩, h⟩ := slot_ok (hl.trans hST.bound) w
    obtain ⟨-, c', T', h', ⟨h2, h3, hG⟩ | ⟨h3, hf⟩⟩ := slot_both hST h
    · simp only [slot8, h, h', ite_eq_left h2, ite_eq_left h3]
      exact .some hG
    · simp only [slot8, h, h', ite_eq_right (Nat.not_le.2 h3)]
      split
      · exact .full hf
      · exact .none

/-- **A list of choices.** -/
theorem slotsAll_takes {α β : Type} {f : α → List U256 → Option (β × List U256)}
    (h : ∀ a, Takes8 (f a) (f a)) (as : List α) : Takes8 (slotsAll f as) (slotsAll f as) := by
  induction as with
  | nil => exact .pure _ _
  | cons a as ih =>
    exact (h a).bind (g := fun x => (slotsAll f as x.2).bind fun y => some (x.1 :: y.1, y.2))
      (g' := fun x => (slotsAll f as x.2).bind fun y => some (x.1 :: y.1, y.2))
      fun b b' => ih.bind (g := fun y => some (b :: y.1, y.2))
        (g' := fun y => some (b' :: y.1, y.2))
        fun c c' => .pure (b :: c) (b' :: c')

section
variable {p : ℕ}

/-- A linear combination. -/
theorem slotLin_takes {κ : Type} (ts : Lin p κ) : Takes8 (slotLin ts) (slotLin ts) :=
  slotsAll_takes (fun t => (slot8_takes (frWord t.1)).map (·, t.2) (·, t.2)) ts

/-- A limb block. -/
theorem blockI_takes (b : Block p) : Takes8 (blockI · b) (blockI · b) := by
  cases b with
  | lin ts => exact (slotLin_takes ts).bind fun _ _ => .pure _ _
  | row l ts => exact (slotLin_takes ts).bind fun _ _ => .pure _ _
  | pair l r cs =>
    exact (slotsAll_takes (fun c => slot8_takes (frWord c)) cs).bind fun _ _ => .pure _ _

/-- `modarith7`. -/
theorem fusedI_takes (m : Fused p) : Takes8 (fusedI · m) (fusedI · m) := by
  have h0 : Takes8 (fun T => seedI T m.seed) (fun T => seedI T m.seed) := by
    unfold seedI
    split
    · exact .pure _ _
    · exact (slot8_takes _).map some some
  exact h0.bind fun _ _ => (slotsAll_takes slotLin_takes m.lin).bind fun _ _ =>
    (slotsAll_takes (fun r : Nat × Lin p Nat => (slotLin_takes r.2).map (r.1, ·) (r.1, ·))
      m.rows).bind fun _ _ =>
    (slotsAll_takes (fun q : Nat × Nat × List (Fr p) =>
      (slotsAll_takes (fun c => slot8_takes (frWord c)) q.2.2).map (q.1, q.2.1, ·) (q.1, q.2.1, ·))
      m.pairs).bind fun _ _ =>
    (slotLin_takes m.mems).bind fun _ _ => (slotLin_takes m.prods).bind fun _ _ => .pure _ _

end

end Midfall.Proofs.Quotient
