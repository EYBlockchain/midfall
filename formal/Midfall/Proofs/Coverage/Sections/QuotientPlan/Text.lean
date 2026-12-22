import Batteries.Data.String.Lemmas
import Midfall.Gen.Plan.Quotient.Choice

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Text: occurrences of a word in a line

## Purpose
The planner estimates the gas of a native gate from its printed lines: it counts how often each
call, such as `mulmod(`, stands in a line. To show that the estimate does not see an address, this
file gives a specification of that count. Layer: coverage (SPEC §3, §11).

## Main definitions
* `count w s`: the number of places at which `w` stands in `s`, from the left, without overlaps.

## Main statements
* `occurs_eq`: the planner's `occurs`, which splits the string, is `count`.
* `count_append`: a tail without the last character of `w` adds nothing.

## Proof strategy
The library's splitter works with positions in the string. `splitOnAux_length` is its invariant: the
number of pieces at the end is that of the pieces so far, one more, and one for each occurrence that
is still to come.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Quotient/Choice.lean` (`occurs`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Gen Midfall.Gen.Quotient

/-- The number of places at which `w` stands in `s`, counted from the left without overlaps; `w` is
    not empty. -/
def count (w : List Char) (s : List Char) : Nat :=
  match s with
  | [] => 0
  | c :: s => if w <+: c :: s then 1 + count w (s.drop (w.length - 1)) else count w s
termination_by s.length
decreasing_by all_goals simp only [List.length_drop, List.length_cons]; omega

/-- A list shorter than `w` does not contain it. -/
theorem count_short {w s : List Char} (h : s.length < w.length) : count w s = 0 := by
  induction s with
  | nil => rw [count]
  | cons c s ih =>
    rw [count, ite_eq_right fun hp => absurd hp.length_le (by omega)]
    exact ih (by simp only [List.length_cons] at h; omega)

/-- **What the split counts.** `l` is what was passed, `m` the part of `w` that was just read, `r`
    the rest of the string. The pieces at the end are those collected, one more, and one for each
    occurrence from `m` on. -/
theorem splitOnAux_length (w l m r w' : List Char) (b : String.Pos.Raw) (acc : List String)
    (hw : w = m ++ w') (hw' : w' ≠ []) :
    (String.splitOnAux (String.ofList (l ++ (m ++ r))) (String.ofList w) b
      ⟨String.utf8Len l + String.utf8Len m⟩ ⟨String.utf8Len m⟩ acc).length =
      acc.length + 1 + count w (m ++ r) := by
  -- Strategy: one step of the splitter. The end: too few characters are left. A character that
  -- agrees: either `w` is complete, one occurrence, or `m` is one longer. One that does not: `w`
  -- is not at the start of `m ++ r`, and the splitter starts again one character later.
  obtain ⟨c', v, hv⟩ := List.exists_cons_of_ne_nil hw'
  have hvl : w'.length = v.length + 1 := by rw [hv]; rfl
  rw [hv] at hw
  have hget : String.Pos.Raw.get (String.ofList w) ⟨String.utf8Len m⟩ = c' := by
    rw [hw, String.get_of_valid]; rfl
  have hs := String.get_of_valid (l ++ m) r
  have he := String.atEnd_of_valid (l ++ m) r
  rw [String.utf8Len_append, List.append_assoc] at hs he
  unfold String.splitOnAux
  cases r with
  | nil =>
    rw [ite_eq_left (he.2 rfl), count_short (by rw [hw]; simp)]
    simp
  | cons c r =>
    have hn := String.next_of_valid (l ++ m) c r
    rw [String.utf8Len_append, List.append_assoc] at hn
    rw [ite_eq_right (by rw [he]; simp), hs, hget, List.headD_cons]
    by_cases hc : c = c'
    · subst hc
      have hj : String.Pos.Raw.next (String.ofList w) ⟨String.utf8Len m⟩ =
          ⟨String.utf8Len (m ++ [c])⟩ := by
        rw [hw, String.next_of_valid, String.utf8Len_append]; simp
      have hi : String.utf8Len l + String.utf8Len m + c.utf8Size =
          String.utf8Len l + String.utf8Len (m ++ [c]) := by
        rw [String.utf8Len_append]; simp [Nat.add_assoc]
      have hend := String.atEnd_of_valid (m ++ [c]) v
      rw [List.append_assoc, List.singleton_append, ← hw] at hend
      have hl : l ++ (m ++ c :: r) = l ++ (m ++ [c] ++ r) := by simp
      simp only [beq_self_eq_true, ite_true, hn, hj, hi]
      split
      · next h =>
        have h := hend.1 h
        subst h
        have ih := splitOnAux_length w (l ++ (m ++ [c])) [] r w
          ⟨String.utf8Len l + String.utf8Len (m ++ [c])⟩
          (String.Pos.Raw.extract (String.ofList (l ++ (m ++ c :: r))) b
            ((⟨String.utf8Len l + String.utf8Len (m ++ [c])⟩ : String.Pos.Raw).unoffsetBy
              ⟨String.utf8Len (m ++ [c])⟩) :: acc) rfl (by rw [hw]; simp)
        have h0 : String.utf8Len (l ++ (m ++ [c])) + String.utf8Len [] =
            String.utf8Len l + String.utf8Len (m ++ [c]) := by
          rw [String.utf8Len_append]; rfl
        rw [List.nil_append, h0, List.append_assoc, ← hl] at ih
        refine Eq.trans ih ?_
        have hp : w = m ++ [c] := hw
        have hm : m ++ c :: r = w ++ r := by rw [hp]; simp
        obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (l := w) (by rw [hw]; simp)
        rw [hm, hx, List.cons_append, count, ite_eq_left ⟨r, rfl⟩, ← hx]
        have hd : (t ++ r).drop (w.length - 1) = r := by
          rw [hx]; simp
        rw [hd, List.length_cons]
        omega
      · next h =>
        rw [hl]
        have := splitOnAux_length w l (m ++ [c]) r v b acc (by rw [hw]; simp)
          fun h' => h (hend.2 h')
        rw [this]; simp
    · rw [ite_eq_right (by simpa using hc)]
      obtain ⟨x, t, hx⟩ := List.exists_cons_of_ne_nil (l := m ++ c :: r) (by simp)
      have hu : (⟨String.utf8Len l + String.utf8Len m⟩ : String.Pos.Raw).unoffsetBy
          ⟨String.utf8Len m⟩ = ⟨String.utf8Len l⟩ := by
        simp [String.Pos.Raw.unoffsetBy]
      have hlen : t.length = m.length + r.length := by
        have := congrArg List.length hx
        simp only [List.length_append, List.length_cons] at this; omega
      have ih := splitOnAux_length w (l ++ [x]) [] t w b acc rfl (by rw [hw]; simp)
      rw [List.nil_append, List.append_assoc, List.singleton_append, String.utf8Len_append] at ih
      rw [hu, hx, String.next_of_valid, count, ite_eq_right]
      · simpa using ih
      · rw [← hx, hw, List.prefix_append_right_inj, List.cons_prefix_cons]
        exact fun h => hc h.1.symm
termination_by (m.length + r.length, w'.length)
decreasing_by
  all_goals
    simp only [Prod.lex_def, List.length_cons, List.length_append, List.length_nil]; omega

/-- **How often `w` stands in `l`**, on the lists of characters. -/
theorem occurs_eq {l w : String} (h : w.toList ≠ []) : occurs l w = count w.toList l.toList := by
  have := splitOnAux_length w.toList [] [] l.toList w.toList 0 [] rfl h
  simp only [List.nil_append, String.ofList_toList] at this
  have hw : ¬ (w == "") = true := by
    intro h'; rw [beq_iff_eq] at h'; exact h (by rw [h']; rfl)
  rw [occurs, String.splitOn, ite_eq_right hw]
  simp only [String.utf8Len, Nat.add_zero] at this
  change (String.splitOnAux l w 0 0 0 []).length = _ at this
  rw [this]; simp

/-- **A word that ends in `c` is not in a text without `c`**, nor does it begin before such a text
    and end in it. -/
theorem count_append {w t : List Char} {c : Char} (hw : c ∈ w.getLast?) (ht : c ∉ t) :
    ∀ s : List Char, count w (s ++ t) = count w s := by
  have key : ∀ s : List Char, w <+: s ++ t ↔ w <+: s := fun s => by
    refine ⟨fun h => ?_, fun h => h.trans (List.prefix_append ..)⟩
    rcases List.prefix_or_prefix_of_prefix h (List.prefix_append s t) with h' | ⟨u, rfl⟩
    · exact h'
    · have hu : u <+: t := (List.prefix_append_right_inj s).1 h
      cases u with
      | nil => simp
      | cons x u =>
        rw [List.getLast?_append_cons] at hw
        exact absurd (hu.subset (List.mem_of_getLast? hw)) ht
  have hw0 : w ≠ [] := by rintro rfl; cases hw
  intro s
  induction hn : s.length using Nat.strongRecOn generalizing s with
  | _ n ih =>
  cases s with
  | nil =>
    clear ih key hn
    rw [List.nil_append, count]
    induction t with
    | nil => rw [count]
    | cons x t iht =>
      rw [count, ite_eq_right fun h => ht (h.subset (List.mem_of_getLast? hw))]
      exact iht fun h => ht (List.mem_cons_of_mem _ h)
  | cons x s =>
    have hk := key (x :: s)
    rw [List.cons_append] at hk
    have hl : 0 < w.length := List.length_pos_iff.2 hw0
    rw [List.length_cons] at hn
    rw [List.cons_append, count, count]
    by_cases h : w <+: x :: s
    · have hle : w.length ≤ s.length + 1 := h.length_le
      rw [ite_eq_left (hk.2 h), ite_eq_left h, List.drop_append_of_le_length (by omega),
        ih _ (by rw [List.length_drop]; omega) _ rfl]
    · rw [ite_eq_right (mt hk.1 h), ite_eq_right h, ih _ (by omega) _ rfl]

end Midfall.Proofs.Coverage.QuotientPlan
