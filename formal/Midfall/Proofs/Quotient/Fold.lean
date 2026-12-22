import Midfall.Proofs.Quotient.Machine
import Midfall.Reference.Exec.Linearization

/-!
# Midfall.Proofs.Quotient.Fold: what the accumulators hold at the end

## Purpose
The verifier batches all identities with the powers of `y`. The program does it by Horner's scheme:
the main accumulator is multiplied by `y` at every identity, and a bucket catches up, by the
distance to its previous identity, only when it gets a new value. This file says what comes out, as
a sum of powers of `y`, and that the Reference verifier's linearization groups the same sums. Layer:
algebra (SPEC §3), for the compiler (§7.4).

## Main definitions
* `Item`, `Accs.foldAll`: identities with their gaps, and all of them added to the accumulators.
* `mkItems`: the identities with given targets, gaps and values.
* `batched`: the closed sum `Σ y^(number of identities after it) · value` over one target's
  identities.
* `refGroups`: the groups of the Reference verifier.

## Main statements
* `foldAll_append`: one group of identities after another.
* `folded`: with the compiler's gaps and tails, the main accumulator is the sum of its identities,
  and each bucket is, after its tail.
* `grouped_spec`: the Reference verifier's groups (`computeLinearizationCommitment`) are the same
  sums.

## Proof strategy
`folded` is one induction over the identities, for all start values. The invariant: a bucket whose
last identity was number `m` holds, at number `n`, its sum divided by `y^(n-1-m)`; the division is
avoided by stating it for the value times that power. `grouped_spec` is an induction from the last
identity: the groups are sorted, so a key is found where it is or belongs.

## Assumptions
None.

## Not covered
That the identities and their values are the Reference's: `Program.lean` for the gates; the values
of the other families are hypotheses there.

## References
SPEC §7.4; `src/lowering/quotient.rs` of `proofs/solidity-verifier` at the pin: 291-358;
`Midfall/Reference/Exec/Linearization.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Halo2 Midfall.Ir.Qvm Midfall.Gen.Quotient

variable {p : ℕ}

/-! ### Folding identities -/

/-- **An identity**: where its value goes, after how many powers of `y`, and the value. -/
structure Item (p : ℕ) where
  /-- The accumulator or bucket. -/
  target : Target
  /-- The gap. -/
  gap : Option Nat
  /-- The value. -/
  val : Fr p

/-- **Identities are added**, in order. -/
def Accs.foldAll (y : Fr p) (l : List (Item p)) (A : Accs p) : Accs p :=
  l.foldl (fun A i => A.fold y i.target i.gap i.val) A

/-- One group of identities after another. -/
theorem foldAll_append (y : Fr p) (l m : List (Item p)) (A : Accs p) :
    A.foldAll y (l ++ m) = (A.foldAll y l).foldAll y m := List.foldl_append

/-- The accumulators at the start. -/
def Accs.zero : Accs p := ⟨0, fun _ => 0⟩

/-- The identities with the given targets, gaps and values. -/
def mkItems (ts : List Target) (gs : List (Option Nat)) (vs : List (Fr p)) : List (Item p) :=
  (ts.zip (gs.zip vs)).map fun x => ⟨x.1, x.2.1, x.2.2⟩

/-! ### The closed sum -/

/-- **The batched sum of one key**: over the identities `l`, each with a key and a value, the sum of
    the values of key `k`, each times `y` to the number of identities after it, whatever their
    keys. -/
def batched {K : Type} [DecidableEq K] (y : Fr p) (k : K) : List (K × Fr p) → Fr p
  | [] => 0
  | t :: l => (if t.1 = k then y ^ l.length * t.2 else 0) + batched y k l

/-- The power by which a bucket is behind at identity `n`. -/
def behind (y : Fr p) (last : Last) (n s : Nat) : Fr p :=
  match last s with
  | some m => y ^ (n - 1 - m)
  | none => 1

/-- **The identities from number `n` on**, for all start values. A bucket without identity so far is
    zero (`h0`), the last ones are before `n` (`hn`). -/
theorem folded_from (y : Fr p) (l : List (Target × Fr p)) : ∀ (last : Last) (n : Nat) (A : Accs p),
    (∀ s, last s = none → A.bucket s = 0) → (∀ s m, last s = some m → m < n) →
    let B := A.foldAll y (mkItems (l.map (·.1)) (gaps last n (l.map (·.1))) (l.map (·.2)))
    B.main = A.main * y ^ l.length + batched y .main l ∧
    ∀ s, B.bucket s * behind y (lastOf last n (l.map (·.1))) (n + l.length) s =
      A.bucket s * behind y last n s * y ^ l.length + batched y (.sel s) l := by
  -- Strategy: induction on the identities. For the first one, both accumulators advance by one
  -- power of `y`; the bucket of the target does it in the gap, every other one stays one behind.
  induction l with
  | nil => intro last n A _ _; simp [mkItems, Accs.foldAll, batched, lastOf]
  | cons t l ih =>
    obtain ⟨t, x⟩ := t
    intro last n A h0 hn
    obtain ⟨h1, h2⟩ := ih (last.set t n) (n + 1) (A.fold y t (last.gap t n) x) (fun s hs => by
        cases t with
        | main => exact h0 s hs
        | sel s' =>
          simp only [Last.set] at hs
          split at hs <;> [cases hs; skip]
          next h => simpa [Accs.fold, h] using h0 s hs)
      (fun s m hs => by
        cases t with
        | main => exact Nat.lt_succ_of_lt (hn s m hs)
        | sel s' =>
          simp only [Last.set] at hs
          split at hs
          · cases hs; exact Nat.lt_succ_self _
          · exact Nat.lt_succ_of_lt (hn s m hs))
    simp only [List.map_cons, gaps, mkItems, List.zip_cons_cons, List.length_cons, lastOf,
      Accs.foldAll, List.foldl_cons, batched] at h1 h2 ⊢
    have hb : ∀ s, last s = none → A.bucket s = 0 := h0
    refine ⟨?_, fun s => ?_⟩
    · rw [h1]
      cases t with
      | main => simp only [Accs.fold, ite_eq_left]; ring
      | sel s' => simp only [Accs.fold, reduceCtorEq, ite_false]; ring
    · rw [show n + (l.length + 1) = n + 1 + l.length by omega, h2 s]
      have hm : A.bucket s * behind y last (n + 1) s = A.bucket s * behind y last n s * y := by
        unfold behind
        split
        · next m hm =>
          rw [show n + 1 - 1 - m = n - 1 - m + 1 by have := hn s m hm; omega]; ring
        · next h => rw [h0 s h]; ring
      cases t with
      | main =>
        simp only [Accs.fold, Last.set, reduceCtorEq, ite_false, hm]; ring
      | sel s' =>
        by_cases hs : s' = s
        · subst hs
          have hg : A.bucket s' * y ^ (last.gap (.sel s') n).getD 0 =
              A.bucket s' * behind y last n s' * y := by
            rw [← hm]
            unfold behind Last.gap
            cases h : last s' with
            | none => simp [h0 s' h]
            | some m => simp [h]
          simp only [Accs.fold, ite_eq_left, hg, Last.set, behind, Nat.add_sub_cancel, Nat.sub_self]
          ring
        · have hs' : ¬ s = s' := fun h => hs h.symm
          have e : behind y (last.set (.sel s') n) (n + 1) s = behind y last (n + 1) s := by
            simp [behind, Last.set, hs']
          simp only [Accs.fold, ite_eq_right hs', e, hm, Target.sel.injEq, hs, ite_false]
          ring

/-- **What the accumulators hold at the end.**

    In words: fold the values of a list of identities, all with the gaps the compiler computes
    (`gaps`), from zero. Then the main accumulator is the sum of the values of its identities, each
    times `y` to the number of identities after it; and so is each bucket, once it is multiplied by
    `y` to its tail (`tails`).

    What it does not say: what the values are (`compile_run`); that the last multiplication is done
    (the block after the interpreter).

    Used by `program_closed` (`Program.lean`), for the block that puts the buckets on the
    commitments of the selectors; together with `grouped_spec` it gives the scalars of the Reference
    verifier. -/
theorem folded (y : Fr p) (l : List (Target × Fr p)) (buckets : Nat) :
    let A := Accs.zero.foldAll y
      (mkItems (l.map (·.1)) (gaps (fun _ => none) 0 (l.map (·.1))) (l.map (·.2)))
    A.main = batched y .main l ∧
    ∀ s t, (tails buckets (l.map (·.1)))[s]? = some t →
      A.bucket s * y ^ t = batched y (.sel s) l := by
  obtain ⟨h1, h2⟩ := folded_from y l (fun _ => none) 0 Accs.zero (fun _ _ => rfl) (by simp)
  refine ⟨by simpa [Accs.zero] using h1, fun s t ht => ?_⟩
  simp only [tails, List.getElem?_map, Option.map_eq_some_iff] at ht
  obtain ⟨s', hs, rfl⟩ := ht
  obtain rfl : s = s' := by
    obtain ⟨h, h'⟩ := List.getElem?_eq_some_iff.1 hs; simpa using h'
  have h := h2 s
  simp only [Accs.zero, zero_mul, zero_add] at h
  rw [← h]
  unfold behind
  congr 1
  cases lastOf (fun _ => none) 0 (l.map (·.1)) s <;> simp

/-! ### The Reference verifier's groups -/

/-- The order of the groups is strict. -/
theorem optionNatLt_trans {a b c : Option Nat} (h : optionNatLt a b = true)
    (h' : optionNatLt b c = true) : optionNatLt a c = true := by
  cases a <;> cases b <;> cases c <;> simp_all [optionNatLt]; omega

/-- Two keys, neither equal nor in order, are in the opposite order. -/
theorem optionNatLt_total {a b : Option Nat} (h : ¬ b = a) (h' : optionNatLt a b = false) :
    optionNatLt b a = true := by
  cases a <;> cases b <;> simp_all [optionNatLt]; omega

/-- **One value is added to its group.** `f` is the value of each key's group before. -/
theorem groupedAdd_spec {g : List (Option Nat × Fr p)} {f : Option Nat → Fr p} (k : Option Nat)
    (x : Fr p) (hs : g.Pairwise fun a b => optionNatLt a.1 b.1 = true)
    (hf : ∀ t ∈ g, t.2 = f t.1) (hz : (∀ t ∈ g, t.1 ≠ k) → f k = 0) :
    (groupedAdd g k x).Pairwise (fun a b => optionNatLt a.1 b.1 = true) ∧
    (∀ t ∈ groupedAdd g k x, t.2 = f t.1 + if k = t.1 then x else 0) ∧
    ∀ j, (∃ t ∈ groupedAdd g k x, t.1 = j) ↔ (∃ t ∈ g, t.1 = j) ∨ j = k := by
  unfold groupedAdd
  induction g with
  | nil => simp [groupedAdd.go, hz (by simp), @eq_comm _ k]
  | cons t g ih =>
    obtain ⟨k', e⟩ := t
    obtain ⟨s1, s2⟩ := List.pairwise_cons.1 hs
    obtain ⟨f1, f2⟩ := List.forall_mem_cons.1 hf
    have hirr : ∀ a, optionNatLt a a = false := fun a => by cases a <;> simp [optionNatLt]
    unfold groupedAdd.go
    simp only [beq_iff_eq]
    split
    · next h =>
      subst h
      have hn : ∀ t ∈ g, ¬ k' = t.1 := fun t ht h => by
        have := s1 t ht; rw [← h, hirr] at this; cases this
      refine ⟨List.pairwise_cons.2 ⟨s1, s2⟩, List.forall_mem_cons.2 ⟨by simp [← f1], ?_⟩, ?_⟩
      · intro t ht; simp [hn t ht, f2 t ht]
      · intro j; simp only [List.exists_mem_cons_iff, @eq_comm _ j]
        exact (or_iff_left_of_imp .inl).symm
    next h =>
    split
    · next hlt =>
      have hn : ∀ t ∈ (k', e) :: g, optionNatLt k t.1 = true :=
        List.forall_mem_cons.2 ⟨hlt, fun t ht => optionNatLt_trans hlt (s1 t ht)⟩
      have hne : ∀ t ∈ (k', e) :: g, ¬ k = t.1 := fun t ht h => by
        have := hn t ht; rw [← h, hirr] at this; cases this
      refine ⟨List.pairwise_cons.2 ⟨hn, hs⟩, List.forall_mem_cons.2 ⟨?_, fun t ht => ?_⟩, ?_⟩
      · simp [hz fun t ht h => hne t ht h.symm]
      · simp [hne t ht, hf t ht]
      · intro j; simp only [List.exists_mem_cons_iff, @eq_comm _ j]; exact or_comm
    · next hlt =>
      obtain ⟨i1, i2, i3⟩ := ih s2 f2 fun h' => hz (List.forall_mem_cons.2 ⟨h, h'⟩)
      refine ⟨List.pairwise_cons.2 ⟨fun t ht => ?_, i1⟩, List.forall_mem_cons.2 ⟨?_, i2⟩, ?_⟩
      · rcases (i3 t.1).1 ⟨t, ht, rfl⟩ with ⟨u, hu, hu'⟩ | h'
        · exact hu' ▸ s1 u hu
        · rw [h']; exact optionNatLt_total h (by simpa using hlt)
      · simp [Ne.symm h, ← f1]
      · intro j; simp only [List.exists_mem_cons_iff, i3 j]; exact or_assoc.symm

/-- **The Reference verifier's groups**, as `computeLinearizationCommitment` makes them (there
    `grouped`, word for word): the identities with their keys, from the last to the first. -/
def refGroups (y : Fr p) (l : List (Option Nat × Fr p)) : List (Option Nat × Fr p) :=
  (l.reverse.foldl (init := (([] : List (Option Nat × Fr p)), (1 : Fr p)))
    fun st e => (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)).1

/-- **The Reference verifier's groups are the batched sums.**

    In words: `computeLinearizationCommitment` walks the identities from the last to the first and
    adds each value, times the power of `y` for its place, to the group of its key (the column of
    the selector, or none). At the end the groups are sorted by key, there is one for each key that
    occurs, and its value is `batched y key`.

    With `folded`: when the keys of the identities correspond to the targets one to one, a bucket
    after its tail is the scalar of its selector's commitment, and the main accumulator is the value
    that the Reference subtracts.

    Used by `compile_groups` (`Correct.lean`). -/
theorem grouped_spec (y : Fr p) (l : List (Option Nat × Fr p)) :
    (refGroups y l).Pairwise (fun a b => optionNatLt a.1 b.1 = true) ∧
    (∀ t ∈ refGroups y l, t.2 = batched y t.1 l) ∧
    ∀ k, (∃ t ∈ refGroups y l, t.1 = k) ↔ ∃ t ∈ l, t.1 = k := by
  suffices h : ∀ l : List (Option Nat × Fr p),
      let st := l.reverse.foldl (init := (([] : List (Option Nat × Fr p)), (1 : Fr p)))
        fun st e => (groupedAdd st.1 e.1 (st.2 * e.2), st.2 * y)
      st.2 = y ^ l.length ∧ st.1.Pairwise (fun a b => optionNatLt a.1 b.1 = true) ∧
      (∀ t ∈ st.1, t.2 = batched y t.1 l) ∧ ∀ k, (∃ t ∈ st.1, t.1 = k) ↔ ∃ t ∈ l, t.1 = k from
    (h l).2
  intro l
  induction l with
  | nil => simp
  | cons t l ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    dsimp only at h0 h1 h2 h3 ⊢
    rw [List.reverse_cons, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_cons]
    rw [h0] at *
    obtain ⟨g1, g2, g3⟩ := groupedAdd_spec (f := fun k => batched y k l) t.1 (y ^ l.length * t.2) h1
      h2 fun hn => by
        have : ∀ u ∈ l, u.1 ≠ t.1 := fun u hu h => by
          obtain ⟨w, hw, hw'⟩ := (h3 t.1).2 ⟨u, hu, h⟩
          exact hn w hw hw'
        clear * - this
        induction l with
        | nil => rfl
        | cons u l ih =>
          obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 this
          simp [batched, h1, ih h2]
    refine ⟨by ring, g1, fun u hu => by rw [g2 u hu, batched, add_comm], fun k => ?_⟩
    rw [g3 k, h3 k]
    simp only [List.exists_mem_cons_iff]
    exact ⟨fun h => h.elim .inr fun h => .inl h.symm, fun h => h.elim (fun h => .inr h.symm) .inl⟩

end Midfall.Proofs.Quotient
