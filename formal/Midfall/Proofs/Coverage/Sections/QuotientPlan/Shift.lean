import Midfall.Proofs.Quotient.Modarith

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Shift: expressions at moved addresses

## Purpose
The generator compiles the quotient twice, and the evaluations of the second time are all `d` bytes
higher. This file shows that the compiler's view of an expression as a sum of scaled terms, and as a
product of factors, moves along. Layer: coverage (SPEC §3, §11).

## Main definitions
* `QMem.up`, `QExpr.up`: an operand and an expression, `d` bytes higher.
* `Fits d`: an address that has two bytes before and after moving.
* `reKey`, `upT`, `Block.up`, `upF`: lists of terms, blocks and results of a search, moved.
* `Same`: a recogniser sees the same terms before and after moving.

## Main statements
* `affine_up`, `sumOnly_up`, `factors_up`; `memTerm_up`, `memPair_up`; `tidy_reKey`.

## Proof strategy
The compiler compares addresses only by equality, by order and by distance, and all three stay when
one number is added to every address. The only other test is that an address has two bytes (`Fits`).
Each function is followed by induction on the list or on the expression.

## Assumptions
`Fits d` for the words of an expression where a function tests for two bytes.

## Not covered
Symbols: they have no address and stay as they are. The planner's gates have none in the program.

## References
`Midfall/Gen/Plan/Quotient/Affine.lean`, `Shapes.lean` (the Rust lines are in their docstrings).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Gen.Quotient Midfall.Proofs.Quotient

/-! ### Moving -/

/-- A memory operand, `d` bytes higher. A symbol stays. -/
def _root_.Midfall.Gen.Quotient.QMem.up (d : Nat) : QMem → QMem
  | .lit q => .lit (q + d)
  | .token t => .token t

/-- An expression that reads `d` bytes higher. -/
def _root_.Midfall.Gen.Quotient.QExpr.up {F : Type} (d : Nat) : QExpr F → QExpr F
  | .const c => .const c
  | .mem m => .mem (m.up d)
  | .add a b => .add (a.up d) (b.up d)
  | .mul a b => .mul (a.up d) (b.up d)
  | .neg a => .neg (a.up d)

/-- The operand has a two-byte address, before and after it is moved. -/
def Fits (d : Nat) : QMem → Prop
  | .lit q => q + d ≤ 65535
  | .token _ => True

/-- A pair of addresses, both `d` bytes higher. -/
def upP (d : Nat) (q : Nat × Nat) : Nat × Nat := (q.1 + d, q.2 + d)

section
variable {p : ℕ} {κ κ' : Type}

/-- The keys of a combination, renamed. -/
def reKey (g : κ → κ') (l : Lin p κ) : Lin p κ' := l.map fun t => (t.1, g t.2)

/-- The terms of a sum, moved. -/
abbrev upT (d : Nat) (ts : Terms p) : Terms p := reKey (QExpr.up d) ts

/-- The factors of a product, moved. -/
def _root_.Midfall.Gen.Quotient.Factors.up (d : Nat) (x : Factors p) : Factors p :=
  ⟨x.consts, x.mems.map (· + d), x.sums.map (QExpr.up d)⟩

/-- A block, moved. -/
def _root_.Midfall.Gen.Quotient.Block.up (d : Nat) : Block p → Block p
  | .lin ts => .lin (reKey (· + d) ts)
  | .row l ts => .row (l + d) (reKey (· + d) ts)
  | .pair l r cs => .pair (l + d) (r + d) cs

/-- A block with the terms left, moved. -/
def upF (d : Nat) (f : Found p) : Found p := (f.1.up d, upT d f.2)

/-! ### Lists of terms -/

/-- Moving addresses does not make two of them equal. -/
theorem up_inj (d : Nat) : Function.Injective (· + d) := fun _ _ h => Nat.add_right_cancel h

/-- Moving pairs of addresses does not make two of them equal. -/
theorem upP_inj (d : Nat) : Function.Injective (upP d) := fun a b h => by
  simp only [upP, Prod.mk.injEq] at h
  exact Prod.ext (Nat.add_right_cancel h.1) (Nat.add_right_cancel h.2)

/-- New keys for a list with a first term. -/
theorem reKey_cons (g : κ → κ') (t : Fr p × κ) (l : Lin p κ) :
    reKey g (t :: l) = (t.1, g t.2) :: reKey g l := rfl

/-- New keys do not change the number of terms. -/
theorem length_reKey (g : κ → κ') (l : Lin p κ) : (reKey g l).length = l.length := List.length_map _

/-- Adding a term to a sum, then the new keys, is the new keys and then the addition: equal keys
    stay equal and different ones stay different. -/
theorem addTerm_reKey [DecidableEq κ] [DecidableEq κ'] {g : κ → κ'} (hg : Function.Injective g)
    (c : Fr p) (k : κ) (l : Lin p κ) :
    addTerm c (g k) (reKey g l) = reKey g (addTerm c k l) := by
  induction l with
  | nil => rfl
  | cons t l ih =>
    obtain ⟨c', k'⟩ := t
    simp only [reKey, List.map_cons, addTerm, hg.eq_iff] at ih ⊢
    split
    · rfl
    · rw [List.map_cons, ih]

/-- Collecting the terms of one key gives the same groups under the new keys. -/
theorem group_reKey [DecidableEq κ] [DecidableEq κ'] {g : κ → κ'} (hg : Function.Injective g)
    (l : Lin p κ) : group (reKey g l) = reKey g (group l) := by
  suffices ∀ (l a : Lin p κ), (reKey g l).foldl (fun b t => addTerm t.1 t.2 b) (reKey g a) =
      reKey g (l.foldl (fun b t => addTerm t.1 t.2 b) a) from this l []
  intro l
  induction l with
  | nil => exact fun _ => rfl
  | cons t l ih =>
    intro a
    rw [reKey_cons, List.foldl_cons, List.foldl_cons, addTerm_reKey hg]
    exact ih _

/-- Dropping the terms with coefficient zero does not look at the keys. -/
theorem nonzero_reKey (g : κ → κ') (l : Lin p κ) : nonzero (reKey g l) = reKey g (nonzero l) := by
  simp only [nonzero, reKey, List.filter_map]
  rfl

/-- **Collecting, dropping zeros and sorting** give the same list under new keys, when the new order
    of the new keys is the old order. -/
theorem tidy_reKey [DecidableEq κ] [DecidableEq κ'] {g : κ → κ'} (hg : Function.Injective g)
    {le : κ → κ → Bool} {le' : κ' → κ' → Bool} (hle : ∀ a b, le' (g a) (g b) = le a b)
    (l : Lin p κ) : tidy le' (reKey g l) = reKey g (tidy le l) := by
  rw [tidy, tidy, group_reKey hg, nonzero_reKey, sortKeys, sortKeys]
  exact (List.map_mergeSort (f := fun t : Fr p × κ => (t.1, g t.2)) (r := fun s t => le s.2 t.2)
    (s := fun s t => le' s.2 t.2) fun a _ b _ => (hle a.2 b.2).symm).symm

/-- Two moved addresses are in the order of the two addresses. -/
theorem leAddr_up (d a b : Nat) : leAddr (a + d) (b + d) = leAddr a b := by simp [leAddr]

/-- Two moved pairs are in the order of the two pairs. -/
theorem lePair_up (d : Nat) (a b : Nat × Nat) : lePair (upP d a) (upP d b) = lePair a b := by
  have h : (a.1 + d == b.1 + d) = (a.1 == b.1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  simp only [lePair, upP, h, Nat.add_lt_add_iff_right, Nat.add_le_add_iff_right]

/-- The test `h'` on moved terms is `h`, with the key renamed by `g`. -/
def Same (d : Nat) (g : κ → κ') (h : Fr p × QExpr (Fr p) → Option (Fr p × κ))
    (h' : Fr p × QExpr (Fr p) → Option (Fr p × κ')) (ts : Terms p) : Prop :=
  ∀ t ∈ ts, h' (t.1, t.2.up d) = (h t).map fun u => (u.1, g u.2)

variable {d : Nat} {g : κ → κ'} {h : Fr p × QExpr (Fr p) → Option (Fr p × κ)}
  {h' : Fr p × QExpr (Fr p) → Option (Fr p × κ')} {ts : Terms p}

/-- The terms that a recogniser takes from the moved list are those it takes from the list, moved.
    -/
theorem Same.taken (H : Same d g h h' ts) : (upT d ts).filterMap h' = reKey g (ts.filterMap h) := by
  rw [upT, reKey, reKey, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun t ht => H t ht

/-- The terms that a recogniser leaves of the moved list are those it leaves of the list, moved. -/
theorem Same.others (H : Same d g h h' ts) : others h' (upT d ts) = upT d (others h ts) := by
  change List.filter _ (List.map _ ts) = List.map _ (List.filter _ ts)
  rw [List.filter_map]
  congr 1
  refine List.filter_congr fun t ht => ?_
  rw [Function.comp_apply, H t ht, Option.isNone_map]

/-- A recogniser takes every term of the moved list exactly when it takes every term of the list,
    and gives the moved result. -/
theorem Same.all (H : Same d g h h' ts) : (upT d ts).mapM h' = (ts.mapM h).map (reKey g) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have ih := ih fun t ht => H t (List.mem_cons_of_mem _ ht)
    simp only [upT, reKey, List.map_cons, List.mapM_cons] at ih ⊢
    rw [H t (List.mem_cons_self ..), ih]
    cases h t <;> cases ts.mapM h <;> rfl

/-! ### Sums and products -/

/-- An expression is a constant before moving exactly when it is one after. -/
theorem constOf_up {F : Type} (e : QExpr F) : constOf (e.up d) = constOf e := by cases e <;> rfl

/-- **The flat sum of a moved expression** has the same constant and the same terms, moved. -/
theorem walk_up : ∀ (e : QExpr (Fr p)) (c : Fr p),
    walk (e.up d) c = ((walk e c).1, upT d (walk e c).2) := by
  intro e
  induction e with
  | const w => intro c; simp only [QExpr.up]; unfold walk; split <;> rfl
  | mem m => intro c; simp only [QExpr.up]; unfold walk; split <;> rfl
  | add a b iha ihb =>
    intro c; simp only [QExpr.up]; unfold walk
    split
    · rfl
    · simp only [iha, ihb, upT, reKey, List.map_append]
  | neg a ih =>
    intro c; simp only [QExpr.up]; unfold walk
    split
    · rfl
    · exact ih _
  | mul a b iha ihb =>
    intro c; simp only [QExpr.up]; unfold walk
    split
    · rfl
    · simp only [constOf_up]
      cases constOf a with
      | some w => exact ihb _
      | none => cases constOf b with
        | some w => exact iha _
        | none => rfl

/-- The normal form (constant, terms) of a moved expression is that of the expression, moved. -/
theorem affine_up (e : QExpr (Fr p)) (c : Fr p) :
    affine (e.up d) c = ((affine e c).1, upT d (affine e c).2) := by
  simp only [affine, walk_up]

/-- The terms of an expression without a constant are the moved terms; with a constant there are
    none, before and after moving. -/
theorem sumOnly_up (e : QExpr (Fr p)) (c : Fr p) :
    sumOnly (e.up d) c = (sumOnly e c).map (upT d) := by
  simp only [sumOnly, walk_up]
  split <;> rfl

/-- **The factors of a moved product**: the same constants, and the words and sums moved. -/
theorem factors_up : ∀ {e : QExpr (Fr p)}, e.AllMem (Fits d) →
    factors (e.up d) = (factors e).map (Factors.up d) := by
  intro e
  induction e with
  | const c => exact fun _ => rfl
  | mem m =>
    cases m with
    | token t => exact fun _ => rfl
    | lit q =>
      intro h
      have h : q + d ≤ 65535 := h
      simp only [QExpr.up, QMem.up, factors, h, ite_true, show q ≤ 65535 by omega]
      rfl
  | add a b => exact fun _ => rfl
  | neg a => exact fun _ => rfl
  | mul a b iha ihb =>
    intro h
    simp only [QExpr.up, factors]
    rw [iha h.1, ihb h.2]
    cases factors a <;> cases factors b <;> simp [Factors.up, bind, Option.bind]

/-- A scaled word is recognised after moving, with its address moved. -/
theorem memTerm_up {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    memTerm (e.up d) = (memTerm e).map fun u => (u.1, u.2 + d) := by
  simp only [memTerm, factors_up h]
  cases factors e with
  | none => rfl
  | some x =>
    obtain ⟨cs, ms, ss⟩ := x
    rcases ms with _ | ⟨q, _ | ⟨r, ms⟩⟩ <;> cases ss <;> rfl

/-- A scaled product of two words is recognised after moving, with both addresses moved. -/
theorem memPair_up {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    memPair (e.up d) = (memPair e).map fun u => (u.1, upP d u.2) := by
  simp only [memPair, factors_up h]
  cases factors e with
  | none => rfl
  | some x =>
    obtain ⟨cs, ms, ss⟩ := x
    rcases ms with _ | ⟨q, _ | ⟨r, _ | ⟨s, ms⟩⟩⟩ <;> cases ss <;> rfl

/-- The search for scaled words sees the same terms before and after moving. -/
theorem pickMem_same (H : Keys (QExpr.AllMem (Fits d)) ts) :
    Same d (· + d) (pick memTerm) (pick memTerm) ts := fun t ht => by
  rw [pick, memTerm_up (H t ht), pick]; cases memTerm t.2 <;> rfl

/-- The search for scaled products of two words sees the same terms before and after moving. -/
theorem pickPair_same (H : Keys (QExpr.AllMem (Fits d)) ts) :
    Same d (upP d) (pick memPair) (pick memPair) ts := fun t ht => by
  rw [pick, memPair_up (H t ht), pick]; cases memPair t.2 <;> rfl

end

end Midfall.Proofs.Coverage.QuotientPlan
