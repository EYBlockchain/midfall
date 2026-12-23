import Extracted
import Equivalence.Same
import Equivalence.Rules
import Equivalence.Expressions
import Midfall.Reference.Exec.Circuit

/-!
# The query lookup: the extracted lookup is the Reference's

`ConstraintSystem::get_any_query_index` of `proofs/src/plonk/circuit.rs` (pinned lines 2153-2165, and the
three lookups it dispatches to, 2123-2151), as Aeneas translated it, against
`ConstraintSystem.getAnyQueryIndex` of `Midfall/Reference/Exec/Circuit.lean`. Given a column and a rotation,
both find the position of the pair in the constraint system's list of queries of the column's kind; Rust
walks the list with `iter().enumerate()` and compares with the tuple's `==`, the Reference uses
`findIdx?`. Where the pair is missing, both panic.

**What the theorems assume.** Only that Rust's query lists are the Reference's (`RelQueries`): data, not
behaviour. The tuple's `==`, which Aeneas leaves as an axiom, is given by its model
(`Extracted/FunsExternal.lean`), Rust's own definition `self.0 == other.0 && self.1 == other.1`
(decision 149 of `docs/PLAN.md`).

**What it gives.** `queryIndexAs`: the hypothesis `QueryIndexAs` of `expressions_same`
(`Equivalence/Expressions.lean`) holds whenever the query lists are related; `expressions_same_of_queries`
is `expressions_same` with that hypothesis replaced by `RelQueries`.

**Axioms.** The five `Debug::fmt` of `FunsExternal.lean` (of `str`, `Advice`, `Fixed`, `Instance`, `Any`)
appear in `#print axioms`: the lookup names them, as the `Debug` dictionaries of `Result::unwrap` and of
the column kinds, but never calls them (Aeneas's `Result::unwrap` panics without formatting).

**Proof strategy.** One lemma for the loop of the three lookups (`lookup_loop_same`), by induction on the
items left, against `findIdx?` on the rest of the Reference's list. It takes the loop body through two of
its behaviours (`LookupBody`: at the end it panics; before, it compares the item and returns its position
or goes on), which each lookup's body has by `simp` (the generated bodies differ only in their types).
The comparison of a Rust query with the target is the Reference's `==` (`advice_pair_eq` and the two
others), field by field.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (ConstraintSystem Fault Rotation)

/-! ## The relations -/

/-- A rotation of Rust against the Reference's: the same integer (Rust's `Rotation(pub i32)`, the
    Reference's `Rotation.int`). -/
def RelRot (r : Extracted.poly.Rotation) (r' : Rotation) : Prop := (r : Std.I32).val = r'.int

/-- An advice query of Rust against the Reference's: the same column (its index and phase), the same
    rotation. Rust keeps the column as a `Column<Advice>`, the Reference as a column of any kind. -/
def RelAdviceQuery
    (q : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Advice × Extracted.poly.Rotation)
    (q' : Midfall.Halo2.Column × Rotation) : Prop :=
  RelCol ⟨q.1.index, .Advice q.1.column_type⟩ q'.1 ∧ RelRot q.2 q'.2

/-- A fixed query of Rust against the Reference's: the same column index, a fixed column, the same
    rotation. -/
def RelFixedQuery
    (q : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Fixed × Extracted.poly.Rotation)
    (q' : Midfall.Halo2.Column × Rotation) : Prop :=
  RelCol ⟨q.1.index, .Fixed⟩ q'.1 ∧ RelRot q.2 q'.2

/-- An instance query of Rust against the Reference's: the same column index, an instance column, the
    same rotation. -/
def RelInstanceQuery
    (q : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Instance × Extracted.poly.Rotation)
    (q' : Midfall.Halo2.Column × Rotation) : Prop :=
  RelCol ⟨q.1.index, .Instance⟩ q'.1 ∧ RelRot q.2 q'.2

/-- **The query lists of Rust's constraint system are the Reference's**, item by item, for the three
    kinds of column. -/
structure RelQueries {F F' : Type} (cs : Extracted.plonk.circuit.ConstraintSystem F)
    (cs' : ConstraintSystem F') : Prop where
  advice : List.Forall₂ RelAdviceQuery cs.advice_queries.val cs'.adviceQueries.toList
  fixed : List.Forall₂ RelFixedQuery cs.fixed_queries.val cs'.fixedQueries.toList
  inst : List.Forall₂ RelInstanceQuery cs.instance_queries.val cs'.instanceQueries.toList

/-! ## The Reference's equalities, field by field

The Reference derives `==` for its columns; these unfold it. Each holds by `rfl` once the values are
split into their constructors. -/

/-- The Reference's `==` on columns: the indices, then the kinds. -/
theorem column_beq (i j : Nat) (t u : Midfall.Halo2.Any) :
    (({ index := i, columnType := t } : Midfall.Halo2.Column) == { index := j, columnType := u }) =
      (i == j && t == u) := rfl

/-- The Reference's `==` on two advice kinds: their phases. -/
theorem any_beq_advice (p q : Nat) :
    (Midfall.Halo2.Any.advice ⟨⟨p⟩⟩ == Midfall.Halo2.Any.advice ⟨⟨q⟩⟩) = (p == q) := rfl

/-- The Reference's `==` on two fixed kinds: always true. -/
theorem any_beq_fixed : (Midfall.Halo2.Any.fixed == Midfall.Halo2.Any.fixed) = true := rfl

/-- The Reference's `==` on two instance kinds: always true. -/
theorem any_beq_instance : (Midfall.Halo2.Any.instance == Midfall.Halo2.Any.instance) = true := rfl

/-- The Reference's `==` on queries (pairs): the columns, then the rotations. -/
theorem query_beq (x y : Midfall.Halo2.Column × Rotation) : (x == y) = (x.1 == y.1 && x.2 == y.2) := rfl

/-- The Reference's `==` on rotations: their integers (`Rotation.cur` is `0`, and so on). -/
theorem rotation_beq (r s : Rotation) : (r == s) = (r.int == s.int) := rfl

/-- Two machine integers are equal when their values are. -/
theorem usize_eq_iff (x y : Usize) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- Two bytes are equal when their values are. -/
theorem u8_eq_iff (x y : Std.U8) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- Two 32-bit signed integers are equal when their values are. -/
theorem i32_eq_iff (x y : Std.I32) : x = y ↔ x.val = y.val :=
  ⟨fun h => h ▸ rfl, fun h => IScalar.eq_of_val_eq h⟩

/-! ## The comparison of a query with the target -/

/-- **Rust compares an advice query as the Reference does.** For a Rust query related to a Reference
    query, and a Rust target related to the Reference's, the tuple's `==` (its model) of Rust succeeds
    with the Reference's `==`.

    Proof: split every value into its fields; the Reference's `==` is the conjunction of the equalities
    of the index, the phase and the rotation (`column_beq` and the others), and Rust's is the same
    conjunction in the same order (`Column`'s derived `==` tests the index first), each equality of
    machine integers being the equality of their values, which the relations make the Reference's. -/
theorem advice_pair_eq
    (q : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Advice × Extracted.poly.Rotation)
    (q' : Midfall.Halo2.Column × Rotation) (hq : RelAdviceQuery q q')
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Advice) (a : Extracted.poly.Rotation)
    (c' : Midfall.Halo2.Column) (a' : Rotation)
    (hc : RelCol ⟨c.index, .Advice c.column_type⟩ c') (ha : RelRot a a') :
    Pair.Insts.CoreCmpPartialEqPair.eq
        (Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn
          Extracted.plonk.circuit.Advice.Insts.CoreCmpPartialEqAdvice
          Extracted.plonk.circuit.Advice.Insts.Midnight_proofsPlonkCircuitColumnType)
        Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation q (c, a) =
      .ok (q' == (c', a')) := by
  obtain ⟨⟨qi, ⟨qp⟩⟩, qr⟩ := q
  obtain ⟨⟨qi', qt'⟩, qr'⟩ := q'
  obtain ⟨ci, ⟨cp⟩⟩ := c
  obtain ⟨ci', ct'⟩ := c'
  obtain ⟨⟨hqi, hqt⟩, hqr⟩ := hq
  obtain ⟨hci, hct⟩ := hc
  cases qt' with
  | fixed => exact absurd hqt (by simp [RelAny])
  | «instance» => exact absurd hqt (by simp [RelAny])
  | advice qa' =>
  cases ct' with
  | fixed => exact absurd hct (by simp [RelAny])
  | «instance» => exact absurd hct (by simp [RelAny])
  | advice ca' =>
  obtain ⟨⟨qp'⟩⟩ := qa'
  obtain ⟨⟨cp'⟩⟩ := ca'
  simp only [RelAny] at hqt hct
  simp only [RelRot] at hqr ha
  simp only at hqi hci hqt hct hqr ha
  rw [query_beq, column_beq, any_beq_advice, rotation_beq]
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq,
    Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn,
    Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn.eq,
    Extracted.plonk.circuit.Advice.Insts.CoreCmpPartialEqAdvice,
    Extracted.plonk.circuit.Advice.Insts.CoreCmpPartialEqAdvice.eq,
    Extracted.plonk.circuit.sealed.Phase.Insts.CoreCmpPartialEqPhase.eq,
    Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation,
    Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation.eq, usize_eq_iff]
  subst hqi hci hqt hct
  rw [← hqr, ← ha]
  by_cases h1 : qi.val = ci.val <;> by_cases h2 : qp.val = cp.val <;>
    by_cases h3 : (qr : Std.I32).val = (a : Std.I32).val <;>
    simp [h1, h2, h3, u8_eq_iff, i32_eq_iff, bind_tc_ok]

/-- **Rust compares a fixed query as the Reference does** (as `advice_pair_eq`, with no phase: Rust's
    `Fixed` is a unit type, whose `==` is `true`). -/
theorem fixed_pair_eq
    (q : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Fixed × Extracted.poly.Rotation)
    (q' : Midfall.Halo2.Column × Rotation) (hq : RelFixedQuery q q')
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Fixed) (a : Extracted.poly.Rotation)
    (c' : Midfall.Halo2.Column) (a' : Rotation)
    (hc : RelCol ⟨c.index, .Fixed⟩ c') (ha : RelRot a a') :
    Pair.Insts.CoreCmpPartialEqPair.eq
        (Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn
          Extracted.plonk.circuit.Fixed.Insts.CoreCmpPartialEqFixed
          Extracted.plonk.circuit.Fixed.Insts.Midnight_proofsPlonkCircuitColumnType)
        Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation q (c, a) =
      .ok (q' == (c', a')) := by
  obtain ⟨⟨qi, _⟩, qr⟩ := q
  obtain ⟨⟨qi', qt'⟩, qr'⟩ := q'
  obtain ⟨ci, _⟩ := c
  obtain ⟨ci', ct'⟩ := c'
  obtain ⟨⟨hqi, hqt⟩, hqr⟩ := hq
  obtain ⟨hci, hct⟩ := hc
  cases qt' with
  | advice _ => exact absurd hqt (by simp [RelAny])
  | «instance» => exact absurd hqt (by simp [RelAny])
  | fixed =>
  cases ct' with
  | advice _ => exact absurd hct (by simp [RelAny])
  | «instance» => exact absurd hct (by simp [RelAny])
  | fixed =>
  simp only [RelRot] at hqr ha
  simp only at hqi hci hqr ha
  rw [query_beq, column_beq, any_beq_fixed, rotation_beq]
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq,
    Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn.eq,
    Extracted.plonk.circuit.Fixed.Insts.CoreCmpPartialEqFixed.eq,
    Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation.eq, usize_eq_iff]
  subst hqi hci
  rw [← hqr, ← ha]
  by_cases h1 : qi.val = ci.val <;> by_cases h3 : (qr : Std.I32).val = (a : Std.I32).val <;>
    simp [h1, h3, i32_eq_iff, bind_tc_ok]

/-- **Rust compares an instance query as the Reference does** (as `fixed_pair_eq`). -/
theorem instance_pair_eq
    (q : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Instance × Extracted.poly.Rotation)
    (q' : Midfall.Halo2.Column × Rotation) (hq : RelInstanceQuery q q')
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Instance) (a : Extracted.poly.Rotation)
    (c' : Midfall.Halo2.Column) (a' : Rotation)
    (hc : RelCol ⟨c.index, .Instance⟩ c') (ha : RelRot a a') :
    Pair.Insts.CoreCmpPartialEqPair.eq
        (Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn
          Extracted.plonk.circuit.Instance.Insts.CoreCmpPartialEqInstance
          Extracted.plonk.circuit.Instance.Insts.Midnight_proofsPlonkCircuitColumnType)
        Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation q (c, a) =
      .ok (q' == (c', a')) := by
  obtain ⟨⟨qi, _⟩, qr⟩ := q
  obtain ⟨⟨qi', qt'⟩, qr'⟩ := q'
  obtain ⟨ci, _⟩ := c
  obtain ⟨ci', ct'⟩ := c'
  obtain ⟨⟨hqi, hqt⟩, hqr⟩ := hq
  obtain ⟨hci, hct⟩ := hc
  cases qt' with
  | advice _ => exact absurd hqt (by simp [RelAny])
  | fixed => exact absurd hqt (by simp [RelAny])
  | «instance» =>
  cases ct' with
  | advice _ => exact absurd hct (by simp [RelAny])
  | fixed => exact absurd hct (by simp [RelAny])
  | «instance» =>
  simp only [RelRot] at hqr ha
  simp only at hqi hci hqr ha
  rw [query_beq, column_beq, any_beq_instance, rotation_beq]
  simp only [Pair.Insts.CoreCmpPartialEqPair.eq,
    Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn.eq,
    Extracted.plonk.circuit.Instance.Insts.CoreCmpPartialEqInstance.eq,
    Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation.eq, usize_eq_iff]
  subst hqi hci
  rw [← hqr, ← ha]
  by_cases h1 : qi.val = ci.val <;> by_cases h3 : (qr : Std.I32).val = (a : Std.I32).val <;>
    simp [h1, h3, i32_eq_iff, bind_tc_ok]

/-! ## The loop of the three lookups -/

/-- **What the loop lemma needs of a lookup's loop body**: two of its behaviours, on the iterator
    `enumerate()` of `slice::iter()` at position `k` with counter `cnt`. At the end of the slice it
    panics (Rust's `panic!` after the `for`). Before, it compares the item with `cmp`, and returns the
    counter if they are equal, or goes on with the next position and the counter plus one. -/
structure LookupBody {α : Type}
    (body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α) →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)) Usize))
    (cmp : α → Result Bool) : Prop where
  stop : ∀ (s : Slice α) (k : Nat) (cnt : Usize), s.val.length ≤ k →
    body ⟨⟨s, k⟩, cnt⟩ = .fail .panic
  step : ∀ (s : Slice α) (k : Nat) (cnt cnt' : Usize) (h : k < s.val.length),
    (cnt + 1#usize : Result Usize) = .ok cnt' →
    body ⟨⟨s, k⟩, cnt⟩ = Aeneas.Std.bind (cmp s.val[k]) fun b =>
      if b = true then .ok (.done cnt) else .ok (.cont ⟨⟨s, k + 1⟩, cnt'⟩)

/-- **The loop of a lookup is the Reference's `findIdx?`.** From position `k` of a slice related item by
    item to the Reference's list, with the counter at `k`: if the Reference finds the target in the rest of
    its list, at position `i` of the rest, Rust returns `i + k`; if it does not, both fail. The comparison
    `cmp` of Rust must be the Reference's `== target` on related items.

    Proof: induction on the items left. At the end, Rust's body panics and the rest of the Reference's list
    is empty. Before, Rust's counter does not overflow (it is below the slice's length, which fits in a
    `usize`), and the item is compared as the Reference compares it: equal, both stop at `k`; not equal,
    Rust goes on and the Reference's `findIdx?` of the rest is one more than that of the rest after it. -/
theorem lookup_loop_same {α β : Type} [BEq β]
    {body : core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α) →
      Result (ControlFlow (core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter α)) Usize)}
    {cmp : α → Result Bool} (hb : LookupBody body cmp)
    (s : Slice α) (l' : List β) (target : β) (R : α → β → Prop) (hl : List.Forall₂ R s.val l')
    (hcmp : ∀ a b, R a b → cmp a = .ok (b == target)) (msg : String) :
    ∀ (m k : Nat) (cnt : Usize), cnt.val = k → s.val.length - k = m →
      SameV (fun (i : Usize) n => i.val = n) (loop body ⟨⟨s, k⟩, cnt⟩)
        (match (l'.drop k).findIdx? (· == target) with
         | some i => (.ok (i + k) : Except Fault Nat)
         | none => .error (Fault.panic msg)) := by
  have hlen := hl.length_eq
  intro m
  induction m with
  | zero =>
    intro k cnt hk hm
    rw [loop.eq_1, hb.stop s k cnt (by omega), bind_fail,
      List.drop_eq_nil_of_le (by omega), List.findIdx?_nil]
    exact ⟨_, rfl⟩
  | succ m ih =>
    intro k cnt hk hm
    have hk' : k < s.val.length := by omega
    obtain ⟨cnt', hadd, hv⟩ := usize_add_ok cnt 1#usize (by have := s.property; simp; omega)
    have hR := forall₂_getElem hl k hk' (by omega)
    rw [loop.eq_1, hb.step s k cnt cnt' hk' hadd, hcmp _ _ hR, bind_ok,
      List.drop_eq_getElem_cons (by omega), List.findIdx?_cons]
    by_cases ht : (l'[k] == target) = true
    · simp only [ht, ↓reduceIte, bind_ok]
      exact ⟨cnt, rfl, by omega⟩
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, bind_ok]
      have hih := ih (k + 1) cnt' (by simp at hv; omega) (by omega)
      cases hf : (l'.drop (k + 1)).findIdx? (· == target) with
      | none => simpa [hf] using hih
      | some i =>
        simp only [hf] at hih
        simp only [Option.map_some]
        rw [show i + 1 + k = i + (k + 1) by omega]
        exact hih

/-- The loop body of `get_advice_query_index` has the two behaviours (`LookupBody`), comparing with the
    target `(column, at)`. By unfolding: `enumerate`'s `next` calls the slice iterator's, which yields the
    item at the position when there is one. -/
theorem advice_body (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Advice)
    (a : Extracted.poly.Rotation) :
    LookupBody (Extracted.plonk.circuit.ConstraintSystem.get_advice_query_index_loop.body c a)
      (fun q => Pair.Insts.CoreCmpPartialEqPair.eq
        (Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn
          Extracted.plonk.circuit.Advice.Insts.CoreCmpPartialEqAdvice
          Extracted.plonk.circuit.Advice.Insts.Midnight_proofsPlonkCircuitColumnType)
        Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation q (c, a)) where
  stop s k cnt h := by
    have : ¬ k < s.val.length := by omega
    simp [Extracted.plonk.circuit.ConstraintSystem.get_advice_query_index_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, this]
  step s k cnt cnt' h hadd := by
    simp [Extracted.plonk.circuit.ConstraintSystem.get_advice_query_index_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, h, hadd]
    rfl

/-- The loop body of `get_fixed_query_index` has the two behaviours (as `advice_body`). -/
theorem fixed_body (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Fixed)
    (a : Extracted.poly.Rotation) :
    LookupBody (Extracted.plonk.circuit.ConstraintSystem.get_fixed_query_index_loop.body c a)
      (fun q => Pair.Insts.CoreCmpPartialEqPair.eq
        (Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn
          Extracted.plonk.circuit.Fixed.Insts.CoreCmpPartialEqFixed
          Extracted.plonk.circuit.Fixed.Insts.Midnight_proofsPlonkCircuitColumnType)
        Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation q (c, a)) where
  stop s k cnt h := by
    have : ¬ k < s.val.length := by omega
    simp [Extracted.plonk.circuit.ConstraintSystem.get_fixed_query_index_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, this]
  step s k cnt cnt' h hadd := by
    simp [Extracted.plonk.circuit.ConstraintSystem.get_fixed_query_index_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, h, hadd]
    rfl

/-- The loop body of `get_instance_query_index` has the two behaviours (as `advice_body`). -/
theorem instance_body (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Instance)
    (a : Extracted.poly.Rotation) :
    LookupBody (Extracted.plonk.circuit.ConstraintSystem.get_instance_query_index_loop.body c a)
      (fun q => Pair.Insts.CoreCmpPartialEqPair.eq
        (Extracted.plonk.circuit.Column.Insts.CoreCmpPartialEqColumn
          Extracted.plonk.circuit.Instance.Insts.CoreCmpPartialEqInstance
          Extracted.plonk.circuit.Instance.Insts.Midnight_proofsPlonkCircuitColumnType)
        Extracted.poly.Rotation.Insts.CoreCmpPartialEqRotation q (c, a)) where
  stop s k cnt h := by
    have : ¬ k < s.val.length := by omega
    simp [Extracted.plonk.circuit.ConstraintSystem.get_instance_query_index_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, this]
  step s k cnt cnt' h hadd := by
    simp [Extracted.plonk.circuit.ConstraintSystem.get_instance_query_index_loop.body,
      core.iter.adapters.enumerate.IteratorEnumerate.next, core.iter.traits.iterator.IteratorSliceIter,
      core.slice.iter.IteratorSliceIter.next, h, hadd]
    rfl

/-! ## The lookups -/

/-- **`get_advice_query_index` is the Reference's `getAdviceQueryIndex`.** For related advice query lists,
    a related column and a related rotation, both give the same position, or both fail (the Reference
    panics at `circuit.rs:2074`, where the query is missing).

    Proof: Rust's lookup is its loop from position 0 with the counter at 0 (`slice::iter` and `enumerate`
    unfold to that), which is `lookup_loop_same` with the comparison `advice_pair_eq`. -/
theorem get_advice_query_index_same {F F' : Type} (ff : Extracted.ff.Field F)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem F')
    (h : List.Forall₂ RelAdviceQuery cs.advice_queries.val cs'.adviceQueries.toList)
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Advice) (a : Extracted.poly.Rotation)
    (c' : Midfall.Halo2.Column) (a' : Rotation)
    (hc : RelCol ⟨c.index, .Advice c.column_type⟩ c') (ha : RelRot a a') :
    SameV (fun (i : Usize) n => i.val = n)
      (Extracted.plonk.circuit.ConstraintSystem.get_advice_query_index ff cs c a)
      (cs'.getAdviceQueryIndex c' a') := by
  have hl := lookup_loop_same (advice_body c a) (alloc.vec.Vec.deref cs.advice_queries)
    cs'.adviceQueries.toList (c', a') RelAdviceQuery (by simpa [alloc.vec.Vec.deref] using h)
    (fun q q' hq => advice_pair_eq q q' hq c a c' a' hc ha) "proofs/src/plonk/circuit.rs:2074"
    _ 0 0#usize rfl rfl
  simp only [List.drop_zero, Nat.add_zero] at hl
  unfold Extracted.plonk.circuit.ConstraintSystem.get_advice_query_index
    Extracted.plonk.circuit.ConstraintSystem.get_advice_query_index_loop
    ConstraintSystem.getAdviceQueryIndex
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  cases hf : cs'.adviceQueries.toList.findIdx? (fun q => q == (c', a')) <;>
    simp only [hf] at hl ⊢ <;> exact hl

/-- **`get_fixed_query_index` is the Reference's `getFixedQueryIndex`** (as
    `get_advice_query_index_same`; the Reference panics at `circuit.rs:2084`). -/
theorem get_fixed_query_index_same {F F' : Type} (ff : Extracted.ff.Field F)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem F')
    (h : List.Forall₂ RelFixedQuery cs.fixed_queries.val cs'.fixedQueries.toList)
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Fixed) (a : Extracted.poly.Rotation)
    (c' : Midfall.Halo2.Column) (a' : Rotation)
    (hc : RelCol ⟨c.index, .Fixed⟩ c') (ha : RelRot a a') :
    SameV (fun (i : Usize) n => i.val = n)
      (Extracted.plonk.circuit.ConstraintSystem.get_fixed_query_index ff cs c a)
      (cs'.getFixedQueryIndex c' a') := by
  have hl := lookup_loop_same (fixed_body c a) (alloc.vec.Vec.deref cs.fixed_queries)
    cs'.fixedQueries.toList (c', a') RelFixedQuery (by simpa [alloc.vec.Vec.deref] using h)
    (fun q q' hq => fixed_pair_eq q q' hq c a c' a' hc ha) "proofs/src/plonk/circuit.rs:2084"
    _ 0 0#usize rfl rfl
  simp only [List.drop_zero, Nat.add_zero] at hl
  unfold Extracted.plonk.circuit.ConstraintSystem.get_fixed_query_index
    Extracted.plonk.circuit.ConstraintSystem.get_fixed_query_index_loop
    ConstraintSystem.getFixedQueryIndex
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  cases hf : cs'.fixedQueries.toList.findIdx? (fun q => q == (c', a')) <;>
    simp only [hf] at hl ⊢ <;> exact hl

/-- **`get_instance_query_index` is the Reference's `getInstanceQueryIndex`** (as
    `get_advice_query_index_same`; the Reference panics at `circuit.rs:2094`). -/
theorem get_instance_query_index_same {F F' : Type} (ff : Extracted.ff.Field F)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem F')
    (h : List.Forall₂ RelInstanceQuery cs.instance_queries.val cs'.instanceQueries.toList)
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Instance) (a : Extracted.poly.Rotation)
    (c' : Midfall.Halo2.Column) (a' : Rotation)
    (hc : RelCol ⟨c.index, .Instance⟩ c') (ha : RelRot a a') :
    SameV (fun (i : Usize) n => i.val = n)
      (Extracted.plonk.circuit.ConstraintSystem.get_instance_query_index ff cs c a)
      (cs'.getInstanceQueryIndex c' a') := by
  have hl := lookup_loop_same (instance_body c a) (alloc.vec.Vec.deref cs.instance_queries)
    cs'.instanceQueries.toList (c', a') RelInstanceQuery (by simpa [alloc.vec.Vec.deref] using h)
    (fun q q' hq => instance_pair_eq q q' hq c a c' a' hc ha) "proofs/src/plonk/circuit.rs:2094"
    _ 0 0#usize rfl rfl
  simp only [List.drop_zero, Nat.add_zero] at hl
  unfold Extracted.plonk.circuit.ConstraintSystem.get_instance_query_index
    Extracted.plonk.circuit.ConstraintSystem.get_instance_query_index_loop
    ConstraintSystem.getInstanceQueryIndex
  simp only [core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
    core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  cases hf : cs'.instanceQueries.toList.findIdx? (fun q => q == (c', a')) <;>
    simp only [hf] at hl ⊢ <;> exact hl

/-- **`get_any_query_index` is the Reference's `getAnyQueryIndex`.** For related query lists, a related
    column of any kind and a related rotation, both give the same position, or both fail.

    Proof: both dispatch on the column's kind, which the relation makes the same. Rust then converts the
    column with `Column::<T>::try_from`, which succeeds since the kind was just tested, and `unwrap`s it;
    the rest is the lookup of that kind. -/
theorem get_any_query_index_same {F F' : Type} (ff : Extracted.ff.Field F)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem F') (hcs : RelQueries cs cs')
    (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any) (c' : Midfall.Halo2.Column)
    (hc : RelCol c c') (a : Extracted.poly.Rotation) (a' : Rotation) (ha : RelRot a a') :
    SameV (fun (i : Usize) n => i.val = n)
      (Extracted.plonk.circuit.ConstraintSystem.get_any_query_index ff cs c a)
      (cs'.getAnyQueryIndex c' a') := by
  obtain ⟨ci, ct⟩ := c
  obtain ⟨ci', ct'⟩ := c'
  unfold Extracted.plonk.circuit.ConstraintSystem.get_any_query_index ConstraintSystem.getAnyQueryIndex
  cases ct with
  | Advice adv =>
    cases ct' with
    | advice adv' =>
      simp only [Extracted.plonk.circuit.Column.impl.column_type, Extracted.plonk.circuit.Column.impl.index,
        Extracted.plonk.circuit.ColumnAdvice.Insts.CoreConvertTryFromColumnAnySharedStaticStr.try_from,
        core.result.Result.unwrap, bind_ok]
      exact get_advice_query_index_same ff cs cs' hcs.advice ⟨ci, adv⟩ a ⟨ci', .advice adv'⟩ a' hc ha
    | fixed => exact absurd hc.2 (by simp [RelAny])
    | «instance» => exact absurd hc.2 (by simp [RelAny])
  | Fixed =>
    cases ct' with
    | fixed =>
      simp only [Extracted.plonk.circuit.Column.impl.column_type, Extracted.plonk.circuit.Column.impl.index,
        Extracted.plonk.circuit.ColumnFixed.Insts.CoreConvertTryFromColumnAnySharedStaticStr.try_from,
        core.result.Result.unwrap, bind_ok]
      exact get_fixed_query_index_same ff cs cs' hcs.fixed ⟨ci, ()⟩ a ⟨ci', .fixed⟩ a' hc ha
    | advice _ => exact absurd hc.2 (by simp [RelAny])
    | «instance» => exact absurd hc.2 (by simp [RelAny])
  | Instance =>
    cases ct' with
    | «instance» =>
      simp only [Extracted.plonk.circuit.Column.impl.column_type, Extracted.plonk.circuit.Column.impl.index,
        Extracted.plonk.circuit.ColumnInstance.Insts.CoreConvertTryFromColumnAnySharedStaticStr.try_from,
        core.result.Result.unwrap, bind_ok]
      exact get_instance_query_index_same ff cs cs' hcs.inst ⟨ci, ()⟩ a ⟨ci', .instance⟩ a' hc ha
    | advice _ => exact absurd hc.2 (by simp [RelAny])
    | fixed => exact absurd hc.2 (by simp [RelAny])

/-- **The hypothesis `QueryIndexAs` of `expressions_same` holds for related query lists**: it is
    `get_any_query_index_same` at the current rotation (Rust's `Rotation::cur()`, `0`). -/
theorem queryIndexAs {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem (Midfall.Fr p))
    (hcs : RelQueries cs cs') : QueryIndexAs ff cs cs' :=
  fun c c' hc => get_any_query_index_same ff cs cs' hcs c c' hc 0#i32 Rotation.cur (by
    simp [RelRot, Rotation.int])

variable {F CS Repr Par VPar C VG CRepr CRepr2 : Type}
  (pf : Extracted.ff.PrimeField F Repr)
  (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)

/-- **`expressions` is the Reference's, with the query lookup proved.** `expressions_same` with its
    hypothesis `QueryIndexAs` replaced by `RelQueries`: the query lists of the verifying key's constraint
    system are the Reference's. What remains assumed is the field (`FieldAs`) and the size bound. -/
theorem expressions_same_of_queries {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    (sets : Slice (Extracted.plonk.permutation.Evaluated F Repr))
    (sets' : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))
    (hsets : List.Forall₂ (RelSet RF) sets.val sets'.toList)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (arg : Extracted.plonk.permutation.Argument)
    (common : Extracted.plonk.permutation.verifier.CommonEvaluated F Repr)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hcs : RelQueries vk.cs cs')
    (hcols : List.Forall₂ RelCol arg.columns.val cs'.permutation.columns.toList)
    (common' : Midfall.Halo2.Permutation.CommonEvaluated (Midfall.Fr p))
    (hcommon : List.Forall₂ RF common.permutation_evals.val common'.permutationEvals.toList)
    {adv fix inst : Slice F} {adv' fix' inst' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList)
    {l_0 l_last l_blind beta gamma x : F} {l0' lLast' lBlind' beta' gamma' x' : Midfall.Fr p}
    (hl0 : RF l_0 l0') (hlast : RF l_last lLast') (hblind : RF l_blind lBlind') (hbeta : RF beta beta')
    (hgamma : RF gamma gamma') (hx : RF x x')
    (hsize : 2 * sets.val.length + 1 ≤ Usize.max)
    (hsz : arg.columns.val.length + vk.cs_degree.val ≤ Usize.max) :
    SameV (fun (w : alloc.vec.Vec F) (r : Array (Midfall.Fr p)) => List.Forall₂ RF w.val r.toList)
      (Extracted.plonk.permutation.expressions pf pcs sets vk arg common adv fix inst l_0 l_last l_blind beta
        gamma x)
      (Midfall.Halo2.Permutation.expressions cs' vk.cs_degree.val sets' common' adv' fix' inst' l0' lLast'
        lBlind' beta' gamma' x' delta) :=
  expressions_same pf pcs RF hF sets sets' hsets vk arg common cs'
    (queryIndexAs pf.FieldInst vk.cs cs' hcs) hcols common' hcommon hadv hfix hinst hl0 hlast hblind hbeta
    hgamma hx hsize hsz

end Midfall.Extraction
