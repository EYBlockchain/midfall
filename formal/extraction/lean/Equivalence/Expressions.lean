import Extracted
import Equivalence.Same
import Equivalence.Rules
import Equivalence.Permutation
import Midfall.Reference.Exec.Permutation

/-!
# The permutation argument: the extracted identities are the Reference's

`docs/EXTRACTION-PLAN.md` §5, last row. `expressions` of `proofs/src/plonk/permutation.rs`, as Aeneas translated
it from the patched crate (patch 03 writes its iterator chains as index loops), against
`Permutation.expressions` of `Midfall/Reference/Exec/Permutation.lean`. The function reads no transcript: it
computes the permutation's identities, a list of field elements, from evaluations already read. The theorem
says `SameV`: the same list, or a panic in both.

**What the theorem assumes** (decision 147 of `docs/PLAN.md`):

* `FieldAs`: the field dictionary computes the operations of `Fr p`, up to a relation `RF` between Rust's field
  elements and the Reference's. That is what the dictionary of the real field must satisfy; it is a
  hypothesis because the dictionary is a parameter of the extracted code.
* `QueryIndexAs`: the constraint system's `get_any_query_index` finds the index the Reference finds, or fails
  where the Reference panics. The lookup is code of `plonk/circuit.rs`, a slice of its own, proved in
  `Equivalence/Queries.lean`: `queryIndexAs` gives this hypothesis from the query lists alone, and
  `expressions_same_of_queries` is this theorem without it.
* A size bound: the output vector and `chunk_index * chunk_len + chunk_len` fit in a `usize`. Rust fails on an
  overflow there (`Vec::push`, a checked `+`); the Reference's `Nat` and `Array` cannot overflow. No input that
  fits in memory comes near the bound.

**Axioms.** `#print axioms expressions_same` lists Lean's three (`propext`, `Classical.choice`, `Quot.sound`)
and five constants of `Extracted/FunsExternal.lean`: the `Debug::fmt` of `str`, `Advice`, `Fixed`, `Instance`
and `Any`. They are not facts but Rust functions Aeneas could not translate, declared with their types only.
The statement reaches them through `get_any_query_index`, which carries them in dictionaries (that of
`Result::unwrap`, and the column kinds' `ColumnType`) and never calls them: Aeneas's `Result::unwrap` panics
without formatting. The theorem holds whatever they compute. The three theorems of
`Equivalence/Permutation.lean` depend on Lean's three axioms alone.
-/

namespace Midfall.Extraction

open Aeneas Aeneas.Std
open Midfall.Halo2 (ConstraintSystem Fault Rotation powVartime)

/-! ## The hypotheses -/

/-- **The field dictionary computes `Fr p`'s operations.** For elements related by `RF`, each method that
    the proved slices call succeeds and gives the element related to the Reference's result: `ZERO` is
    `0`, `ONE` is `1`, `DELTA` is the Reference's `delta`, `neg` is `-`, the sums, differences and products
    (by value, by reference, and in place, as the slices call them) are those of `Fr p`, `square a` is
    `a * a`, and `pow_vartime` on one 64-bit limb `e` is the Reference's `powVartime a e`. `zero`, `neg`
    and `sub_val` were added for the expression evaluator and the trash argument (decision 150 of
    `docs/PLAN.md`). -/
structure FieldAs {F Repr : Type} {p : ℕ} [Fact (Nat.Prime p)] (pf : Extracted.ff.PrimeField F Repr)
    (RF : F → Midfall.Fr p → Prop) (delta : Midfall.Fr p) : Prop where
  zero : ∃ z, pf.FieldInst.ZERO = .ok z ∧ RF z 0
  one : ∃ o, pf.FieldInst.ONE = .ok o ∧ RF o 1
  delta : ∃ d, pf.DELTA = .ok d ∧ RF d delta
  add : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithAddSelfSharedSelfSelfInst.add a b = .ok c ∧ RF c (a' + b')
  neg : ∀ {a a'}, RF a a' → ∃ c, pf.FieldInst.coreopsarithNegInst.neg a = .ok c ∧ RF c (-a')
  sub : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithSubSelfSharedSelfSelfInst.sub a b = .ok c ∧ RF c (a' - b')
  sub_val : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithSubInst.sub a b = .ok c ∧ RF c (a' - b')
  mul : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithMulSelfSharedSelfSelfInst.mul a b = .ok c ∧ RF c (a' * b')
  mul_val : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithMulInst.mul a b = .ok c ∧ RF c (a' * b')
  mul_assign : ∀ {a a' b b'}, RF a a' → RF b b' →
    ∃ c, pf.FieldInst.coreopsarithMulAssignSelfSharedSelfInst.mul_assign a b = .ok c ∧ RF c (a' * b')
  square : ∀ {a a'}, RF a a' → ∃ c, pf.FieldInst.square a = .ok c ∧ RF c (a' * a')
  pow : ∀ {a a'} (e : Std.U64), RF a a' →
    ∃ c, pf.FieldInst.pow_vartime (Array.Insts.CoreConvertAsRefSlice Std.U64 1#usize) a
      (Array.make 1#usize [e]) = .ok c ∧ RF c (powVartime a' e.val)

/-- A column kind of Rust against the Reference's: the same kind, and for an advice column the same phase. -/
def RelAny : Extracted.plonk.circuit.Any → Midfall.Halo2.Any → Prop
  | .Advice a, .advice a' => UScalar.val (a.phase : Std.U8) = a'.phase.val
  | .Fixed, .fixed => True
  | .Instance, .instance => True
  | _, _ => False

/-- A column of Rust against the Reference's: the same index and kind. -/
def RelCol (c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any) (c' : Midfall.Halo2.Column) :
    Prop :=
  c.index.val = c'.index ∧ RelAny c.column_type c'.columnType

/-- **The query lookup is the Reference's.** For related columns, Rust's `get_any_query_index` at the
    current rotation gives the index the Reference's `getAnyQueryIndex` gives, or fails where it panics. -/
def QueryIndexAs {F : Type} {p : ℕ} [Fact (Nat.Prime p)] (ff : Extracted.ff.Field F)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (cs' : ConstraintSystem (Midfall.Fr p)) : Prop :=
  ∀ c c', RelCol c c' →
    SameV (fun (i : Usize) n => i.val = n) (cs.get_any_query_index ff c 0#i32)
      (cs'.getAnyQueryIndex c' Rotation.cur)

/-! ## `SameV` and the Reference's `Except` -/

/-- `SameV` goes through a bind on both sides: related first results, then related continuations. -/
theorem SameV.bind {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {x : Result α}
    {y : Except Fault β} {f : α → Result γ} {g : β → Except Fault δ} (h : SameV R1 x y)
    (hk : ∀ a b, R1 a b → SameV R2 (f a) (g b)) : SameV R2 (x >>= f) (y >>= g) := by
  match y, h with
  | .ok b, ⟨a, hx, hR⟩ =>
    have : (Except.ok b >>= g) = g b := rfl
    simpa [hx, bind_tc_ok, this] using hk a b hR
  | .error e, ⟨e', hx⟩ =>
    have : (Except.error e >>= g) = Except.error e := rfl
    rw [this]; exact ⟨e', by simp [hx, bind_tc_fail]⟩

/-- `SameV` for a weaker relation. -/
theorem SameV.imp {α β : Type} {R R' : α → β → Prop} {x : Result α} {y : Except Fault β}
    (hR : ∀ a b, R a b → R' a b) (h : SameV R x y) : SameV R' x y := by
  match y, h with
  | .ok b, ⟨a, hx, hab⟩ => exact ⟨a, hx, hR a b hab⟩
  | .error e, ⟨e', hx⟩ => exact ⟨e', hx⟩

/-- The Reference's `Except`: a bind on a value is the continuation on it. -/
@[simp] theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- The Reference's `Except`: a bind on an error is the error. -/
@[simp] theorem except_error_bind {ε α β : Type} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

/-- `SameV` through a bind inside a bind: Rust's `(x >>= f) >>= K`, as a loop body is, against the
    Reference's `y >>= g`, from related first results. -/
theorem SameV.bind_bind {α β γ δ ε : Type} {R1 : α → β → Prop} {R : δ → ε → Prop} {x : Result α}
    {y : Except Fault β} {f : α → Result γ} {K : γ → Result δ} {g : β → Except Fault ε}
    (h : SameV R1 x y) (hk : ∀ a b, R1 a b → SameV R (f a >>= K) (g b)) :
    SameV R ((x >>= f) >>= K) (y >>= g) := by
  match y, h with
  | .ok b, ⟨a, hx, hR⟩ => simpa [hx, bind_tc_ok] using hk a b hR
  | .error e, ⟨e', hx⟩ => exact ⟨e', by simp [hx, bind_tc_fail]⟩

/-- An index into related vectors: both give related elements, or Rust fails where the Reference panics. -/
theorem index_same {α β : Type} {R : α → β → Prop} {s : Slice α} {xs : Array β}
    (h : List.Forall₂ R s.val xs.toList) {i : Usize} {n : Nat} (hin : i.val = n) (site : String) :
    SameV R (Slice.index_usize s i) (Midfall.Halo2.Permutation.atIndex xs n site) := by
  have hlen := h.length_eq
  simp only [Array.length_toList] at hlen
  unfold Slice.index_usize Midfall.Halo2.Permutation.atIndex
  by_cases hn : n < xs.size
  · have hs : i.val < s.val.length := by omega
    have hget := (List.forall₂_iff_get.mp h).2 n (by omega) (by simpa using hn)
    simp only [Slice.getElem?_Usize_eq, hin, List.getElem?_eq_getElem (by omega : n < s.val.length),
      Array.getElem?_eq_getElem hn]
    exact ⟨_, rfl, by simpa using hget⟩
  · have hs : ¬ i.val < s.val.length := by omega
    simp only [Slice.getElem?_Usize_eq, hin, List.getElem?_eq_none (by omega : s.val.length ≤ n),
      Array.getElem?_eq_none (by omega : xs.size ≤ n)]
    exact ⟨_, rfl⟩

/-! ## Indexing, and lists taken apart -/

/-- An index in range: the element. -/
theorem index_usize_ok {α : Type} (s : Slice α) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i = .ok s.val[i.val] := by
  simp [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem h]

/-- A vector's index in range: the element. -/
theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = .ok v.val[i.val] := by
  simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.index]
  exact index_usize_ok _ _ h

/-- Related lists are related at each index. -/
theorem forall₂_getElem {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') (i : Nat) (hi : i < l.length) (hi' : i < l'.length) : R l[i] l'[i] := by
  simpa using (List.forall₂_iff_get.mp h).2 i hi hi'

/-- `Option.unwrap` of a value related to the Reference's: both have it, or Rust fails where the Reference
    has none. -/
theorem unwrap_same {α β γ γ' : Type} {R : α → β → Prop} {o : Option α} {o' : Option β}
    (h : Option.Rel R o o') (f : α → Result γ) (g : β → Except Fault γ') (site : String)
    {R2 : γ → γ' → Prop} (hk : ∀ a b, R a b → SameV R2 (f a) (g b)) :
    SameV R2 (core.option.Option.unwrap o >>= f)
      (match o' with | none => .error (Fault.panic site) | some b => g b) := by
  cases h with
  | none => exact ⟨Error.panic, by simp [core.option.Option.unwrap, Result.ofOption, bind_tc_fail]⟩
  | some hab => simpa [core.option.Option.unwrap, Result.ofOption, bind_tc_ok] using hk _ _ hab

/-! ## One column's evaluation -/

variable {F CS Repr Par VPar C VG CRepr CRepr2 : Type}
  (pf : Extracted.ff.PrimeField F Repr)
  (pcs : Extracted.poly.commitment.PolynomialCommitmentScheme CS F Par VPar C VG CRepr CRepr2)

/-- **`column_eval` is the Reference's `columnEval`.** For related columns and related evaluation vectors,
    both look the column up at the current rotation and read the evaluation of its kind at that index;
    both give related elements, or Rust fails where the Reference panics. `right` only changes the panic's
    label in the Reference.

    Proof: by the column's kind, the same in both (`RelCol`); then the lookup (`QueryIndexAs`) and the
    index (`index_same`). -/
theorem column_eval_same {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hq : QueryIndexAs pf.FieldInst vk.cs cs')
    {c : Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any} {c' : Midfall.Halo2.Column}
    (hc : RelCol c c') {adv fix inst : Slice F} {adv' fix' inst' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList) (right : Bool) :
    SameV RF (Extracted.plonk.permutation.column_eval pf pcs vk c adv fix inst)
      (Midfall.Halo2.Permutation.columnEval cs' c' adv' fix' inst' right) := by
  have hq' := hq c c' hc
  obtain ⟨_, hany⟩ := hc
  unfold Extracted.plonk.permutation.column_eval Midfall.Halo2.Permutation.columnEval
  simp only [Extracted.plonk.circuit.Column.impl.column_type, bind_ok, Extracted.poly.Rotation.cur]
  revert hq'
  cases hg : cs'.getAnyQueryIndex c' Rotation.cur with
  | error e =>
    rintro ⟨e', he'⟩
    rcases c with ⟨i, ty⟩; rcases c' with ⟨i', ty'⟩
    cases ty <;> cases ty' <;> simp only [RelAny] at hany <;>
      simp only [he', bind_fail] <;> exact ⟨_, rfl⟩
  | ok n =>
    rintro ⟨k, hk, hkn⟩
    rcases c with ⟨i, ty⟩; rcases c' with ⟨i', ty'⟩
    cases ty <;> cases ty' <;> simp only [RelAny] at hany <;> simp only [hk, bind_ok] <;>
      first
      | exact index_same hadv hkn _
      | exact index_same hfix hkn _
      | exact index_same hinst hkn _

/-! ## The identities between consecutive sets (`permutation.rs:218-229`) -/

/-- The Reference's step of the chain between sets, as a function: for a set and the one before it,
    `(z_i - z_{i-1}(ω^last x)) * l_0`, or the panic of the `unwrap` when the set before has no last
    evaluation. It is the function the Reference's `mapM` applies. -/
def middleStep {p : ℕ} [Fact (Nat.Prime p)] (l0 : Midfall.Fr p)
    (x : Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p) ×
      Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)) : Except Fault (Midfall.Fr p) :=
  match x with
  | (set, lastSet) =>
    match lastSet.permutationProductLastEval with
    | none => .error (Fault.panic "proofs/src/plonk/permutation.rs:225")
    | some prevLast => .ok ((set.permutationProductEval - prevLast) * l0)

/-- `SameV` against a Reference failure: Rust fails too. -/
theorem SameV.of_fail {α β : Type} {R : α → β → Prop} {x : Result α} {e' : Fault}
    (h : ∃ e, x = .fail e) : SameV R x (.error e') := h

/-- `SameV` through a last `pure` of the Reference: its result is `f` of the value. -/
theorem SameV.map {α β γ : Type} {R : α → γ → Prop} {x : Result α} {y : Except Fault β} (f : β → γ)
    (h : SameV (fun a b => R a (f b)) x y) : SameV R x (y >>= fun b => pure (f b)) := by
  match y, h with
  | .ok b, ⟨a, hx, hR⟩ => exact ⟨a, hx, hR⟩
  | .error e, ⟨e', hx⟩ => exact ⟨e', hx⟩

/-- `SameV` through the Reference's `mapM` step: a value `b` put in front of the rest. -/
theorem SameV.cons {α β : Type} {R : α → List β → Prop} {x : Result α} {y : Except Fault (List β)} (b : β)
    (h : SameV (fun a r => R a (b :: r)) x y) :
    SameV R x (y >>= fun bs => pure (b :: bs)) := by
  match y, h with
  | .ok r, ⟨a, hx, hR⟩ => exact ⟨a, hx, hR⟩
  | .error e, ⟨e', hx⟩ => exact ⟨e', hx⟩

/-- The loop of the chain between sets, from item `i` of `i..len` (`len` is the number of sets, `i ≥ 1`): it
    is the Reference's `mapM` over the pairs (set `j`, set `j - 1`) for `j` from `i`, the elements
    computed so far, `out`, related to `acc`.

    Proof: induction on the items left. At the end both stop. Otherwise both take sets `i` and `i - 1`; where
    the set before has a last evaluation, both compute the identity, Rust pushes it and the induction
    hypothesis takes the rest; where it has none, Rust's `unwrap` fails and the Reference panics. -/
theorem expressions_loop0_same {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    (sets : Slice (Extracted.plonk.permutation.Evaluated F Repr))
    (sets' : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))
    (hsets : List.Forall₂ (RelSet RF) sets.val sets'.toList) (l0 : F) (l0' : Midfall.Fr p) (hl0 : RF l0 l0')
    (len : Usize) (hlen : len.val = sets.val.length) :
    ∀ (m : Nat) (i : Usize) (out : alloc.vec.Vec F) (acc : List (Midfall.Fr p)),
      len.val - i.val = m → 1 ≤ i.val → List.Forall₂ RF out.val acc → out.val.length + m ≤ Usize.max →
      SameV (fun (v : alloc.vec.Vec F) r => List.Forall₂ RF v.val (acc ++ r))
        (Extracted.plonk.permutation.expressions_loop0 pf { start := i, «end» := len } sets l0 out)
        (List.mapM (middleStep l0') ((sets'.toList.drop i.val).zip (sets'.toList.drop (i.val - 1)))) := by
  have hl := hsets.length_eq
  simp only [Array.length_toList] at hl
  intro m
  induction m with
  | zero =>
    intro i out acc hm hi hrel _
    rw [Extracted.plonk.permutation.expressions_loop0, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop0.body, next_ge i len (by omega), bind_ok,
      uncurry_apply_pair]
    rw [List.drop_eq_nil_of_le (by simp; omega), List.zip_nil_left, List.mapM_nil]
    exact ⟨out, rfl, by simpa using hrel⟩
  | succ m ih =>
    intro i out acc hm hi hrel hsize
    obtain ⟨i', hi', hnext⟩ := next_lt i len (by omega)
    rw [Extracted.plonk.permutation.expressions_loop0, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop0.body, hnext, bind_ok, uncurry_apply_pair]
    obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok i 1#usize (by simp; omega)
    have hi1v' : i1.val = i.val - 1 := by simpa using hi1v
    simp only [hi1, bind_ok, bind_tc_ok, index_usize_ok sets i1 (by omega),
      index_usize_ok sets i (by omega)]
    rw [← hi1v',
      List.drop_eq_getElem_cons (by simp; omega : i.val < sets'.toList.length),
      List.drop_eq_getElem_cons (by simp; omega : i1.val < sets'.toList.length), List.zip_cons_cons,
      List.mapM_cons]
    have hprev := forall₂_getElem hsets i1.val (by omega) (by simp; omega)
    have hcur := forall₂_getElem hsets i.val (by omega) (by simp; omega)
    obtain ⟨_, _, hlast⟩ := hprev
    have hb1 : i1.val < sets'.toList.length := by simp; omega
    have hb : i.val < sets'.toList.length := by simp; omega
    have hb1' : i1.val < sets.val.length := by omega
    simp only [middleStep]
    generalize (sets.val[i1.val]).permutation_product_last_eval = ox at hlast ⊢
    generalize (sets'.toList[i1.val]).permutationProductLastEval = oy at hlast ⊢
    cases hlast with
    | none =>
      exact ⟨Error.panic, by simp [core.option.Option.unwrap, Result.ofOption, bind_tc_fail, bind_fail]⟩
    | @some a b hab =>
      obtain ⟨c, hc, hRc⟩ := hF.sub hcur.1 hab
      obtain ⟨c1, hc1, hRc1⟩ := hF.mul hRc hl0
      obtain ⟨out1, hout1, hpush⟩ := push_ok out c1 (by simp at hsize ⊢; omega)
      simp only [core.option.Option.unwrap, Result.ofOption, bind_ok, bind_tc_ok, hc, hc1, hpush,
        except_ok_bind]
      apply SameV.cons
      have e1 : i.val + 1 = i'.val := by omega
      have e2 : i1.val + 1 = i'.val - 1 := by omega
      rw [e1, e2]
      refine SameV.imp ?_ (ih i' out1 (acc ++ [(sets'.toList[i.val].permutationProductEval - b) * l0'])
        (by omega) (by omega) ?_ ?_)
      · intro a r h; simpa using h
      · rw [hout1]; exact List.rel_append hrel (List.Forall₂.cons hRc1 .nil)
      · rw [hout1]; simp; omega

/-! ## The two products of a chunk (`permutation.rs:271-296`) -/

/-- A `for` loop of the Reference over `a :: l` in `Except`: the body on `a`, then the rest, unless the body
    stopped. -/
theorem forIn_cons_except {α σ : Type} (a : α) (l : List α) (b : σ)
    (f : α → σ → Except Fault (ForInStep σ)) :
    forIn (a :: l) b f = (f a b >>= fun r => match r with
      | .done b' => pure b'
      | .yield b' => forIn l b' f) := by
  rw [List.forIn_cons]
  rfl

/-- Taking `m + 1` items from place `k` of a list: the item at `k`, then `m` items from `k + 1`. -/
theorem take_drop_succ {α : Type} (l : List α) (k m : Nat) (h : k < l.length) :
    (l.drop k).take (m + 1) = l[k] :: (l.drop (k + 1)).take m := by
  rw [List.drop_eq_getElem_cons h, List.take_succ_cons]

/-- The Reference's body of the left product's loop: for a column and its permutation evaluation, the
    column's evaluation, then `left * (eval + β·permEval + γ)`. -/
def leftStep {p : ℕ} [Fact (Nat.Prime p)] (cs' : ConstraintSystem (Midfall.Fr p))
    (adv' fix' inst' : Array (Midfall.Fr p)) (beta' gamma' : Midfall.Fr p)
    (x : Midfall.Halo2.Column × Midfall.Fr p) (left : Midfall.Fr p) :
    Except Fault (ForInStep (Midfall.Fr p)) :=
  match x with
  | (col, permEval) => do
    let eval ← Midfall.Halo2.Permutation.columnEval cs' col adv' fix' inst'
    pure (ForInStep.yield (left * (eval + beta' * permEval + gamma')))

/-- The loop of the left product, from item `k` of `0..nb` (`nb` pairs from place `start`): it is the
    Reference's loop over the next `nb - k` pairs (column, permutation evaluation), from related products.

    Proof: induction on the pairs left. At the end both stop with the product. Otherwise both take the
    column and the evaluation at `start + k`; both evaluate the column (`column_eval_same`), or both fail;
    then Rust's `mul`, `add`, `add`, `mul_assign` are the Reference's operations (`FieldAs`). -/
theorem expressions_left_same {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    (ed : Extracted.poly.domain.EvaluationDomain F) (v : alloc.vec.Vec C)
    (pvk : Extracted.plonk.permutation.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (deg : Usize) (t : F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hq : QueryIndexAs pf.FieldInst cs cs')
    (v1 : alloc.vec.Vec (Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any))
    (cols' : Array Midfall.Halo2.Column) (hcols : List.Forall₂ RelCol v1.val cols'.toList)
    (v2 : alloc.vec.Vec F) (evs' : Array (Midfall.Fr p)) (hevs : List.Forall₂ RF v2.val evs'.toList)
    {adv fix inst : Slice F} {adv' fix' inst' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList)
    {beta gamma : F} {beta' gamma' : Midfall.Fr p} (hbeta : RF beta beta') (hgamma : RF gamma gamma')
    (start nb : Usize) (hb1 : start.val + nb.val ≤ cols'.size) (hb2 : start.val + nb.val ≤ evs'.size) :
    ∀ (m : Nat) (k : Usize) (left : F) (left' : Midfall.Fr p), nb.val - k.val = m → RF left left' →
      SameV RF
        (Extracted.plonk.permutation.expressions_loop1_loop0 pf pcs { start := k, «end» := nb } ed v pvk cs
          deg t v1 v2 adv fix inst beta gamma start left)
        (forIn (((cols'.toList.drop (start.val + k.val)).take m).zip
            ((evs'.toList.drop (start.val + k.val)).take m)) left'
          (leftStep cs' adv' fix' inst' beta' gamma')) := by
  have hl1 := hcols.length_eq
  have hl2 := hevs.length_eq
  simp only [Array.length_toList] at hl1 hl2
  intro m
  induction m with
  | zero =>
    intro k left left' hm hrel
    rw [Extracted.plonk.permutation.expressions_loop1_loop0, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop1_loop0.body, next_ge k nb (by omega), bind_ok,
      uncurry_apply_pair, List.take_zero, List.zip_nil_left, List.forIn_nil]
    exact ⟨left, rfl, hrel⟩
  | succ m ih =>
    intro k left left' hm hrel
    obtain ⟨k', hk', hnext⟩ := next_lt k nb (by omega)
    obtain ⟨j, hj, hjv⟩ := usize_add_ok start k (by scalar_tac)
    have hjc : j.val < cols'.toList.length := by simp; omega
    have hje : j.val < evs'.toList.length := by simp; omega
    rw [Extracted.plonk.permutation.expressions_loop1_loop0, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop1_loop0.body, hnext, bind_ok, uncurry_apply_pair,
      hj, vec_index_ok v1 j (by omega), vec_index_ok v2 j (by omega)]
    rw [← hjv, take_drop_succ _ _ _ hjc, take_drop_succ _ _ _ hje, List.zip_cons_cons, forIn_cons_except]
    simp only [leftStep, bind_assoc, pure_bind]
    have hce := column_eval_same pf pcs RF
      { domain := ed, fixed_commitments := v, permutation := pvk, cs := cs, cs_degree := deg,
        transcript_repr := t } cs' hq (forall₂_getElem hcols j.val (by omega) hjc) hadv hfix hinst false
    revert hce
    cases hc' : Midfall.Halo2.Permutation.columnEval cs' cols'.toList[j.val] adv' fix' inst' false with
    | error e =>
      rintro ⟨e', he'⟩
      simp only [he', bind_tc_fail, bind_fail, except_error_bind]
      exact ⟨e', rfl⟩
    | ok x' =>
      rintro ⟨x, hx, hRx⟩
      have hev := forall₂_getElem hevs j.val (by omega) hje
      obtain ⟨c1, hc1, hR1⟩ := hF.mul hbeta hev
      obtain ⟨c2, hc2, hR2⟩ := hF.add hRx hR1
      obtain ⟨c3, hc3, hR3⟩ := hF.add hR2 hgamma
      obtain ⟨c4, hc4, hR4⟩ := hF.mul_assign hrel hR3
      simp only [hx, bind_tc_ok, bind_ok, except_ok_bind, hc1, hc2, hc3, hc4]
      have e1 : j.val + 1 = start.val + k'.val := by omega
      rw [e1]
      exact ih k' c4 _ (by omega) hR4

/-- The Reference's body of the right product's loop: for a column, its evaluation, then
    `right * (eval + δ_i + γ)`, and the next `δ_{i+1} = δ_i · delta`. The state is `(right, δ_i)`. -/
def rightStep {p : ℕ} [Fact (Nat.Prime p)] (cs' : ConstraintSystem (Midfall.Fr p))
    (adv' fix' inst' : Array (Midfall.Fr p)) (gamma' delta : Midfall.Fr p) (col : Midfall.Halo2.Column)
    (s : Midfall.Fr p × Midfall.Fr p) : Except Fault (ForInStep (Midfall.Fr p × Midfall.Fr p)) := do
  let eval ← Midfall.Halo2.Permutation.columnEval cs' col adv' fix' inst' true
  pure (ForInStep.yield (s.1 * (eval + s.2 + gamma'), s.2 * delta))

/-- The loop of the right product, from column `k` of `k..ce` (`ce` is the end of the chunk): it is the
    Reference's loop over the next `ce - k` columns, from related products and related `δ`s.

    Proof: induction on the columns left. At the end both stop with the product. Otherwise both take the
    column at `k` and evaluate it (`column_eval_same`), or both fail; then Rust's `add`, `add`, `mul_assign`
    and the `mul_assign` of the `δ` are the Reference's operations (`FieldAs`). -/
theorem expressions_right_same {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta) (d : F) (hd : RF d delta)
    (ed : Extracted.poly.domain.EvaluationDomain F) (v : alloc.vec.Vec C)
    (pvk : Extracted.plonk.permutation.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (deg : Usize) (t : F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hq : QueryIndexAs pf.FieldInst cs cs')
    (v1 : alloc.vec.Vec (Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any))
    (cols' : Array Midfall.Halo2.Column) (hcols : List.Forall₂ RelCol v1.val cols'.toList)
    {adv fix inst : Slice F} {adv' fix' inst' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList)
    {gamma : F} {gamma' : Midfall.Fr p} (hgamma : RF gamma gamma')
    (ce : Usize) (hce : ce.val ≤ cols'.size) :
    ∀ (m : Nat) (k : Usize) (right cd : F) (right' cd' : Midfall.Fr p), ce.val - k.val = m →
      RF right right' → RF cd cd' →
      SameV (fun r (s : Midfall.Fr p × Midfall.Fr p) => RF r s.1)
        (Extracted.plonk.permutation.expressions_loop1_loop1 pf pcs d { start := k, «end» := ce } ed v pvk cs
          deg t v1 adv fix inst gamma right cd)
        (forIn ((cols'.toList.drop k.val).take m) (right', cd') (rightStep cs' adv' fix' inst' gamma' delta)) := by
  have hl1 := hcols.length_eq
  simp only [Array.length_toList] at hl1
  intro m
  induction m with
  | zero =>
    intro k right cd right' cd' hm hr _
    rw [Extracted.plonk.permutation.expressions_loop1_loop1, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop1_loop1.body, next_ge k ce (by omega), bind_ok,
      uncurry_apply_pair, List.take_zero, List.forIn_nil]
    exact ⟨right, rfl, hr⟩
  | succ m ih =>
    intro k right cd right' cd' hm hr hcd
    obtain ⟨k', hk', hnext⟩ := next_lt k ce (by omega)
    have hkc : k.val < cols'.toList.length := by simp; omega
    rw [Extracted.plonk.permutation.expressions_loop1_loop1, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop1_loop1.body, hnext, bind_ok, uncurry_apply_pair,
      vec_index_ok v1 k (by omega)]
    rw [take_drop_succ _ _ _ hkc, forIn_cons_except]
    simp only [rightStep, bind_assoc, pure_bind]
    have hce' := column_eval_same pf pcs RF
      { domain := ed, fixed_commitments := v, permutation := pvk, cs := cs, cs_degree := deg,
        transcript_repr := t } cs' hq (forall₂_getElem hcols k.val (by omega) hkc) hadv hfix hinst true
    revert hce'
    cases hc' : Midfall.Halo2.Permutation.columnEval cs' cols'.toList[k.val] adv' fix' inst' true with
    | error e =>
      rintro ⟨e', he'⟩
      simp only [he', bind_tc_fail, bind_fail, except_error_bind]
      exact ⟨e', rfl⟩
    | ok x' =>
      rintro ⟨x, hx, hRx⟩
      obtain ⟨c2, hc2, hR2⟩ := hF.add hRx hcd
      obtain ⟨c3, hc3, hR3⟩ := hF.add hR2 hgamma
      obtain ⟨c4, hc4, hR4⟩ := hF.mul_assign hr hR3
      obtain ⟨c5, hc5, hR5⟩ := hF.mul_assign hcd hd
      simp only [hx, bind_tc_ok, bind_ok, except_ok_bind, hc2, hc3, hc4, hc5]
      rw [← hk']
      exact ih k' c4 c5 _ _ (by omega) hR4 hR5

/-! ## The grand-product identities, one per chunk (`permutation.rs:235-296`) -/

/-- The Reference's identity of chunk `ci`: the set `ci`, its left product over the chunk's (column,
    permutation evaluation) pairs, its right product over the chunk's columns with the `δ` ladder from
    `β·x·delta^(ci·cl)`, and `(left - right)·(1 - (l_last + l_blind))`. It is the function the Reference's
    `mapM` applies. -/
def productStep {p : ℕ} [Fact (Nat.Prime p)] (cs' : ConstraintSystem (Midfall.Fr p))
    (sets' : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))
    (cols' : Array Midfall.Halo2.Column) (evs' adv' fix' inst' : Array (Midfall.Fr p))
    (lLast' lBlind' beta' gamma' x' delta : Midfall.Fr p) (cl ci : Nat) : Except Fault (Midfall.Fr p) := do
  let set ← Midfall.Halo2.Permutation.atIndex sets' ci "proofs/src/plonk/permutation.rs:240"
  let left ← forIn ((Midfall.Halo2.Permutation.chunkOf cols' ci cl).zip
      (Midfall.Halo2.Permutation.chunkOf evs' ci cl)) set.permutationProductNextEval
    (leftStep cs' adv' fix' inst' beta' gamma')
  let rs ← forIn (Midfall.Halo2.Permutation.chunkOf cols' ci cl)
    (set.permutationProductEval, beta' * x' * powVartime delta (ci * cl))
    (rightStep cs' adv' fix' inst' gamma' delta)
  pure ((left - rs.1) * (1 - (lLast' + lBlind')))

/-- A chunk that is counted starts inside the list: `ci < ⌈len / c⌉` gives `ci·c < len`. -/
theorem chunk_start_lt (len c ci : Nat) (hc : 0 < c)
    (h : ci < Midfall.Halo2.Permutation.numChunksOf len c) : ci * c < len := by
  simp only [Midfall.Halo2.Permutation.numChunksOf, Midfall.Halo2.divCeil] at h
  have h1 : (ci + 1) * c ≤ (len + c - 1) / c * c := Nat.mul_le_mul_right c h
  have h2 : (len + c - 1) / c * c ≤ len + c - 1 := Nat.div_mul_le_self _ _
  have h3 : (ci + 1) * c = ci * c + c := Nat.succ_mul ci c
  omega

/-- The first `c` items of a list are its first `min c length` items. -/
theorem take_min_length {α : Type} (l : List α) (c : Nat) : l.take c = l.take (min c l.length) := by
  rw [List.take_eq_take_iff]; omega

/-- A chunk of the Reference, as Rust bounds it: the items from `s` to `min (s + c) len`. -/
theorem chunkOf_eq {α : Type} (xs : Array α) (ci c : Nat) :
    Midfall.Halo2.Permutation.chunkOf xs ci c =
      (xs.toList.drop (ci * c)).take (min (ci * c + c) xs.size - ci * c) := by
  simp only [Midfall.Halo2.Permutation.chunkOf]
  rw [take_min_length]
  congr 1
  simp; omega

/-- Taking from pairs is pairing what is taken. -/
theorem take_zip' {α β : Type} (l : List α) (l' : List β) (i : Nat) :
    (l.zip l').take i = (l.take i).zip (l'.take i) := by
  simp only [List.zip, List.take_zipWith]

/-- The pairs of two chunks of the Reference, as Rust bounds them: `np` pairs from `s`, `np` the smaller of
    the two chunks' lengths. -/
theorem chunk_zip_eq {α β : Type} (xs : Array α) (ys : Array β) (ci c np : Nat)
    (hnp : np = min (min (ci * c + c) xs.size - ci * c) (min (ci * c + c) ys.size - ci * c)) :
    (Midfall.Halo2.Permutation.chunkOf xs ci c).zip (Midfall.Halo2.Permutation.chunkOf ys ci c) =
      ((xs.toList.drop (ci * c)).take np).zip ((ys.toList.drop (ci * c)).take np) := by
  simp only [Midfall.Halo2.Permutation.chunkOf]
  rw [← take_zip', ← take_zip', take_min_length (List.zip _ _) c, take_min_length (List.zip _ _) np]
  congr 1
  simp; omega

/-- One iteration of the loop of the grand-product identities, the rest of the loop kept folded: the body,
    then the loop from the next state. (`loop.eq_1` would unfold the rest too, and a rewrite of the body's
    constants, such as `DELTA`, would then reach into it.) -/
theorem expressions_loop1_step (sets : Slice (Extracted.plonk.permutation.Evaluated F Repr))
    (ed : Extracted.poly.domain.EvaluationDomain F) (v : alloc.vec.Vec C)
    (pvk : Extracted.plonk.permutation.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (deg : Usize) (t : F)
    (v1 : alloc.vec.Vec (Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any)) (v2 : alloc.vec.Vec F)
    (adv fix inst : Slice F) (l_last l_blind beta gamma x : F) (cl : Usize)
    (iter : core.ops.range.Range Usize) (out : alloc.vec.Vec F) :
    Extracted.plonk.permutation.expressions_loop1 pf pcs iter sets ed v pvk cs deg t v1 v2 adv fix inst l_last
        l_blind beta gamma x cl out =
      (Extracted.plonk.permutation.expressions_loop1.body pf pcs sets ed v pvk cs deg t v1 v2 adv fix inst l_last
          l_blind beta gamma x cl iter out >>= fun r =>
        match r with
        | .cont s => Extracted.plonk.permutation.expressions_loop1 pf pcs s.1 sets ed v pvk cs deg
            t v1 v2 adv fix inst l_last l_blind beta gamma x cl s.2
        | .done y => .ok y) := by
  conv => lhs; rw [Extracted.plonk.permutation.expressions_loop1, loop.eq_1]
  congr 1
  funext r
  cases r with
  | cont s =>
    simp only []
    unfold Extracted.plonk.permutation.expressions_loop1
    rfl
  | done y => rfl

/-- The loop of the grand-product identities, from chunk `ci` of `0..n`: it is the Reference's `mapM` of
    `productStep` over the chunks from `ci`, the identities computed so far, `out`, related to `acc`.

    `n` is at most the number of sets and of chunks of the columns and of the permutation evaluations, as
    the caller's `min` makes it; `hsz` is the size bound of the module docstring.

    Proof: induction on the chunks left. At the end both stop. Otherwise both take set `ci`; Rust's bounds
    of the chunk, `start = ci·cl`, `min (start + cl) len`, and the number of pairs, are the Reference's
    `chunkOf` (`chunkOf_eq`, `chunk_zip_eq`); the two products are the loops above, or both fail; the `δ`
    power and the last operations are `FieldAs`; Rust pushes the identity and the induction hypothesis
    takes the rest. -/
theorem expressions_loop1_same {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    (sets : Slice (Extracted.plonk.permutation.Evaluated F Repr))
    (sets' : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))
    (hsets : List.Forall₂ (RelSet RF) sets.val sets'.toList)
    (ed : Extracted.poly.domain.EvaluationDomain F) (v : alloc.vec.Vec C)
    (pvk : Extracted.plonk.permutation.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (cs : Extracted.plonk.circuit.ConstraintSystem F) (deg : Usize) (t : F)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hq : QueryIndexAs pf.FieldInst cs cs')
    (v1 : alloc.vec.Vec (Extracted.plonk.circuit.Column Extracted.plonk.circuit.Any))
    (cols' : Array Midfall.Halo2.Column) (hcols : List.Forall₂ RelCol v1.val cols'.toList)
    (v2 : alloc.vec.Vec F) (evs' : Array (Midfall.Fr p)) (hevs : List.Forall₂ RF v2.val evs'.toList)
    {adv fix inst : Slice F} {adv' fix' inst' : Array (Midfall.Fr p)}
    (hadv : List.Forall₂ RF adv.val adv'.toList) (hfix : List.Forall₂ RF fix.val fix'.toList)
    (hinst : List.Forall₂ RF inst.val inst'.toList)
    {l_last l_blind beta gamma x : F} {lLast' lBlind' beta' gamma' x' : Midfall.Fr p}
    (hlast : RF l_last lLast') (hblind : RF l_blind lBlind') (hbeta : RF beta beta')
    (hgamma : RF gamma gamma') (hx : RF x x')
    (cl : Usize) (hcl : 0 < cl.val) (n : Usize) (hn1 : n.val ≤ sets'.size)
    (hn2 : n.val ≤ Midfall.Halo2.Permutation.numChunksOf cols'.size cl.val)
    (hn3 : n.val ≤ Midfall.Halo2.Permutation.numChunksOf evs'.size cl.val)
    (hsz : cols'.size + cl.val ≤ Usize.max) :
    ∀ (mm : Nat) (ci : Usize) (out : alloc.vec.Vec F) (acc : List (Midfall.Fr p)), n.val - ci.val = mm →
      List.Forall₂ RF out.val acc → out.val.length + mm ≤ Usize.max →
      SameV (fun (w : alloc.vec.Vec F) r => List.Forall₂ RF w.val (acc ++ r))
        (Extracted.plonk.permutation.expressions_loop1 pf pcs { start := ci, «end» := n } sets ed v pvk cs deg
          t v1 v2 adv fix inst l_last l_blind beta gamma x cl out)
        ((List.range' ci.val mm).mapM
          (productStep cs' sets' cols' evs' adv' fix' inst' lLast' lBlind' beta' gamma' x' delta cl.val)) := by
  have hl := hsets.length_eq
  have hl1 := hcols.length_eq
  have hl2 := hevs.length_eq
  simp only [Array.length_toList] at hl hl1 hl2
  intro mm
  induction mm with
  | zero =>
    intro ci out acc hm hrel _
    rw [Extracted.plonk.permutation.expressions_loop1, loop.eq_1]
    simp only [Extracted.plonk.permutation.expressions_loop1.body, next_ge ci n (by omega), bind_ok,
      uncurry_apply_pair, List.range'_zero, List.mapM_nil]
    exact ⟨out, rfl, by simpa using hrel⟩
  | succ mm ih =>
    intro ci out acc hm hrel hsize
    obtain ⟨ci', hci', hnext⟩ := next_lt ci n (by omega)
    have hcs : ci.val * cl.val < cols'.size := chunk_start_lt _ _ _ hcl (by omega)
    have hes : ci.val * cl.val < evs'.size := chunk_start_lt _ _ _ hcl (by omega)
    have hsci : ci.val < sets.val.length := by omega
    have hsci' : ci.val < sets'.size := by omega
    obtain ⟨st, hst, hstv⟩ := usize_mul_ok ci cl (by omega)
    have hstc : st.val < cols'.size := hstv ▸ hcs
    have hste : st.val < evs'.size := hstv ▸ hes
    obtain ⟨i1, hi1, hi1v⟩ := usize_add_ok st cl (by omega)
    obtain ⟨ce, hce, hcev⟩ := usize_min_ok i1 (alloc.vec.Vec.len v1)
    obtain ⟨ee, hee, heev⟩ := usize_min_ok i1 (alloc.vec.Vec.len v2)
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hcev heev
    obtain ⟨i4, hi4, hi4v⟩ := usize_sub_ok ce st (by omega)
    obtain ⟨i5, hi5, hi5v⟩ := usize_sub_ok ee st (by omega)
    obtain ⟨np, hnp, hnpv⟩ := usize_min_ok i4 i5
    have hi4v' : i4.val = ce.val - st.val := hi4v
    have hi5v' : i5.val = ee.val - st.val := hi5v
    have hset := forall₂_getElem hsets ci.val hsci (by simpa using hsci')
    have hat : Midfall.Halo2.Permutation.atIndex sets' ci.val "proofs/src/plonk/permutation.rs:240" =
        .ok sets'[ci.val] := by
      simp [Midfall.Halo2.Permutation.atIndex, Array.getElem?_eq_getElem hsci']
    rw [expressions_loop1_step]
    simp only [Extracted.plonk.permutation.expressions_loop1.body, hnext, bind_ok, uncurry_apply_pair,
      index_usize_ok sets ci hsci, hst, hi1, hce, hee, hi4, hi5, hnp]
    rw [List.range'_succ, List.mapM_cons]
    simp only [productStep, hat, except_ok_bind, bind_assoc, pure_bind]
    rw [chunk_zip_eq cols' evs' ci.val cl.val np.val (by rw [← hstv]; omega),
      chunkOf_eq cols' ci.val cl.val, ← hstv]
    simp only [Array.getElem_toList] at hset
    -- the left product
    have hL := expressions_left_same pf pcs RF hF ed v pvk cs deg t cs' hq v1 cols' hcols v2 evs' hevs hadv
      hfix hinst hbeta hgamma st np (by omega) (by omega) np.val 0#usize _ _ (by simp) hset.2.1
    have h0 : st.val + (0#usize).val = st.val := by simp
    rw [h0] at hL
    refine SameV.bind_bind hL ?_
    intro lv lv' hRl
    -- the start of the δ ladder
    obtain ⟨c1, hc1, hR1⟩ := hF.mul hbeta hx
    obtain ⟨d, hd, hRd⟩ := hF.delta
    obtain ⟨c3, hc3, hR3⟩ := hF.pow (UScalar.cast .U64 st) hRd
    rw [cast_u64_val] at hR3
    obtain ⟨cd, hcd, hRcd⟩ := hF.mul hR1 hR3
    simp only [hc1, hd, lift, hc3, hcd, bind_ok, bind_tc_ok]
    -- the right product
    have hce' : min (st.val + cl.val) cols'.size - st.val = ce.val - st.val := by omega
    rw [hce']
    have hR := expressions_right_same pf pcs RF hF d hRd ed v pvk cs deg t cs' hq v1 cols' hcols hadv hfix
      hinst hgamma ce (by omega) (ce.val - st.val) st _ _ _ _ rfl hset.1 hRcd
    refine SameV.bind_bind hR ?_
    intro rv rv' hRr
    -- `(left - right) * (1 - (l_last + l_blind))`, pushed
    obtain ⟨c4, hc4, hR4⟩ := hF.sub hRl hRr
    obtain ⟨c5, hc5, hR5⟩ := hF.add hlast hblind
    obtain ⟨o, ho, hRo⟩ := hF.one
    obtain ⟨c7, hc7, hR7⟩ := hF.sub hRo hR5
    obtain ⟨c8, hc8, hR8⟩ := hF.mul_val hR4 hR7
    obtain ⟨out1, hout1, hpush⟩ := push_ok out c8 (by simp at hsize ⊢; omega)
    simp only [hc4, hc5, ho, hc7, hc8, hpush, bind_ok, bind_tc_ok, except_ok_bind]
    apply SameV.cons
    rw [← hci']
    refine SameV.imp ?_ (ih ci' out1 (acc ++ [(lv' - rv'.1) * (1 - (lLast' + lBlind'))]) (by omega) ?_ ?_)
    · intro a r h; simpa using h
    · rw [hout1]; exact List.rel_append hrel (List.Forall₂.cons hR8 .nil)
    · rw [hout1]; simp; omega

/-! ## The theorem -/

/-- `SameV` through a bind, the continuation also told the Reference's first result. -/
theorem SameV.bind_eq {α β γ δ : Type} {R1 : α → β → Prop} {R2 : γ → δ → Prop} {x : Result α}
    {y : Except Fault β} {f : α → Result γ} {g : β → Except Fault δ} (h : SameV R1 x y)
    (hk : ∀ a b, y = .ok b → R1 a b → SameV R2 (f a) (g b)) : SameV R2 (x >>= f) (y >>= g) := by
  match y, h with
  | .ok b, ⟨a, hx, hR⟩ =>
    have : (Except.ok b >>= g) = g b := rfl
    simpa [hx, bind_tc_ok, this] using hk a b rfl hR
  | .error e, ⟨e', hx⟩ =>
    have : (Except.error e >>= g) = Except.error e := rfl
    rw [this]; exact ⟨e', by simp [hx, bind_tc_fail]⟩

/-- A `mapM` in `Except` that succeeds gives as many results as items. -/
theorem mapM_length_except {α β ε : Type} (f : α → Except ε β) :
    ∀ (l : List α) (r : List β), l.mapM f = .ok r → r.length = l.length
  | [], r, h => by
    simp only [List.mapM_nil] at h
    cases h; rfl
  | a :: l, r, h => by
    rw [List.mapM_cons] at h
    cases hf : f a with
    | error e => rw [hf] at h; cases h
    | ok b =>
      rw [hf] at h
      cases hl : l.mapM f with
      | error e => rw [hl] at h; cases h
      | ok r' =>
        rw [hl] at h
        cases h
        simp [mapM_length_except f l r' hl]

/-- Rust's count of chunks of a vector, `if v.is_empty() { 0 } else { (len - 1) / c + 1 }`, inside a bind:
    it is the Reference's `numChunksOf len c`, for `c > 0`. -/
theorem nb_chunks_bind {α : Type} (v : alloc.vec.Vec α) (c : Usize) (hc : 0 < c.val) :
    ∃ k : Usize, k.val = Midfall.Halo2.Permutation.numChunksOf v.val.length c.val ∧
      ∀ {β : Type} (K : Usize → Result β),
        Aeneas.Std.bind (alloc.vec.Vec.is_empty v) (fun b =>
          Aeneas.Std.bind (if b = true then Result.ok 0#usize else
            Aeneas.Std.bind (alloc.vec.Vec.len v - 1#usize) fun i2 =>
              Aeneas.Std.bind (i2 / c) fun i3 => i3 + 1#usize) K) =
          K k := by
  by_cases hv : v.val.length = 0
  · refine ⟨0#usize, by rw [hv, chunks_zero _ hc]; simp, fun {β} K => ?_⟩
    simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hv]
  · obtain ⟨i1, hi1, hi1v⟩ := usize_sub_ok (alloc.vec.Vec.len v) 1#usize (by simp; omega)
    obtain ⟨i2, hi2, hi2v⟩ := usize_div_ok i1 c (by omega)
    obtain ⟨i3, hi3, hi3v⟩ := usize_add_ok i2 1#usize (by
      have : i2.val ≤ i1.val := by rw [hi2v]; exact Nat.div_le_self _ _
      scalar_tac)
    refine ⟨i3, ?_, fun {β} K => ?_⟩
    · rw [← chunks_eq _ _ hc (by omega), hi3v, hi2v, hi1v]; simp
    · simp [alloc.vec.Vec.is_empty, alloc.vec.Vec.length, hv, hi1, hi2, hi3]

/-- **`expressions` is the Reference's.** From related sets, evaluations and challenges, Rust's
    `permutation::expressions` and the Reference's give the same identities, in the same order: the first
    set's, the last set's, those between consecutive sets, and one grand product per chunk. Where the
    Reference panics, Rust fails too: for `cs_degree < 3` (in Rust, the checked `cs_degree - 2` overflows, or
    the chunk length is zero and the assertion panics), a set without the last evaluation it needs, a
    column without a query, an evaluation out of range. (`SameV` says no more about Rust's failure than
    that it fails.)

    Hypotheses: `FieldAs` and `QueryIndexAs` (module docstring); Rust's permutation columns are the
    Reference's (`RelCol`); and the size bound: `2·#sets + 1` items fit in the output vector, and a chunk's end
    `start + chunk_len` fits in a `usize`.

    Proof. Rust computes `chunk_len = cs_degree - 2` with a checked subtraction and asserts it is not zero;
    the Reference panics unless `cs_degree - 2 > 0`. So for `cs_degree < 3` both fail. Otherwise both build
    the same list in four parts. With no sets, the first and last identities are absent on both sides
    (Rust's `is_empty` tests, the Reference's `sets[0]?` and `head?`). Otherwise the first is
    `l_0 · (1 - z_0)`, the last `(z_l² - z_l) · l_last`, each computed by the field dictionary (`FieldAs`)
    and pushed. The identities between sets are `expressions_loop0_same`. Rust's chunk counts are the
    Reference's `numChunksOf` (`nb_chunks_bind`), so the number of chunks `n` is the same, and the chunks'
    grand products are `expressions_loop1_same` over `List.range' 0 n`. The Reference's last `pure` of the
    concatenation, as an array, is `SameV.map`. -/
theorem expressions_same {p : ℕ} [Fact (Nat.Prime p)] (RF : F → Midfall.Fr p → Prop)
    {delta : Midfall.Fr p} (hF : FieldAs pf RF delta)
    (sets : Slice (Extracted.plonk.permutation.Evaluated F Repr))
    (sets' : Array (Midfall.Halo2.Permutation.SetEvaluated (Midfall.Fr p)))
    (hsets : List.Forall₂ (RelSet RF) sets.val sets'.toList)
    (vk : Extracted.plonk.VerifyingKey F CS Repr Par VPar C VG CRepr CRepr2)
    (arg : Extracted.plonk.permutation.Argument)
    (common : Extracted.plonk.permutation.verifier.CommonEvaluated F Repr)
    (cs' : ConstraintSystem (Midfall.Fr p)) (hq : QueryIndexAs pf.FieldInst vk.cs cs')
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
        lBlind' beta' gamma' x' delta) := by
  have hl := hsets.length_eq
  have hl1 := hcols.length_eq
  have hl2 := hcommon.length_eq
  simp only [Array.length_toList] at hl hl1 hl2
  unfold Extracted.plonk.permutation.expressions Midfall.Halo2.Permutation.expressions
  by_cases hd : vk.cs_degree.val - 2 = 0
  · -- `cs_degree < 3`: Rust's subtraction underflows or its chunk length is zero; the Reference panics
    rw [if_neg (by omega)]
    apply SameV.of_fail
    by_cases hlt : vk.cs_degree.val < 2
    · rw [usize_sub_fail _ _ (by simpa using hlt), bind_fail]
      exact ⟨_, rfl⟩
    · obtain ⟨c, hsub, hcv⟩ := usize_sub_ok vk.cs_degree 2#usize (by simp; omega)
      have hc0 : c = 0#usize := by scalar_tac
      simp only [hsub, bind_ok, hc0, massert, not_true_eq_false, ↓reduceIte, bind_fail]
      exact ⟨_, rfl⟩
  · obtain ⟨c, hsub, hcv⟩ := usize_sub_ok vk.cs_degree 2#usize (by simp; omega)
    have hcv' : c.val = vk.cs_degree.val - 2 := by simpa using hcv
    have hc0 : ¬ c = 0#usize := by scalar_tac
    have hcpos : 0 < vk.cs_degree.val - 2 := by omega
    simp only [hsub, bind_ok, hc0, massert, not_false_eq_true, ↓reduceIte, hcpos, bind_tc_ok,
      core.slice.Slice.is_empty, ← hcv']
    have hcpos' : c.val > 0 := by omega
    simp only [hcpos', ↓reduceIte]
    by_cases hempty : sets.val.length = 0
    · -- no sets: no first or last identity, none between sets, no chunk
      simp only [Slice.length, hempty, decide_true, ↓reduceIte, bind_ok]
      have hnil : sets'.toList = [] := List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; omega)
      have hfirst : sets'[0]? = none := by rw [Array.getElem?_eq_none_iff]; omega
      have hlast' : sets'.toList.reverse.head? = none := by simp [hnil]
      simp only [hfirst, hlast']
      have hm := expressions_loop0_same pf RF hF sets sets' hsets l_0 l0' hl0 (Slice.len sets) (by simp)
        0 1#usize (alloc.vec.Vec.new F) [] (by simp; omega) (by simp) (by simp [alloc.vec.Vec.new])
        (by simp [alloc.vec.Vec.new])
      simp only [List.drop_zero, show (1#usize).val = 1 from rfl, Nat.sub_self] at hm
      refine SameV.bind_eq hm ?_
      intro w3 middle hmid hrel3
      have hmlen := mapM_length_except _ _ _ hmid
      simp only [List.length_zip, List.length_drop, Array.length_toList] at hmlen
      -- the chunk counts
      obtain ⟨k1, hk1, hK1⟩ := nb_chunks_bind arg.columns c hcpos'
      obtain ⟨k2, hk2, hK2⟩ := nb_chunks_bind common.permutation_evals c hcpos'
      rw [hK1, hK2]
      obtain ⟨i2, hi2, hi2v⟩ := usize_min_ok k1 k2
      obtain ⟨n, hn, hnv⟩ := usize_min_ok (Slice.len sets) i2
      simp only [hi2, hn, bind_ok, bind_tc_ok]
      have hnv' : min sets'.size (min (Midfall.Halo2.Permutation.numChunksOf cs'.permutation.columns.size c.val)
          (Midfall.Halo2.Permutation.numChunksOf common'.permutationEvals.size c.val)) = n.val := by
        rw [hnv, hi2v, hk1, hk2, hl1, hl2]; simp [hl]
      rw [hnv', List.range_eq_range']
      -- the chunks' grand products
      have hpl := expressions_loop1_same pf pcs RF hF sets sets' hsets vk.domain vk.fixed_commitments
        vk.permutation vk.cs vk.cs_degree vk.transcript_repr cs' hq arg.columns cs'.permutation.columns hcols
        common.permutation_evals common'.permutationEvals hcommon hadv hfix hinst hlast hblind hbeta hgamma hx
        c hcpos' n (by rw [← hnv']; omega) (by rw [← hnv']; omega) (by rw [← hnv']; omega) (by omega)
        n.val 0#usize w3 _ (by simp) hrel3 ?_
      rotate_left
      · have := hrel3.length_eq
        simp at this
        rw [this, ← hnv']
        omega
      refine SameV.map _ (SameV.imp ?_ hpl)
      intro a r h
      simpa using h

    · have h0 : 0 < sets.val.length := by omega
      simp only [Slice.length, hempty, decide_false, Bool.false_eq_true, ↓reduceIte]
      -- the first set's identity, `l_0 * (1 - z_0)`
      have hs0 := forall₂_getElem hsets (0#usize).val (by simpa using h0) (by simp; omega)
      obtain ⟨o, ho, hRo⟩ := hF.one
      obtain ⟨c1, hc1, hR1⟩ := hF.sub hRo hs0.1
      obtain ⟨c2, hc2, hR2⟩ := hF.mul hl0 hR1
      obtain ⟨w1, hw1, hpush1⟩ := push_ok (alloc.vec.Vec.new F) c2 (by simp [alloc.vec.Vec.new]; scalar_tac)
      -- the last set's identity, `(z_l^2 - z_l) * l_last`
      obtain ⟨j, hj, hjv⟩ := usize_sub_ok (Slice.len sets) 1#usize (by simp; omega)
      have hjv' : j.val = sets.val.length - 1 := by simpa using hjv
      have hsl := forall₂_getElem hsets j.val (by omega) (by simp; omega)
      obtain ⟨c3, hc3, hR3⟩ := hF.square hsl.1
      obtain ⟨c4, hc4, hR4⟩ := hF.sub hR3 hsl.1
      obtain ⟨c5, hc5, hR5⟩ := hF.mul hR4 hlast
      obtain ⟨w2, hw2, hpush2⟩ := push_ok w1 c5 (by
        simp only [alloc.vec.Vec.length, hw1, alloc.vec.Vec.new]; simp; omega)
      simp only [index_usize_ok sets 0#usize (by simpa using h0), ho, hc1, hc2, hpush1, hj,
        index_usize_ok sets j (by omega), hc3, hc4, hc5, hpush2, bind_ok, bind_tc_ok]
      -- the Reference's first and last
      have hjl : j.val < sets'.toList.length := by simp; omega
      have hfirst : sets'[0]? = some sets'[0] := Array.getElem?_eq_getElem (by omega)
      have hlast' : sets'.toList.reverse.head? = some sets'.toList[j.val] := by
        rw [List.head?_reverse, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by simp; omega)]
        congr 2; simp; omega
      simp only [hfirst, hlast']
      -- the identities between sets
      have hm := expressions_loop0_same pf RF hF sets sets' hsets l_0 l0' hl0 (Slice.len sets) (by simp)
        (sets.val.length - 1) 1#usize w2
        [l0' * ((1 : Midfall.Fr p) - sets'.toList[(0#usize).val].permutationProductEval),
          (sets'.toList[j.val].permutationProductEval * sets'.toList[j.val].permutationProductEval -
            sets'.toList[j.val].permutationProductEval) * lLast'] (by simp) (by simp) ?_ ?_
      rotate_left
      · rw [hw2, hw1]; simp [alloc.vec.Vec.new]
        exact ⟨by simpa using hR2, by simpa using hR5⟩
      · rw [hw2, hw1]; simp [alloc.vec.Vec.new]; omega
      simp only [List.drop_zero, show (1#usize).val = 1 from rfl, Nat.sub_self] at hm
      refine SameV.bind_eq hm ?_
      intro w3 middle hmid hrel3
      have hmlen := mapM_length_except _ _ _ hmid
      simp only [List.length_zip, List.length_drop, Array.length_toList] at hmlen
      -- the chunk counts
      obtain ⟨k1, hk1, hK1⟩ := nb_chunks_bind arg.columns c hcpos'
      obtain ⟨k2, hk2, hK2⟩ := nb_chunks_bind common.permutation_evals c hcpos'
      rw [hK1, hK2]
      obtain ⟨i2, hi2, hi2v⟩ := usize_min_ok k1 k2
      obtain ⟨n, hn, hnv⟩ := usize_min_ok (Slice.len sets) i2
      simp only [hi2, hn, bind_ok, bind_tc_ok]
      have hnv' : min sets'.size (min (Midfall.Halo2.Permutation.numChunksOf cs'.permutation.columns.size c.val)
          (Midfall.Halo2.Permutation.numChunksOf common'.permutationEvals.size c.val)) = n.val := by
        rw [hnv, hi2v, hk1, hk2, hl1, hl2]; simp [hl]
      rw [hnv', List.range_eq_range']
      -- the chunks' grand products
      have hpl := expressions_loop1_same pf pcs RF hF sets sets' hsets vk.domain vk.fixed_commitments
        vk.permutation vk.cs vk.cs_degree vk.transcript_repr cs' hq arg.columns cs'.permutation.columns hcols
        common.permutation_evals common'.permutationEvals hcommon hadv hfix hinst hlast hblind hbeta hgamma hx
        c hcpos' n (by rw [← hnv']; omega) (by rw [← hnv']; omega) (by rw [← hnv']; omega) (by omega)
        n.val 0#usize w3 _ (by simp) hrel3 ?_
      rotate_left
      · have := hrel3.length_eq
        simp at this
        rw [this, ← hnv']
        omega
      refine SameV.map _ (SameV.imp ?_ hpl)
      intro a r h
      simpa using h

end Midfall.Extraction
