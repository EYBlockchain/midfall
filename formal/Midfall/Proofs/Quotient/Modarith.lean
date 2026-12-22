import Midfall.Gen.Plan.Quotient.Modarith
import Midfall.Proofs.Quotient.Shapes

/-!
# Midfall.Proofs.Quotient.Modarith: the operands of `modarith7` have the value of the expression

## Purpose
The correctness of the recogniser of `modarith7` (`Midfall/Gen/Plan/Quotient/Modarith.lean`): when
it accepts an expression, the operands it returns have the expression's value, every block has seven
terms, every count fits one byte, and every address is one of the expression. Layer: algebra
(SPEC §3), for the compiler (§7.4).

## Main definitions
* `Fused.Ok`: the sizes and addresses of the operands.

## Main statements
* `takeBlocks_den`: the greedy loop keeps the value.
* `spread_den`, `spreadAll_den`: a term as scaled words and scaled products.
* `fuse_den`: the recogniser.

## Proof strategy
The loop's invariant is one equation: *the blocks found so far plus the terms that are left have the
value of all terms*. One turn is `findBlockF_splits`. The rest are `mapM_den` and the lemmas on
grouping.

## Assumptions
None.

## Not covered
Operands with a group of products of two limb vectors; the compiler refuses them.

## References
SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2, file 4.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Gen.Quotient

variable {p : ℕ}

/-- **The operands fit the instruction**: every address has the property `A`, every block has seven
    terms, every count is below 256. -/
structure _root_.Midfall.Gen.Quotient.Fused.Ok (A : Nat → Prop) (m : Fused p) : Prop where
  /-- The condition word. -/
  cond : ∀ q ∈ m.cond, A q
  /-- The limb blocks. -/
  blocks : ∀ b ∈ m.blocks, b.Ok A
  /-- The scaled words. -/
  mems : Keys A m.mems
  /-- The scaled products. -/
  prods : Keys (fun q : Nat × Nat => A q.1 ∧ A q.2) m.prods
  /-- The counts. -/
  counts : m.lin.length < 256 ∧ m.rows.length < 256 ∧ m.mems.length < 256 ∧ m.prods.length < 256

variable {v : QMem → Fr p} {P : QMem → Prop}

/-- **The greedy loop keeps the value**, for every bound. -/
theorem takeBlocks_den : ∀ (n : Nat) (ts : Terms p),
    (∀ b ∈ (takeBlocks n ts).1, b.isPair = false) →
    linDen (QExpr.den v) ts = ((takeBlocks n ts).1.map (Block.den (wordV v))).sum +
      linDen (QExpr.den v) (takeBlocks n ts).2 ∧
    (Keys (QExpr.AllMem P) ts → (∀ b ∈ (takeBlocks n ts).1, b.Ok (Short P)) ∧
      Keys (QExpr.AllMem P) (takeBlocks n ts).2) := by
  intro n
  induction n with
  | zero => intro ts _; simp [takeBlocks]
  | succ n ih =>
    intro ts hp
    unfold takeBlocks at hp ⊢
    split at hp
    · simp
    · next b rest hf =>
      simp only [List.forall_mem_cons] at hp
      obtain ⟨h1, h2⟩ := findBlockF_splits (v := v) (P := P) hf hp.1
      obtain ⟨h3, h4⟩ := ih rest hp.2
      refine ⟨by simp only [List.map_cons, List.sum_cons]; rw [h1, h3]; ring, fun hk => ?_⟩
      obtain ⟨h5, h6⟩ := h2 hk
      exact ⟨List.forall_mem_cons.2 ⟨h5, (h4 h6).1⟩, (h4 h6).2⟩

/-- Two addresses in order: the same product, the same addresses. -/
theorem ordered_spec (v : QMem → Fr p) (A : Nat → Prop) (a b : Nat) :
    prodV v (ordered a b) = v (.lit a) * v (.lit b) ∧
    (A a → A b → A (ordered a b).1 ∧ A (ordered a b).2) := by
  unfold ordered; split
  · exact ⟨rfl, fun h h' => ⟨h, h'⟩⟩
  · exact ⟨mul_comm _ _, fun h h' => ⟨h', h⟩⟩

/-- **A term as scaled words and scaled products has its value.** -/
theorem spread_den {c : Fr p} {e : QExpr (Fr p)} {u : Lin p Nat × Lin p (Nat × Nat)}
    (h : spread c e = some u) :
    c * e.den v = linDen (wordV v) u.1 + linDen (prodV v) u.2 ∧
    (e.AllMem P → Keys (Short P) u.1 ∧
      Keys (fun q : Nat × Nat => Short P q.1 ∧ Short P q.2) u.2) := by
  -- Strategy: the factors of the term; the third form is multiplied out with `affine_den`.
  unfold spread at h
  split at h
  · next xs q hf =>
    cases h
    refine ⟨by rw [factors_val v hf]; simp [linDen]; ring, fun hm => ?_⟩
    simpa [Keys] using (factors_mem hf hm).1
  · next xs q r hf =>
    cases h
    refine ⟨?_, fun hm => ⟨by simp [Keys], ?_⟩⟩
    · rw [factors_val v hf]
      simp only [linDen, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
        (ordered_spec v (fun _ => True) q r).1, List.prod_cons, List.prod_nil]
      ring
    · have := (factors_mem hf hm).1
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at this
      simpa [Keys] using (ordered_spec v (Short P) q r).2 this.1 this.2
  · next xs l s hf =>
    obtain ⟨us, hu, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2⟩ := mapM_den (memTerm_takes v P) hu
    have hmap : ∀ k : Fr p, linDen (prodV v) (us.map fun u => (k * u.1, ordered l u.2)) =
        k * v (.lit l) * linDen (wordV v) us := fun k => by
      clear h1 h2 hu h
      induction us with
      | nil => simp [linDen]
      | cons u us ih =>
        rw [List.map_cons, linDen_cons, linDen_cons, ih,
          (ordered_spec v (fun _ => True) l u.2).1]
        ring
    refine ⟨?_, fun hm => ?_⟩
    · have h3 := affine_den v s 1
      rw [one_mul] at h3
      rw [factors_val v hf, hmap, ← h1]
      simp only [linDen_cons, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h3]
      simp only [linDen, List.map_nil, List.sum_nil]
      ring
    · obtain ⟨h4, h5⟩ := factors_mem hf hm
      have hl := h4 l (by simp)
      refine ⟨by simpa [Keys] using hl, fun t ht => ?_⟩
      obtain ⟨u, hu', rfl⟩ := List.mem_map.1 ht
      exact (ordered_spec v (Short P) l u.2).2 hl
        (h2 (walk_mem 1 (h5 s (by simp))) u hu')
  · cases h

/-- All terms as scaled words and scaled products. -/
theorem spreadAll_den : ∀ {ts : Terms p} {u : Lin p Nat × Lin p (Nat × Nat)},
    spreadAll ts = some u →
    linDen (QExpr.den v) ts = linDen (wordV v) u.1 + linDen (prodV v) u.2 ∧
    (Keys (QExpr.AllMem P) ts → Keys (Short P) u.1 ∧
      Keys (fun q : Nat × Nat => Short P q.1 ∧ Short P q.2) u.2) := by
  intro ts u h
  simp only [spreadAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨xs, hx, h⟩ := h
  cases h
  induction ts generalizing xs with
  | nil => cases hx; simp [linDen, Keys]
  | cons t ts ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at hx
    obtain ⟨x, hx, xs', hxs, h⟩ := hx
    cases h
    obtain ⟨h1, h2⟩ := spread_den (v := v) (P := P) hx
    obtain ⟨h3, h4⟩ := ih _ hxs
    simp only [List.flatMap_cons, linDen_append, linDen_cons]
    refine ⟨by rw [h1, h3]; ring, fun hk => ?_⟩
    simp only [Keys, List.forall_mem_cons, List.mem_append] at hk ⊢
    exact ⟨fun t ht => ht.elim ((h2 hk.1).1 t) ((h4 hk.2).1 t),
      fun t ht => ht.elim ((h2 hk.1).2 t) ((h4 hk.2).2 t)⟩

/-! ### The recogniser -/

/-- No group of products of two vectors: no such block was found. -/
theorem isPair_of_pairs {m : Fused p} (h : m.pairs = []) : ∀ b ∈ m.blocks, b.isPair = false := by
  intro b hb
  cases b with
  | pair l r cs =>
    have := (List.filterMap_eq_nil_iff.1 h) _ hb
    cases this
  | _ => rfl

/-- The recogniser of a sum, under a condition or not. -/
theorem fuseSum_den {cond : Option Nat} {e : QExpr (Fr p)} {m : Fused p}
    (h : fuseSum cond e = some m) (hp : m.pairs = []) :
    m.den (wordV v) = cond.elim 1 (wordV v) * e.den v ∧
    ((∀ q ∈ cond, Short P q) → e.AllMem P → m.Ok (Short P)) := by
  simp only [fuseSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ms, ps⟩, hs, h⟩ := h
  dsimp only at h
  split at h <;> cases h
  next ha =>
  obtain ⟨h1, h2⟩ := takeBlocks_den (v := v) (P := P) _ _ (isPair_of_pairs hp)
  obtain ⟨h3, h4⟩ := spreadAll_den (v := v) (P := P) hs
  refine ⟨?_, fun hc hm => ?_⟩
  · have h5 := affine_den v e 1
    rw [one_mul, ← nonzero_den, h1, h3] at h5
    simp only [Fused.den, tidy_den]
    rw [h5]; ring
  · obtain ⟨h6, h7⟩ := h2 (nonzero_keys (walk_mem 1 hm))
    simp only [Fused.accepted, Bool.and_eq_true, decide_eq_true_eq] at ha
    exact ⟨hc, h6, tidy_keys (h4 h7).1, tidy_keys (h4 h7).2,
      Nat.lt_succ_of_le ha.1.1.1.1.1.1, Nat.lt_succ_of_le ha.1.1.1.1.1.2,
      Nat.lt_succ_of_le ha.1.1.1.2, Nat.lt_succ_of_le ha.1.1.2⟩

/-- **The condition word**: it is a scaled word on one side of a product; its scale goes to the
    other side. -/
theorem condSplit_den {e x : QExpr (Fr p)} {q : Nat} (h : condSplit e = some (q, x)) :
    e.den v = v (.lit q) * x.den v ∧ (e.AllMem P → Short P q ∧ x.AllMem P) := by
  have hm : ∀ {a : QExpr (Fr p)} {c : Fr p} {q : Nat}, memTerm a = some (c, q) →
      a.den v = c * v (.lit q) ∧ (a.AllMem P → Short P q) := fun {a c q} h => by
    simpa using memTerm_takes v P (1, a) (1 * c, q) (by simp [pick, h])
  cases e <;> simp only [condSplit, reduceCtorEq] at h
  next a b =>
  split at h <;> cases h
  · next _ _ c ha =>
    obtain ⟨h3, h4⟩ := hm ha
    obtain ⟨h5, h6⟩ := scaleE_den v P c b
    exact ⟨by rw [h5, QExpr.den, h3]; ring, fun hk => ⟨h4 hk.1, h6 hk.2⟩⟩
  · next _ _ c _ hb =>
    obtain ⟨h3, h4⟩ := hm hb
    obtain ⟨h5, h6⟩ := scaleE_den v P c a
    exact ⟨by rw [h5, QExpr.den, h3]; ring, fun hk => ⟨h4 hk.2, h6 hk.1⟩⟩

/-- **The operands of `modarith7` have the expression's value.**

    In words: when the recogniser gives the operands `m` for the expression `e`, and `m` has no
    group of products of two vectors, then `m` has the value of `e`, for every content `v` of the
    memory; and if every memory operand of `e` has the property `P`, the operands fit the
    instruction and name only two-byte addresses with the property `P`.

    Used by `fusedI_ok` and `emitC_ok` (`Fuse.lean`). -/
theorem fuse_den {e : QExpr (Fr p)} {m : Fused p} (h : fuse e = some m) (hp : m.pairs = []) :
    e.den v = m.den (wordV v) ∧ (e.AllMem P → m.Ok (Short P)) := by
  simp only [fuse, Option.or_eq_some_iff, Option.bind_eq_some_iff] at h
  rcases h with ⟨⟨q, x⟩, hc, h⟩ | ⟨-, h⟩
  · obtain ⟨h1, h2⟩ := fuseSum_den (v := v) (P := P) h hp
    have hc := condSplit_den (v := v) (P := P) hc
    exact ⟨by rw [h1, hc.1]; rfl, fun hm => h2 (by simpa using (hc.2 hm).1) (hc.2 hm).2⟩
  · obtain ⟨h1, h2⟩ := fuseSum_den (v := v) (P := P) h hp
    exact ⟨by rw [h1, Option.elim_none, one_mul], h2 (by simp)⟩

end Midfall.Proofs.Quotient

