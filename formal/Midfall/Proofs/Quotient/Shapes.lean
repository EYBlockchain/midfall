import Midfall.Gen.Plan.Quotient.Shapes
import Midfall.Proofs.Quotient.Affine

/-!
# Midfall.Proofs.Quotient.Shapes: a block of seven limbs has the value of the terms it replaces

## Purpose
The lemmas about the recognisers of `Midfall/Gen/Plan/Quotient/Shapes.lean`. A recogniser returns a
block and the terms that are left; each lemma says that the terms have the value of the block plus
the value of what is left, and that the block has seven terms and no new address. Layer: algebra
(SPEC §3), for the compiler (§7.4).

## Main definitions
* `Block.isPair`: the block is of the kind that no circuit uses.
* `Block.Ok`: the block has seven terms and its addresses have a property.
* `Splits`: what a recogniser has to satisfy.

## Main statements
* `findLin_splits`, `findRow_splits`, `findFactoredRow_splits`: the recognisers.
* `findBlock_splits`, `findBlockF_splits`: the first of them that succeeds.
* `limbShape_den`, `splitBlock_den`: an expression as one block, and as a block plus the rest.

## Proof strategy
Each recogniser is a search (`findSome?`) for a candidate, so the lemma is proved for every
candidate. For one candidate it is `others_den` with the test that takes the terms and renames their
keys, then `tidy_den`.

## Assumptions
None.

## Not covered
The products of two limb vectors (`Block.pair`): `Splits` says nothing about them. The compiler
refuses the instructions they lead to.

## References
SPEC §7.4; `docs/quotient-compiler-inventory.md` §10.2, file 3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Gen.Quotient

variable {p : ℕ}

/-! ### What is shown about a recogniser -/

/-- The block is the products of two limb vectors, which no circuit uses. -/
def _root_.Midfall.Gen.Quotient.Block.isPair : Block p → Bool
  | .pair _ _ _ => true
  | _ => false

/-- The block has seven terms, and every address in it has the property `A`. -/
def _root_.Midfall.Gen.Quotient.Block.Ok (A : Nat → Prop) : Block p → Prop
  | .lin ts => ts.length = 7 ∧ Keys A ts
  | .row l ts => A l ∧ ts.length = 7 ∧ Keys A ts
  | .pair _ _ _ => True

/-- **The block and the rest have the value of the terms `ts`**, and only their operands. Nothing is
    said when the block is the products of two vectors. -/
def Splits (v : QMem → Fr p) (P : QMem → Prop) (ts : Terms p) (f : Found p) : Prop :=
  f.1.isPair = false →
    linDen (QExpr.den v) ts = f.1.den (wordV v) + linDen (QExpr.den v) f.2 ∧
    (Keys (QExpr.AllMem P) ts → f.1.Ok (Short P) ∧ Keys (QExpr.AllMem P) f.2)

/-- Seven grouped terms have the value of the terms. -/
theorem block7_den {l g : Lin p Nat} (h : block7 l = some g) (w : Nat → Fr p) :
    linDen w l = linDen w g ∧ g.length = 7 ∧ ∀ A, Keys A l → Keys A g := by
  unfold block7 at h
  dsimp only at h
  split at h <;> cases h
  next h7 => exact ⟨(tidy_den w _ l).symm, h7, fun _ => tidy_keys⟩

/-- A candidate is one of the addresses it was taken from. -/
theorem mem_candidates {l : List Nat} {b : Nat} (h : b ∈ candidates l) : b ∈ l := by
  rw [candidates, List.mem_mergeSort] at h
  exact List.mem_eraseDups.1 h

variable {v : QMem → Fr p} {P : QMem → Prop} {ts : Terms p} {f : Found p}

/-! ### The recognisers -/

/-- A linear block. -/
theorem findLin_splits (hf : findLin ts = some f) : Splits v P ts f := by
  obtain ⟨b, -, hb⟩ := List.exists_of_findSome?_eq_some hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hb
  intro _
  obtain ⟨h1, h2, h3⟩ := block7_den hg (wordV v)
  -- the test is `pick memTerm` with a condition on the address
  have hh : Takes v P (wordV v) (Short P) fun t => (pick memTerm t).filter fun u =>
      decide (b ≤ u.2) && decide (u.2 < b + 224) && decide ((u.2 - b) % 32 = 0) :=
    fun t u hu => memTerm_takes v P t u (Option.filter_eq_some_iff.1 hu).1
  exact ⟨by rw [others_den hh, h1]; rfl,
    fun hk => ⟨⟨h2, h3 _ (filterMap_keys hh hk)⟩, others_keys hk⟩⟩

/-- A row. -/
theorem findRow_splits (hf : findRow ts = some f) : Splits v P ts f := by
  obtain ⟨x, hx, hb⟩ := List.exists_of_findSome?_eq_some hf
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hb
  intro _
  obtain ⟨h1, h2, h3⟩ := block7_den hg (fun q => v (.lit x) * v (.lit q))
  -- the test takes a product with the word at `x`, and names it by the other word
  have hh : Takes v P (fun q => v (.lit x) * v (.lit q)) (Short P)
      fun t => (pick memPair t).bind (partner x) := by
    intro t u hu
    obtain ⟨a, ha, hu⟩ := Option.bind_eq_some_iff.1 hu
    obtain ⟨e, k⟩ := memPair_takes v P t a ha
    unfold partner at hu
    split at hu
    · next h => cases hu; subst h; exact ⟨e, fun hm => (k hm).2⟩
    · split at hu <;> cases hu
      next h => subst h; exact ⟨by rw [e]; dsimp only; ring, fun hm => (k hm).1⟩
  have hl : ∀ l : Lin p Nat, linDen (fun q => v (.lit x) * v (.lit q)) l =
      v (.lit x) * linDen (wordV v) l := fun l => by
    induction l with
    | nil => simp [linDen]
    | cons t l ih => rw [linDen_cons, linDen_cons, ih]; ring
  refine ⟨by rw [others_den hh, h1, hl]; rfl, fun hk => ⟨⟨?_, h2, h3 _ (filterMap_keys hh hk)⟩,
    others_keys hk⟩⟩
  -- `x` is an address of one of the products
  obtain ⟨u, hu, hx⟩ := List.mem_flatMap.1 (mem_candidates hx)
  have := filterMap_keys (memPair_takes v P) hk u hu
  rcases List.mem_pair.1 hx with rfl | rfl
  exacts [this.1, this.2]

/-- All terms as seven words. -/
theorem wholeLin_den {g : Lin p Nat} (h : wholeLin ts = some g) :
    linDen (QExpr.den v) ts = linDen (wordV v) g ∧ g.length = 7 ∧
    (Keys (QExpr.AllMem P) ts → Keys (Short P) g) := by
  obtain ⟨us, hu, hg⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨h1, h2, h3⟩ := block7_den hg (wordV v)
  obtain ⟨h4, h5⟩ := mapM_den (memTerm_takes v P) hu
  exact ⟨h4.trans h1, h2, fun hk => h3 _ (h5 hk)⟩

/-- One term as a row. -/
theorem factoredRow_den {c : Fr p} {e : QExpr (Fr p)} {b : Block p}
    (h : factoredRow c e = some b) :
    c * e.den v = b.den (wordV v) ∧ (e.AllMem P → b.Ok (Short P)) := by
  unfold factoredRow at h
  split at h <;> [skip; cases h]
  next xs l s hf =>
  obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨us, hs, hg⟩ := Option.bind_eq_some_iff.1 hg
  obtain ⟨h1, rfl⟩ := sumOnly_den v hs
  obtain ⟨h2, h3, h4⟩ := wholeLin_den (v := v) (P := P) hg
  refine ⟨?_, fun hm => ?_⟩
  · rw [factors_val v hf]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, Block.den,
      ← h2, ← h1]
    ring
  · obtain ⟨h5, h6⟩ := factors_mem hf hm
    exact ⟨h5 l (by simp), h3, h4 (walk_mem _ (h6 s (by simp)))⟩

/-- A row that is one term. -/
theorem findFactoredRow_splits (hf : findFactoredRow ts = some f) : Splits v P ts f := by
  induction ts generalizing f with
  | nil => cases hf
  | cons t ts ih =>
    unfold findFactoredRow at hf
    split at hf
    · next b hb =>
      cases hf
      intro _
      obtain ⟨h1, h2⟩ := factoredRow_den (v := v) (P := P) hb
      refine ⟨by rw [linDen_cons, h1], fun hk => ?_⟩
      exact ⟨h2 (hk t (by simp)), fun u hu => hk u (by simp [hu])⟩
    · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 hf
      intro hp
      obtain ⟨h1, h2⟩ := ih hg hp
      refine ⟨by simp only [linDen_cons, h1]; ring, fun hk => ?_⟩
      simp only [Keys, List.forall_mem_cons] at hk
      exact ⟨(h2 hk.2).1, List.forall_mem_cons.2 ⟨hk.1, (h2 hk.2).2⟩⟩

/-- The products of two vectors: nothing is claimed. -/
theorem findPair_splits (hf : findPair ts = some f) : Splits v P ts f := by
  obtain ⟨l, -, hl⟩ := List.exists_of_findSome?_eq_some hf
  obtain ⟨r, -, hr⟩ := List.exists_of_findSome?_eq_some hl
  obtain ⟨g, -, rfl⟩ := Option.map_eq_some_iff.1 hr
  exact fun h => by cases h

/-- The first block, for the separate limb instructions. -/
theorem findBlock_splits (hf : findBlock ts = some f) : Splits v P ts f := by
  simp only [findBlock, Option.or_eq_some_iff] at hf
  rcases hf with h | ⟨-, h | ⟨-, h⟩⟩
  exacts [findPair_splits h, findRow_splits h, findLin_splits h]

/-- The first block, for `modarith7`. -/
theorem findBlockF_splits (hf : findBlockF ts = some f) : Splits v P ts f := by
  simp only [findBlockF, Option.or_eq_some_iff] at hf
  rcases hf with h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩
  exacts [findPair_splits h, findFactoredRow_splits h, findRow_splits h, findLin_splits h]

/-! ### An expression as a block -/

/-- The whole list as one block. -/
theorem wholeBlock_den {b : Block p} (h : wholeBlock ts = some b) (hb : b.isPair = false) :
    linDen (QExpr.den v) ts = b.den (wordV v) ∧
    (Keys (QExpr.AllMem P) ts → b.Ok (Short P)) := by
  have hw : ∀ (n : Nat) (find : Terms p → Option (Found p)),
      (∀ f, find ts = some f → Splits v P ts f) → whole n find ts = some b →
      linDen (QExpr.den v) ts = b.den (wordV v) ∧
      (Keys (QExpr.AllMem P) ts → b.Ok (Short P)) := by
    intro n find hs h
    unfold whole at h
    split at h <;> [skip; cases h]
    split at h <;> cases h
    next hf =>
    obtain ⟨h1, h2⟩ := hs _ hf hb
    exact ⟨by rw [h1]; simp [linDen], fun hk => (h2 hk).1⟩
  simp only [wholeBlock, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  · exact hw _ _ (fun _ => findPair_splits) h
  · exact hw _ _ (fun _ => findRow_splits) h
  · obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 h
    obtain ⟨h1, h2, h3⟩ := wholeLin_den (v := v) (P := P) hg
    exact ⟨h1, fun hk => ⟨h2, h3 hk⟩⟩

/-- **An expression that is one block has the block's value.** -/
theorem limbShape_den {e : QExpr (Fr p)} {b : Block p} (h : limbShape e = some b)
    (hb : b.isPair = false) :
    e.den v = b.den (wordV v) ∧ (e.AllMem P → b.Ok (Short P)) := by
  simp only [limbShape, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨ts, hs, hw⟩ := h
  obtain ⟨h1, rfl⟩ := sumOnly_den v hs
  obtain ⟨h2, h3⟩ := wholeBlock_den (v := v) (P := P) hw hb
  exact ⟨by rw [← h2, nonzero_den, ← h1, one_mul], fun hm => h3 (nonzero_keys (walk_mem 1 hm))⟩

/-- A scaled expression. -/
theorem scaleE_den (v : QMem → Fr p) (P : QMem → Prop) (c : Fr p) (a : QExpr (Fr p)) :
    (scaleE c a).den v = c * a.den v ∧ (a.AllMem P → (scaleE c a).AllMem P) := by
  unfold scaleE; split
  · next h => exact ⟨by simp [h], id⟩
  · exact ⟨rfl, fun h => ⟨trivial, h⟩⟩

/-- The expression of a constant and a list of terms has their value and their operands. -/
theorem rebuild_den (v : QMem → Fr p) (k : Fr p) (ts : Terms p) :
    (rebuild k ts).den v = k + linDen (QExpr.den v) ts ∧
    (Keys (QExpr.AllMem P) ts → (rebuild k ts).AllMem P) := by
  suffices h : ∀ a : QExpr (Fr p),
      (ts.foldl (fun a t => .add a (scaleE t.1 t.2)) a).den v =
        a.den v + linDen (QExpr.den v) ts ∧
      (a.AllMem P → Keys (QExpr.AllMem P) ts →
        (ts.foldl (fun a t => .add a (scaleE t.1 t.2)) a).AllMem P) from
    ⟨(h (.const k)).1, (h (.const k)).2 trivial⟩
  induction ts with
  | nil => intro a; exact ⟨by simp [linDen], fun h _ => h⟩
  | cons t ts ih =>
    intro a
    obtain ⟨h1, h2⟩ := ih (.add a (scaleE t.1 t.2))
    obtain ⟨h3, h4⟩ := scaleE_den v P t.1 t.2
    refine ⟨?_, fun ha hk => ?_⟩
    · rw [List.foldl_cons, h1, linDen_cons, QExpr.den, h3]; ring
    · simp only [Keys, List.forall_mem_cons] at hk
      exact h2 ⟨ha, h4 hk.1⟩ hk.2

/-- **An expression that is split has the value of the block plus that of the rest.** -/
theorem splitBlock_den {e x : QExpr (Fr p)} {b : Block p} (h : splitBlock e = some (b, x))
    (hb : b.isPair = false) :
    e.den v = x.den v + b.den (wordV v) ∧
    (e.AllMem P → b.Ok (Short P) ∧ x.AllMem P) := by
  unfold splitBlock at h
  dsimp only at h
  split at h <;> [cases h; skip]
  split at h <;> [cases h; skip]
  next b' rest hf =>
  split at h <;> cases h
  obtain ⟨h1, h2⟩ := findBlock_splits (v := v) (P := P) hf hb
  obtain ⟨h3, h4⟩ := rebuild_den (P := P) v (affine e 1).1 rest
  refine ⟨?_, fun hm => ?_⟩
  · have := affine_den v e 1
    rw [one_mul, ← nonzero_den, h1] at this
    rw [this, h3]; ring
  · obtain ⟨h7, h8⟩ := h2 (nonzero_keys (walk_mem 1 hm))
    exact ⟨h7, h4 h8⟩

end Midfall.Proofs.Quotient
