import Midfall.Proofs.Coverage.Sections.QuotientPlan.Shift

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Blocks: limb blocks at moved addresses

## Purpose
The searches for limb blocks (linear block, row, product of two vectors) and for a fifth power find
the same thing, moved, when all addresses are moved by one distance. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `findLin_up`, `findRow_up`, `findFactoredRow_up`, `findPair_up`, `findBlock_up`.
* `limbShape_up`, `splitBlock_up`: one block for the whole expression, and a block with a rest.
* `pow5Base_up`.

## Proof strategy
A search goes over the addresses in the list in increasing order; the moved list has the moved
addresses in the same order (`candidates_up`), and each candidate passes or fails alike (`Same`).

## Assumptions
`Fits d` for the words of the expression.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Quotient/Shapes.lean` (the Rust lines are in its docstrings).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Gen.Quotient Midfall.Proofs.Quotient

section
variable {p : ℕ} {κ κ' : Type} {d : Nat} {ts : Terms p}

/-! ### Blocks -/

/-- Terms on exactly seven words are a linear block before and after moving. -/
theorem block7_up (l : Lin p Nat) :
    block7 (reKey (· + d) l) = (block7 l).map (reKey (· + d)) := by
  simp only [block7, tidy_reKey (up_inj d) (leAddr_up d), length_reKey]
  split <;> rfl

/-- The first addresses to try are the same, moved: a candidate is an address of the list, and only
    the order and equality of addresses count. -/
theorem candidates_up (l : List Nat) :
    candidates (l.map (· + d)) = (candidates l).map (· + d) := by
  have h : ∀ l : List Nat, (l.map (· + d)).eraseDups = l.eraseDups.map (· + d) := by
    intro l
    induction hn : l.length using Nat.strong_induction_on generalizing l with
    | _ n ih =>
      cases l with
      | nil => rfl
      | cons a l =>
        subst hn
        rw [List.map_cons, List.eraseDups_cons, List.eraseDups_cons, List.map_cons, List.filter_map,
          ih _ (Nat.lt_succ_of_le (List.length_filter_le _ _)) _ rfl]
        congr 3
        refine List.filter_congr fun b _ => ?_
        simp only [Function.comp_apply]
        congr 1
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]; omega
  rw [candidates, candidates, h,
    List.map_mergeSort (s := leAddr) fun a _ b _ => (leAddr_up d a b).symm]

/-- A search over moved candidates finds the moved block. -/
theorem search_up {α β : Type} {l : List Nat} {f : Nat → Option α} (u : α → β)
    {f'' : Nat → Option β} (hf : ∀ b ∈ l, f'' (b + d) = (f b).map u) :
    (l.map (· + d)).findSome? f'' = (l.findSome? f).map u := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ih := ih fun b hb => hf b (List.mem_cons_of_mem _ hb)
    rw [List.map_cons, List.findSome?_cons, List.findSome?_cons, hf a (List.mem_cons_self ..), ih]
    cases f a <;> rfl

/-- **The search for a linear block** finds the same block, moved. -/
theorem findLin_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    findLin (upT d ts) = (findLin ts).map (upF d) := by
  have hc : ((upT d ts).filterMap (pick memTerm)).map (·.2) =
      ((ts.filterMap (pick memTerm)).map (·.2)).map (· + d) := by
    rw [(pickMem_same H).taken, reKey, List.map_map, List.map_map]; rfl
  unfold findLin
  rw [hc, candidates_up]
  refine search_up _ fun b _ => ?_
  have hs : Same d (· + d)
      (fun t => (pick memTerm t).filter fun u => decide (b ≤ u.2) && decide (u.2 < b + 224) &&
        decide ((u.2 - b) % 32 = 0))
      (fun t => (pick memTerm t).filter fun u => decide (b + d ≤ u.2) &&
        decide (u.2 < b + d + 224) && decide ((u.2 - (b + d)) % 32 = 0)) ts := fun t ht => by
    dsimp only
    rw [pickMem_same H t ht]
    cases pick memTerm t with
    | none => rfl
    | some u =>
      simp only [Option.map_some, Option.filter_some, Nat.add_le_add_iff_right,
        show u.2 + d < b + d + 224 ↔ u.2 < b + 224 by omega,
        show u.2 + d - (b + d) = u.2 - b by omega]
      split <;> rfl
  dsimp only
  rw [hs.taken, hs.others, block7_up]
  cases block7 _ <;> rfl

/-- The other factor of a product with the word `x`, moved. -/
theorem partner_up (x : Nat) (u : Fr p × (Nat × Nat)) :
    partner (x + d) (u.1, upP d u.2) = (partner x u).map fun v => (v.1, v.2 + d) := by
  simp only [partner, upP, Nat.add_right_cancel_iff]
  split
  · rfl
  · split <;> rfl

/-- The addresses in products of two words are the same, moved. -/
theorem pairAddrs_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    ((upT d ts).filterMap (pick memPair)).flatMap (fun u => [u.2.1, u.2.2]) =
      ((ts.filterMap (pick memPair)).flatMap fun u => [u.2.1, u.2.2]).map (· + d) := by
  rw [(pickPair_same H).taken, reKey, List.flatMap_map, List.map_flatMap]; rfl

/-- **The search for a row** (the products of one word with seven words) finds the same row, moved.
    -/
theorem findRow_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    findRow (upT d ts) = (findRow ts).map (upF d) := by
  unfold findRow
  rw [pairAddrs_up H, candidates_up]
  refine search_up _ fun x _ => ?_
  have hs : Same d (· + d) (fun t => (pick memPair t).bind (partner x))
      (fun t => (pick memPair t).bind (partner (x + d))) ts := fun t ht => by
    dsimp only
    rw [pickPair_same H t ht]
    cases pick memPair t with
    | none => rfl
    | some u => exact partner_up x u
  dsimp only
  rw [hs.taken, hs.others, block7_up]
  cases block7 _ <;> rfl

/-- A list of terms that is seven scaled words is one after moving. -/
theorem wholeLin_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    wholeLin (upT d ts) = (wholeLin ts).map (reKey (· + d)) := by
  rw [wholeLin, wholeLin, (pickMem_same H).all]
  cases ts.mapM (pick memTerm) with
  | none => rfl
  | some l => exact block7_up l

/-- The factors that are sums read moved words. -/
theorem sums_fit {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) {x : Factors p}
    (hx : factors e = some x) : ∀ s ∈ x.sums, s.AllMem (Fits d) := (factors_mem hx h).2

/-- The terms of a sum read words that the sum reads. -/
theorem sumOnly_fit {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) {c : Fr p} {ts : Terms p}
    (hs : sumOnly e c = some ts) : Keys (QExpr.AllMem (Fits d)) ts := by
  unfold sumOnly at hs
  split at hs <;> cases hs
  exact walk_mem c h

/-- One term that is a word times a sum of seven scaled words is one after moving. -/
theorem factoredRow_up (c : Fr p) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    factoredRow c (e.up d) = (factoredRow c e).map (Block.up d) := by
  simp only [factoredRow, factors_up h]
  cases hx : factors e with
  | none => rfl
  | some x =>
    have hf := sums_fit h hx
    obtain ⟨cs, ms, ss⟩ := x
    rcases ms with _ | ⟨q, _ | ⟨r, ms⟩⟩ <;> [rfl; skip; (cases ss <;> rfl)]
    rcases ss with _ | ⟨s, _ | ⟨s', ss⟩⟩ <;> [rfl; skip; rfl]
    simp only [Factors.up, Option.map_some, List.map_cons, List.map_nil, sumOnly_up]
    cases hs : sumOnly s (c * cs.prod) with
    | none => rfl
    | some ts =>
      simp only [Option.map_some, Option.bind_some,
        wholeLin_up (sumOnly_fit (hf s (List.mem_singleton_self _)) hs), Option.map_map]
      rfl

/-- The search for a term that is a row by itself finds the same row, moved. -/
theorem findFactoredRow_up : ∀ {ts : Terms p}, Keys (QExpr.AllMem (Fits d)) ts →
    findFactoredRow (upT d ts) = (findFactoredRow ts).map (upF d) := by
  intro ts
  induction ts with
  | nil => exact fun _ => rfl
  | cons t ts ih =>
    intro H
    have ih := ih fun t ht => H t (List.mem_cons_of_mem _ ht)
    rw [upT, reKey_cons, findFactoredRow, findFactoredRow]
    dsimp only
    rw [factoredRow_up _ (H t (List.mem_cons_self ..)), ih]
    cases factoredRow t.1 t.2 with
    | some b => rfl
    | none => cases findFactoredRow ts <;> rfl

/-- The position of a word in a vector of seven limbs is a distance, so it does not change. -/
theorem limbIndex_up (b q : Nat) : limbIndex (b + d) (q + d) = limbIndex b q := by
  simp only [limbIndex, Nat.add_le_add_iff_right, show q + d - (b + d) = q - b by omega,
    show q + d < b + d + 224 ↔ q < b + 224 by omega]

/-- The position of a product in the table of two vectors does not change. -/
theorem gridPos_up (l r : Nat) (q : Nat × Nat) :
    gridPos (l + d) (r + d) (upP d q) = gridPos l r q := by
  simp only [gridPos, upP, limbIndex_up]

/-- **The search for a product of two vectors** finds the same product, moved. -/
theorem findPair_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    findPair (upT d ts) = (findPair ts).map (upF d) := by
  unfold findPair
  dsimp only
  rw [pairAddrs_up H, candidates_up, List.filter_map]
  generalize hq : candidates ((ts.filterMap (pick memPair)).flatMap fun u => [u.2.1, u.2.2]) = qs
  have hc : (qs.filter ((fun b => (List.range 7).all fun i => (qs.map (· + d)).contains
      (b + 32 * i)) ∘ (· + d))) =
      qs.filter fun b => (List.range 7).all fun i => qs.contains (b + 32 * i) := by
    refine List.filter_congr fun b _ => ?_
    rw [Function.comp_apply]
    congr 1
    funext i
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
    exact ⟨fun ⟨a, ha, e⟩ => by rwa [show b + 32 * i = a by omega],
      fun ha => ⟨_, ha, by omega⟩⟩
  rw [hc]
  refine search_up _ fun l _ => search_up _ fun r _ => ?_
  have hs : Same d id
      (fun t => (pick memPair t).bind fun u => (gridPos l r u.2).map fun k => (u.1, k))
      (fun t => (pick memPair t).bind fun u => (gridPos (l + d) (r + d) u.2).map fun k => (u.1, k))
      ts := fun t ht => by
    dsimp only
    rw [pickPair_same H t ht]
    cases pick memPair t with
    | none => rfl
    | some u => simp only [Option.map_some, Option.bind_some, gridPos_up, Option.map_map]; rfl
  rw [hs.taken, hs.others, show ∀ l : Lin p (Nat × Nat), reKey id l = l from fun l => List.map_id l]
  cases diagonals _ <;> rfl

/-- Of two searches that move, the first that succeeds moves. -/
theorem or_up {α β : Type} {u : α → β} {x y : Option α} {x' y' : Option β} (hx : x' = x.map u)
    (hy : y' = y.map u) : x'.or y' = (x.or y).map u := by
  subst hx hy; cases x <;> rfl

/-- The search for a block of `modarith7` finds the same block, moved. -/
theorem findBlockF_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    findBlockF (upT d ts) = (findBlockF ts).map (upF d) :=
  or_up (findPair_up H) (or_up (findFactoredRow_up H) (or_up (findRow_up H) (findLin_up H)))

/-- The search for a limb block finds the same block, moved. -/
theorem findBlock_up (H : Keys (QExpr.AllMem (Fits d)) ts) :
    findBlock (upT d ts) = (findBlock ts).map (upF d) :=
  or_up (findPair_up H) (or_up (findRow_up H) (findLin_up H))

/-- A sum that is one block is one after moving. -/
theorem whole_up (n : Nat) {find : Terms p → Option (Found p)}
    (hf : find (upT d ts) = (find ts).map (upF d)) :
    whole n find (upT d ts) = (whole n find ts).map (Block.up d) := by
  unfold whole
  rw [length_reKey, hf]
  split
  · cases find ts with
    | none => rfl
    | some f => obtain ⟨b, _ | ⟨t, l⟩⟩ := f <;> rfl
  · rfl

/-- **An expression that is one limb block** is the moved block after moving. -/
theorem limbShape_up {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    limbShape (e.up d) = (limbShape e).map (Block.up d) := by
  simp only [limbShape, sumOnly_up]
  cases hs : sumOnly e 1 with
  | none => rfl
  | some ts =>
    have H := nonzero_keys (sumOnly_fit h hs)
    change wholeBlock (nonzero (upT d ts)) = (wholeBlock (nonzero ts)).map _
    rw [upT, nonzero_reKey]
    refine or_up (whole_up 49 (findPair_up H)) (or_up (whole_up 7 (findRow_up H)) ?_)
    rw [← upT, wholeLin_up H, Option.map_map, Option.map_map]; rfl

/-- Scaling an expression and moving it can be done in either order. -/
theorem scaleE_up (c : Fr p) (e : QExpr (Fr p)) : scaleE c (e.up d) = (scaleE c e).up d := by
  unfold scaleE; split <;> rfl

/-- The expression made of a constant and moved terms is the moved expression. -/
theorem rebuild_up (k : Fr p) (ts : Terms p) : rebuild k (upT d ts) = (rebuild k ts).up d := by
  suffices ∀ (ts : Terms p) (a : QExpr (Fr p)),
      (upT d ts).foldl (fun a t => .add a (scaleE t.1 t.2)) (a.up d) =
        (ts.foldl (fun a t => .add a (scaleE t.1 t.2)) a).up d from this ts (.const k)
  intro ts
  induction ts with
  | nil => exact fun _ => rfl
  | cons t ts ih =>
    intro a
    rw [upT, reKey_cons, List.foldl_cons, List.foldl_cons]
    dsimp only
    rw [scaleE_up]
    exact ih (.add a (scaleE t.1 t.2))

/-- **A limb block and the rest of the expression**: the same block and rest, moved. -/
theorem splitBlock_up {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    splitBlock (e.up d) = (splitBlock e).map fun s => (s.1.up d, s.2.up d) := by
  have H := nonzero_keys (walk_mem 1 h)
  simp only [splitBlock, affine_up, upT, nonzero_reKey, length_reKey]
  split
  · rfl
  · rw [← upT, findBlock_up (ts := nonzero (affine e 1).2) H]
    cases findBlock (nonzero (affine e 1).2) with
    | none => rfl
    | some f =>
      obtain ⟨b, rest⟩ := f
      simp only [Option.map_some, upF, rebuild_up,
        show (upT d rest).isEmpty = rest.isEmpty by cases rest <;> rfl]
      split <;> rfl

/-- The factors of a moved product are the moved factors. -/
theorem flatFactors_up {F : Type} (e : QExpr F) :
    flatFactors (e.up d) = (flatFactors e).map (QExpr.up d) := by
  induction e with
  | mul a b iha ihb => simp only [QExpr.up, flatFactors, iha, ihb, List.map_append]
  | _ => rfl

/-- Two moved expressions are the same exactly when the two are. -/
theorem sameE_up {F : Type} [DecidableEq F] : ∀ a b : QExpr F, sameE (a.up d) (b.up d) = sameE a b
  | .const _, .const _ => rfl
  | .mem m, .mem m' => by
    simp only [QExpr.up, sameE]
    cases m <;> cases m' <;> simp [QMem.up]
  | .neg a, .neg a' => sameE_up a a'
  | .add a b, .add a' b' => by
    simp only [QExpr.up, sameE, sameE_up a a', sameE_up b b', sameE_up a b', sameE_up b a']
  | .mul a b, .mul a' b' => by
    simp only [QExpr.up, sameE, sameE_up a a', sameE_up b b', sameE_up a b', sameE_up b a']
  | .const _, .mem _ | .const _, .neg _ | .const _, .add _ _ | .const _, .mul _ _
  | .mem _, .const _ | .mem _, .neg _ | .mem _, .add _ _ | .mem _, .mul _ _
  | .neg _, .const _ | .neg _, .mem _ | .neg _, .add _ _ | .neg _, .mul _ _
  | .add _ _, .const _ | .add _ _, .mem _ | .add _ _, .neg _ | .add _ _, .mul _ _
  | .mul _ _, .const _ | .mul _ _, .mem _ | .mul _ _, .neg _ | .mul _ _, .add _ _ => rfl

/-- **A fifth power** is one after moving, of the moved base. -/
theorem pow5Base_up {F : Type} [DecidableEq F] (e : QExpr F) :
    pow5Base (e.up d) = (pow5Base e).map (QExpr.up d) := by
  simp only [pow5Base, flatFactors_up]
  rcases flatFactors e with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨x, _ | ⟨f, _ | ⟨g, l⟩⟩⟩⟩⟩⟩ <;> try rfl
  have h : ([b, c, x, f].map (QExpr.up d)).all (sameE (a.up d)) = [b, c, x, f].all (sameE a) := by
    rw [List.all_map]; congr 1; funext y; exact sameE_up a y
  change (if ([b, c, x, f].map (QExpr.up d)).all (sameE (a.up d)) = true then _ else _) =
    Option.map _ (if [b, c, x, f].all (sameE a) = true then _ else _)
  rw [h]
  cases [b, c, x, f].all (sameE a) <;> rfl

end

end Midfall.Proofs.Coverage.QuotientPlan
