import Midfall.Spec.Exclusions
import Midfall.Proofs.Rarity
import Mathlib.LinearAlgebra.Dual.Lemmas
import MidfallSecurity.Accumulator.Local

/-!
# Accumulator.Fold: the pairing defect of an accumulator, and T5 (deferred-check soundness)

## What this file is
The pairing defect of a `KzgAcc`, its behaviour under the Reference's `accumulate`, `collapse`,
`trivial` and `fromDualMsm` (`Midfall/Reference/Exec/Accumulator.lean`), and T5 as a count of
bad folding scalars.

## What it is for
T5 (SECURITY-SPEC §7.5): if a fold passes `KzgAcc.check`, every folded accumulator passes,
unless the folding scalar lies in a set of at most `batchErr` values fixed by the inputs.
Used by `Accumulator/Outer.lean` (verify_final) and `Accumulator/Ivc.lean` (the step's fold).

## Where it sits
Imports `Spec/Exclusions` (`pairingDefect`), `Proofs/Rarity` (`line_subsingleton`) and
`Accumulator/Local` (Core's `batchErr`, the fibre count of `truncate`).

## The main declarations
`KzgAcc.defect`, `check_iff_defect`, `defect_accumulate`, `defect_accumulate_two`,
`defect_collapse`, `check_trivial`, `eval_fromDualMsm`, `atMost_foldBad`,
`deferredCheck_sound`, `deferredCheck_two`, `deferredCheck_powers`, `accumulate_check_of_all`,
`DeferredCheckSound`. The algebra rests on `ofMul_eval` (a side as variable part plus fixed
part, additively), `fixedSum_accMapInsertAdd` (the merge of fixed maps), `accumulate_cons` (the
fold as a `foldl` of `foldStep`) and `foldl_foldStep` (Lemma A by induction).

## How to read it
Algebra first (defects), then counts (bad sets of `r`), then the statements on `check`.

## What it does not do
No random oracle and no algebraic model: the sponge that derives `r` is not ported, so `r` is
universally quantified and the bad set is a function of the inputs only.
-/

set_option autoImplicit false

namespace Midfall.Security.Accumulator

open Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## Shapes and the defect -/

/-- As many bases as scalars (Rust asserts it in `Msm::new`, msm.rs:88; `eval` zips). -/
def AccMsmWellSized (m : AccMsm (Fr p) G₁) : Prop := m.bases.size = m.scalars.size

/-- Both sides well sized. -/
def WellSized (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Prop :=
  AccMsmWellSized a.lhs ∧ AccMsmWellSized a.rhs

/-- Every fixed-base name of `a` is in `fb` (no "Base not provided" panic, msm.rs:153). -/
def NamesIn (fb : Array (String × G₁)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Prop :=
  ∀ e ∈ a.lhs.fixedBaseScalars.toList ++ a.rhs.fixedBaseScalars.toList,
    (fb.findIdx? (fun b => b.1 == e.1)).isSome = true

/-- **The pairing defect of an accumulator**: `pairingDefect` of its two evaluated sides. -/
def defect (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Additive Gₜ :=
  pairingDefect params (a.lhs.eval fb) (a.rhs.eval fb)

/-- **`check` accepts exactly when the defect is zero**, on accumulators that cannot panic.
    Proof: `kzgAcc_check_iff`, `AccMsm.evalChecked_of`, `rustPairingCheck_iff_defect`. -/
theorem check_iff_defect (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (hs : WellSized a) (hn : NamesIn fb a) :
    a.check params fb = .ok true ↔ defect params fb a = 0 := by
  -- Strategy: under `hs` and `hn` both evaluations succeed (`evalChecked_of`), so the first two
  -- conjuncts of `kzgAcc_check_iff` hold and the third is "the defect is zero".
  have hl : a.lhs.evalChecked fb = .ok (a.lhs.eval fb) :=
    AccMsm.evalChecked_of (fun e he => hn e (List.mem_append_left _ he)) hs.1
  have hr : a.rhs.evalChecked fb = .ok (a.rhs.eval fb) :=
    AccMsm.evalChecked_of (fun e he => hn e (List.mem_append_right _ he)) hs.2
  rw [kzgAcc_check_iff, rustPairingCheck_iff_defect]
  simp only [hl, hr, true_and]
  rfl

/-- **A passing check has zero defect**, with no shape hypothesis.
    Proof: `kzgAcc_check_iff` (third conjunct), `rustPairingCheck_iff_defect`. -/
theorem defect_eq_zero_of_check (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (h : a.check params fb = .ok true) : defect params fb a = 0 := by
  -- Short: read the pairing equation out of `kzgAcc_check_iff`.
  exact (rustPairingCheck_iff_defect params _ _).1 ((kzgAcc_check_iff a params fb).1 h).2.2

/-! ## Evaluation in additive form

`AccMsm.eval` is a product in `G₁`; the lemmas below read it as a sum in `Additive G₁`, where the
scalars act linearly. They carry `check_trivial`, `defect_collapse` and Lemma A. -/

/-- The additive value of a list of scalar-base pairs: `Σ s • b` in `Additive G₁`. -/
def pairSum (l : List (Fr p × G₁)) : Additive G₁ :=
  (l.map fun sb => sb.1 • Additive.ofMul sb.2).sum

/-- The additive value of a fixed-base list: `Σ s • base(name)`, each base looked up in `fb` by
    name as `AccMsm.eval` does. -/
def fixedSum (fb : Array (String × G₁)) (l : List (String × Fr p)) : Additive G₁ :=
  (l.map fun nt => nt.2 • Additive.ofMul (AccMsm.lookupFixedBase fb nt.1)).sum

/-- The port's MSM, read additively: the sum of the zipped scalar multiples
    (`msmSpecific_eq_prod`, then `ofMul` of a product is the sum of the `ofMul`s). -/
theorem ofMul_msmSpecific (cs : Array (Fr p)) (bs : Array G₁) :
    Additive.ofMul (msmSpecific cs bs) = pairSum (cs.toList.zip bs.toList) := by
  rw [msmSpecific_eq_prod, ofMul_list_prod, List.map_map]
  rfl

/-- **A well-sized side evaluates to its variable part plus its fixed part**, additively. The
    size hypothesis is what lets the zip of `scalars ++ fixed` with `bases ++ fixed` split into
    two zips (`List.zip_append`). -/
theorem ofMul_eval (m : AccMsm (Fr p) G₁) (fb : Array (String × G₁)) (hm : AccMsmWellSized m) :
    Additive.ofMul (m.eval fb) =
      pairSum (m.scalars.toList.zip m.bases.toList) + fixedSum fb m.fixedBaseScalars.toList := by
  -- Split the zip at the end of the variable part, then rewrite the zip of the two projections
  -- of the fixed part as one map.
  unfold AccMsm.eval
  rw [ofMul_msmSpecific, Array.toList_append, Array.toList_append,
    List.zip_append (by simp [AccMsmWellSized] at hm ⊢; exact hm.symm)]
  simp [pairSum, fixedSum, List.zip_map', Function.comp_def]

/-- `collapse` keeps the value of a well-sized side: the variable part becomes one base, its
    value, with scalar `1` (msm.rs:126-137). -/
theorem eval_collapse (m : AccMsm (Fr p) G₁) (fb : Array (String × G₁)) (hm : AccMsmWellSized m) :
    m.collapse.eval fb = m.eval fb := by
  -- Both sides additively: the collapsed variable part is `1 • value` of the old one.
  apply Additive.ofMul.injective
  rw [ofMul_eval _ _ (by simp [AccMsmWellSized, AccMsm.collapse]), ofMul_eval _ _ hm]
  simp [AccMsm.collapse, pairSum, ofMul_msmSpecific]

/-- An entry of `accMapInsert m k v` is the inserted pair or an entry of `m`. -/
theorem mem_accMapInsert_go {V : Type} (k : String) (v : V) :
    ∀ (l : List (String × V)) (e : String × V),
      e ∈ accMapInsert.go k v l → e = (k, v) ∨ e ∈ l
  | [], e, h => by simpa [accMapInsert.go] using h
  | (k', v') :: rest, e, h => by
      -- Three cases of `go`: replace the head, insert before it, or recurse into the tail.
      unfold accMapInsert.go at h
      split_ifs at h with h₁ h₂
      · simp only [List.mem_cons] at h
        rcases h with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      · simp only [List.mem_cons] at h ⊢
        tauto
      · simp only [List.mem_cons] at h ⊢
        rcases h with h | h
        · exact Or.inr (Or.inl h)
        · rcases mem_accMapInsert_go k v rest e h with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')

/-- Array form of `mem_accMapInsert_go`. -/
theorem mem_accMapInsert {V : Type} (m : Array (String × V)) (k : String) (v : V)
    (e : String × V) (h : e ∈ (accMapInsert m k v).toList) : e = (k, v) ∨ e ∈ m.toList :=
  mem_accMapInsert_go k v m.toList e (by simpa [accMapInsert] using h)

/-- The fixed map of `trivial`: every entry has one of the given names and the scalar `0`. -/
theorem mem_trivial_fixed (names : Array String) (e : String × Fr p)
    (h : e ∈ (names.foldl (fun acc n => accMapInsert acc n 0) #[]).toList) :
    e.1 ∈ names.toList ∧ e.2 = 0 := by
  -- Induction on the list of names, generalising the map built so far: an entry of the result
  -- is an entry of the start map or an inserted `(n, 0)`.
  rw [← Array.foldl_toList] at h
  suffices H : ∀ (l : List String) (init : Array (String × Fr p)),
      e ∈ (l.foldl (fun acc n => accMapInsert acc n 0) init).toList →
        e ∈ init.toList ∨ (e.1 ∈ l ∧ e.2 = 0) by
    rcases H _ _ h with h' | h'
    · simp at h'
    · exact h'
  intro l
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons n rest ih =>
      intro init h
      rcases ih _ h with h' | h'
      · rcases mem_accMapInsert init n 0 e h' with h'' | h''
        · subst h''; exact Or.inr ⟨List.mem_cons_self .., rfl⟩
        · exact Or.inl h''
      · exact Or.inr ⟨List.mem_cons_of_mem _ h'.1, h'.2⟩

/-! ## The weights and Lemma A (the defect of a fold) -/

/-- The weight of input `i` of `accumulate` (accumulator.rs:228-236): `1` for `i = 0`, else
    `r ^ i`, cut by `truncate` under `truncatedChallenges`. Each power is cut separately. -/
def foldWeight (F : Features) (numBits : ℕ) (r : Fr p) (i : ℕ) : Fr p :=
  if i = 0 then 1 else if F.truncatedChallenges then truncate numBits (r ^ i) else r ^ i

/-! ## The Reference's weights, by index -/

/-- `powers.go` by index: the `i`-th entry is `a * x ^ i`. -/
theorem powers_go_eq (x : Fr p) : ∀ (n : ℕ) (a : Fr p),
    powers.go x n a = (List.range n).map fun i => a * x ^ i
  | 0, a => by rw [powers.go]; rfl
  | n + 1, a => by
      -- Peel the head `a = a * x ^ 0`; the tail is `go` from `x * a`, shifted by one index.
      rw [powers.go, powers_go_eq x n, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

/-- **The Reference's `powers` are the powers**: `powers x n = [x ^ 0, …, x ^ (n - 1)]`. -/
theorem powers_eq (x : Fr p) (n : ℕ) : powers x n = (List.range n).map (x ^ ·) := by
  rw [powers, powers_go_eq]
  simp

/-- The weight list `accumulate` zips with its inputs, by index: entry `i` is `r ^ i`, cut by
    `truncate` under `truncatedChallenges`. Entry `0` is `truncate 1` there, not `1`; the fold
    skips it, which is why `foldWeight` sets weight `0` to `1` directly. -/
theorem weights_eq (F : Features) (numBits : ℕ) (r : Fr p) (n : ℕ) :
    (if F.truncatedChallenges then truncatedPowers numBits r n else powers r n) =
      (List.range n).map fun i =>
        if F.truncatedChallenges then truncate numBits (r ^ i) else r ^ i := by
  -- Both branches from `powers_eq`.
  split_ifs <;> simp [truncatedPowers, powers_eq, Function.comp_def]

/-- **Core's batching weights are the fold's weights**, at every index below `n`, when
    `truncate numBits 1 = 1` (weight `0`). Used by `atMost_foldBad`. -/
theorem getD_batchWeights (F : Features) (fc : FieldConsts (Fr p)) (c : Fr p) (n : ℕ)
    (hb : truncate (p := p) fc.numBits 1 = 1) (j : ℕ) (hj : j < n) :
    (batchWeights F fc c n).getD j 0 = foldWeight F fc.numBits c j := by
  -- Read entry `j` of the list (`weights_eq`), then case on `j = 0` and on the feature.
  have hw := weights_eq F fc.numBits c n
  have hbw : batchWeights F fc c n =
      ((List.range n).map fun i =>
        if F.truncatedChallenges then truncate fc.numBits (c ^ i) else c ^ i).toArray := by
    rw [← hw]; unfold batchWeights; split_ifs <;> rfl
  rw [hbw, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hj]
  unfold foldWeight
  by_cases h0 : j = 0
  · subst h0; split_ifs <;> simp_all
  · simp [h0]

/-! ## The fixed-base maps under `accMapInsertAdd` -/

/-- Inserting a new name adds its term to the fixed sum, when the name is not already there
    (the `none` branch of `accMapInsertAdd`). -/
theorem fixedSum_go (fb : Array (String × G₁)) (k : String) (v : Fr p) :
    ∀ l : List (String × Fr p), (∀ e ∈ l, (e.1 == k) = false) →
      fixedSum fb (accMapInsert.go k v l) =
        fixedSum fb l + v • Additive.ofMul (AccMsm.lookupFixedBase fb k)
  | [], _ => by simp [accMapInsert.go, fixedSum]
  | (k', v') :: rest, h => by
      -- The head's name is not `k`, so `go` inserts before it or recurses into the tail.
      have hk : ¬ (k == k') = true := by
        have := h (k', v') List.mem_cons_self
        simp only [beq_eq_false_iff_ne] at this
        simpa [beq_iff_eq] using fun h' => this h'.symm
      unfold accMapInsert.go
      simp only [hk, Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp only [fixedSum, List.map_cons, List.sum_cons]
        abel
      · have ih := fixedSum_go fb k v rest fun e he => h e (List.mem_cons_of_mem _ he)
        simp only [fixedSum, List.map_cons, List.sum_cons] at ih ⊢
        rw [ih]
        abel

/-- **`accMapInsertAdd` adds `v` times the named base** to the fixed sum, in both branches
    (msm.rs:172-178): an existing entry gets `v` added to its scalar, a new name is inserted. -/
theorem fixedSum_accMapInsertAdd (fb : Array (String × G₁)) (acc : Array (String × Fr p))
    (k : String) (v : Fr p) :
    fixedSum fb (accMapInsertAdd acc k v).toList =
      fixedSum fb acc.toList + v • Additive.ofMul (AccMsm.lookupFixedBase fb k) := by
  -- Strategy: case on the lookup. Found at `i`: the list is `take i ++ entry :: drop (i + 1)`
  -- before and after, and only the entry's scalar changes, by `v`. Not found: `fixedSum_go`.
  unfold accMapInsertAdd
  split
  · rename_i i hi
    obtain ⟨hlt, hk, -⟩ := Array.findIdx?_eq_some_iff_getElem.1 hi
    have hk' : acc[i].1 = k := by simpa using hk
    have hget : acc.getD i (k, v) = acc[i] := by simp [Array.getD, hlt]
    rw [hget]
    unfold arraySetD
    simp only [hlt, ↓reduceDIte, Array.toList_set]
    have hl : i < acc.toList.length := by simpa using hlt
    simp only [List.set_eq_take_append_cons_drop, hl, ↓reduceIte]
    conv_rhs => rw [← List.take_append_drop i acc.toList, ← List.getElem_cons_drop hl]
    simp only [fixedSum, List.map_append, List.map_cons, List.sum_append, List.sum_cons,
      Array.getElem_toList, hk', add_smul]
    abel
  · rename_i hn
    have hall : ∀ e ∈ acc.toList, (e.1 == k) = false := fun e he =>
      Array.findIdx?_eq_none_iff.1 hn e (by simpa using he)
    unfold accMapInsert
    simpa using fixedSum_go fb k v acc.toList hall

/-- A name in `accMapInsertAdd acc k v` is `k` or a name of `acc`. -/
theorem name_mem_accMapInsertAdd (acc : Array (String × Fr p)) (k : String) (v : Fr p)
    (e : String × Fr p) (he : e ∈ (accMapInsertAdd acc k v).toList) :
    e.1 = k ∨ ∃ e' ∈ acc.toList, e'.1 = e.1 := by
  -- The found branch overwrites one entry with name `k`; the other branch is `mem_accMapInsert`.
  unfold accMapInsertAdd at he
  split at he
  · unfold arraySetD at he
    split at he
    · rw [Array.toList_set] at he
      rcases List.mem_or_eq_of_mem_set he with h | h
      · exact Or.inr ⟨e, h, rfl⟩
      · exact Or.inl (by rw [h])
    · exact Or.inr ⟨e, he, rfl⟩
  · rcases mem_accMapInsert acc k v e he with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr ⟨e, h, rfl⟩

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- The fixed map of `m.accumulateWithR o r`, as a list: the left fold of `accMapInsertAdd`. -/
theorem fixed_accumulateWithR (m o : AccMsm (Fr p) G₁) (r : Fr p) :
    (m.accumulateWithR o r).fixedBaseScalars =
      o.fixedBaseScalars.toList.foldl (fun acc nv => accMapInsertAdd acc nv.1 (r * nv.2))
        m.fixedBaseScalars := by
  -- The Reference's lambda matches on the pair; it is the same function.
  unfold AccMsm.accumulateWithR
  rw [← Array.foldl_toList]

/-- The fixed sum of the merged map is the first plus `r` times the second. -/
theorem fixedSum_foldl (fb : Array (String × G₁)) (r : Fr p) :
    ∀ (l : List (String × Fr p)) (acc : Array (String × Fr p)),
      fixedSum fb (l.foldl (fun acc nv => accMapInsertAdd acc nv.1 (r * nv.2)) acc).toList =
        fixedSum fb acc.toList + r • fixedSum fb l
  | [], acc => by simp [fixedSum]
  | nv :: rest, acc => by
      -- One insertion (`fixedSum_accMapInsertAdd`), then the induction hypothesis.
      rw [List.foldl_cons, fixedSum_foldl fb r rest, fixedSum_accMapInsertAdd]
      simp only [fixedSum, List.map_cons, List.sum_cons, smul_add, mul_smul]
      abel

/-- Every name of the merged map is a name of one of the two maps. -/
theorem name_mem_foldl (r : Fr p) :
    ∀ (l : List (String × Fr p)) (acc : Array (String × Fr p)) (e : String × Fr p),
      e ∈ (l.foldl (fun acc nv => accMapInsertAdd acc nv.1 (r * nv.2)) acc).toList →
        (∃ e' ∈ acc.toList, e'.1 = e.1) ∨ ∃ e' ∈ l, e'.1 = e.1
  | [], acc, e, he => Or.inl ⟨e, he, rfl⟩
  | nv :: rest, acc, e, he => by
      -- Induction hypothesis, then `name_mem_accMapInsertAdd` for the first insertion.
      rw [List.foldl_cons] at he
      rcases name_mem_foldl r rest _ e he with ⟨e', he', h'⟩ | ⟨e', he', h'⟩
      · rcases name_mem_accMapInsertAdd acc nv.1 (r * nv.2) e' he' with h | ⟨e'', he'', h''⟩
        · exact Or.inr ⟨nv, List.mem_cons_self, by rw [← h', h]⟩
        · exact Or.inl ⟨e'', he'', by rw [h'', h']⟩
      · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h'⟩

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- `accumulateWithR` of well-sized sides is well sized. -/
theorem wellSized_accumulateWithR (m o : AccMsm (Fr p) G₁) (r : Fr p) (hm : AccMsmWellSized m)
    (ho : AccMsmWellSized o) : AccMsmWellSized (m.accumulateWithR o r) := by
  -- Sizes add on both arrays.
  simp only [AccMsmWellSized, AccMsm.accumulateWithR, Array.size_append, Array.size_map] at *
  omega

/-- Scaling every scalar of a list by `r` scales its additive value by `r`. -/
theorem pairSum_scale (r : Fr p) :
    ∀ l : List (Fr p × G₁), pairSum (l.map fun sb => (sb.1 * r, sb.2)) = r • pairSum l
  | [] => by simp [pairSum]
  | sb :: l => by
      -- Head term by `mul_smul`, tail by induction.
      have ih := pairSum_scale r l
      simp only [pairSum, List.map_cons, List.sum_cons] at ih ⊢
      rw [ih, smul_add, mul_comm, mul_smul]


/-- `self + r · other` evaluates to `eval self · (r • eval other)` (msm.rs:163-181).
    Proof: `msmSpecific_eq_prod`, `List.zip_append` (sizes agree), induction on the fixed part
    with `accMapInsertAdd` adding `r * v` under its name. -/
theorem eval_accumulateWithR (m o : AccMsm (Fr p) G₁) (r : Fr p) (fb : Array (String × G₁))
    (hm : AccMsmWellSized m) (ho : AccMsmWellSized o) :
    (m.accumulateWithR o r).eval fb = m.eval fb * gsmul r (o.eval fb) := by
  -- Strategy: additively, `ofMul_eval` splits each side into its variable and fixed parts. The
  -- variable part of the merge is the concatenation, the second scaled by `r`
  -- (`List.zip_append`, `pairSum_scale`); the fixed part is `fixedSum_foldl`.
  apply Additive.ofMul.injective
  have hg : Additive.ofMul (gsmul r (o.eval fb)) = r • Additive.ofMul (o.eval fb) := rfl
  rw [ofMul_mul, hg, ofMul_eval _ _ (wellSized_accumulateWithR m o r hm ho), ofMul_eval _ _ hm,
    ofMul_eval _ _ ho, fixed_accumulateWithR, fixedSum_foldl]
  have hlen : m.scalars.toList.length = m.bases.toList.length := by
    simp [AccMsmWellSized] at hm; simp [hm]
  have hvar : pairSum ((m.accumulateWithR o r).scalars.toList.zip
      (m.accumulateWithR o r).bases.toList) =
      pairSum (m.scalars.toList.zip m.bases.toList) + r • pairSum (o.scalars.toList.zip o.bases.toList) := by
    simp only [AccMsm.accumulateWithR, Array.toList_append, Array.toList_map]
    rw [List.zip_append hlen, List.zip_map_left, ← pairSum_scale]
    simp [pairSum, Function.comp_def]
  rw [hvar, smul_add]
  abel

/-- One step of the fold of `accumulate` (accumulator.rs:232-236): merge the input `x.1` with
    weight `x.2` into both sides of `acc`. -/
def foldStep (acc : KzgAcc (Fr p) G₁ G₂ Gₜ) (x : KzgAcc (Fr p) G₁ G₂ Gₜ × Fr p) :
    KzgAcc (Fr p) G₁ G₂ Gₜ :=
  { lhs := acc.lhs.accumulateWithR x.1.lhs x.2, rhs := acc.rhs.accumulateWithR x.1.rhs x.2 }

omit P in
/-- **`accumulate` on a non-empty array** is the fold of `foldStep` from the first input over
    the other inputs, input `j + 1` with weight `foldWeight (j + 1)`. The weight list's entry `0`
    is dropped with the first input. -/
theorem accumulate_cons (F : Features) (numBits : ℕ) (r : Fr p) (a₀ : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (rest : List (KzgAcc (Fr p) G₁ G₂ Gₜ)) :
    KzgAcc.accumulate F numBits r ⟨a₀ :: rest⟩ =
      .ok ((rest.zip ((List.range rest.length).map fun j => foldWeight F numBits r (j + 1))).foldl
        foldStep a₀) := by
  -- Unfold; the size is not zero; the weights by index (`weights_eq`), with the head dropped.
  unfold KzgAcc.accumulate
  have hw : (List.range rest.length).map (fun j => foldWeight F numBits r (j + 1)) =
      (List.range rest.length).map (fun j =>
        if F.truncatedChallenges then truncate numBits (r ^ (j + 1)) else r ^ (j + 1)) :=
    List.map_congr_left fun j _ => by simp [foldWeight]
  simp only [List.size_toArray, List.length_cons, Nat.add_one_ne_zero, beq_iff_eq,
    ↓reduceIte, weights_eq, List.range_succ_eq_map, List.map_cons, List.map_map, hw]
  rfl

omit [Group G₁] [Group G₂] [Group Gₜ] [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p]
  [PrimeOrderWith Gₜ p] [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] P in
/-- The names of `foldStep acc x` are names of `acc` or of `x.1`. -/
theorem namesIn_foldStep (fb : Array (String × G₁)) (acc : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (x : KzgAcc (Fr p) G₁ G₂ Gₜ × Fr p) (ha : NamesIn fb acc) (hx : NamesIn fb x.1) :
    NamesIn fb (foldStep acc x) := by
  -- Each side's fixed map is a merge (`fixed_accumulateWithR`, `name_mem_foldl`).
  intro e he
  have key : ∀ (m o : AccMsm (Fr p) G₁) (e : String × Fr p),
      e ∈ (m.accumulateWithR o x.2).fixedBaseScalars.toList →
        (∃ e' ∈ m.fixedBaseScalars.toList, e'.1 = e.1) ∨
          ∃ e' ∈ o.fixedBaseScalars.toList, e'.1 = e.1 := fun m o e he => by
    rw [fixed_accumulateWithR] at he
    exact name_mem_foldl x.2 _ _ e he
  rcases List.mem_append.1 he with he | he
  · rcases key _ _ e he with ⟨e', he', h'⟩ | ⟨e', he', h'⟩
    · rw [← h']; exact ha e' (List.mem_append_left _ he')
    · rw [← h']; exact hx e' (List.mem_append_left _ he')
  · rcases key _ _ e he with ⟨e', he', h'⟩ | ⟨e', he', h'⟩
    · rw [← h']; exact ha e' (List.mem_append_right _ he')
    · rw [← h']; exact hx e' (List.mem_append_right _ he')

/-- **The fold, by induction on its list**: sizes and names are kept, and the defect is the
    start's defect plus the weighted defects. The core of Lemma A. -/
theorem foldl_foldStep (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁)) :
    ∀ (l : List (KzgAcc (Fr p) G₁ G₂ Gₜ × Fr p)) (acc : KzgAcc (Fr p) G₁ G₂ Gₜ),
      WellSized acc → (∀ x ∈ l, WellSized x.1) →
      WellSized (l.foldl foldStep acc) ∧
        (NamesIn fb acc → (∀ x ∈ l, NamesIn fb x.1) → NamesIn fb (l.foldl foldStep acc)) ∧
        defect params fb (l.foldl foldStep acc) =
          defect params fb acc + (l.map fun x => x.2 • defect params fb x.1).sum
  | [], acc, ha, _ => ⟨ha, fun h _ => h, by simp⟩
  | x :: l, acc, ha, hl => by
      -- One step: `eval_accumulateWithR` on both sides, then `pairingDefect_batched`; then the
      -- induction hypothesis from `foldStep acc x`.
      have hx := hl x List.mem_cons_self
      have hs : WellSized (foldStep acc x) :=
        ⟨wellSized_accumulateWithR _ _ _ ha.1 hx.1, wellSized_accumulateWithR _ _ _ ha.2 hx.2⟩
      have hd : defect params fb (foldStep acc x) =
          defect params fb acc + x.2 • defect params fb x.1 := by
        unfold defect foldStep
        simp only
        rw [eval_accumulateWithR _ _ _ _ ha.1 hx.1, eval_accumulateWithR _ _ _ _ ha.2 hx.2,
          pairingDefect_batched]
      obtain ⟨ih1, ih2, ih3⟩ :=
        foldl_foldStep params fb l (foldStep acc x) hs fun y hy => hl y (List.mem_cons_of_mem _ hy)
      refine ⟨ih1, fun hna hnl => ih2 (namesIn_foldStep fb acc x hna (hnl x List.mem_cons_self))
        fun y hy => hnl y (List.mem_cons_of_mem _ hy), ?_⟩
      rw [List.foldl_cons, ih3, hd, List.map_cons, List.sum_cons, add_assoc]

/-- **Lemma A: the defect of a fold is the weighted sum of the defects.**
    Proof: `accumulate_cons` (with `powers_eq` inside: `powers r n = [r ^ 0, …]`), then
    `foldl_foldStep` (induction on the `foldl` with `eval_accumulateWithR` on both sides and the
    bilinearity of `P.e`, `pairingDefect_batched`). -/
theorem defect_accumulate (F : Features) (numBits : ℕ) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) (out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : ∀ a ∈ accs.toList, WellSized a)
    (h : KzgAcc.accumulate F numBits r accs = .ok out) :
    WellSized out ∧ ((∀ a ∈ accs.toList, NamesIn fb a) → NamesIn fb out) ∧
    defect params fb out =
      ∑ i : Fin accs.size, foldWeight F numBits r i • defect params fb accs[i] := by
  -- Strategy: 1. an empty array panics; 2. otherwise write it `a₀ :: rest` and read the fold with
  -- `accumulate_cons`; 3. `foldl_foldStep` gives sizes, names and the defect as a list sum;
  -- 4. that sum is the tail of the `Fin` sum (`Fin.sum_univ_succ`, `List.sum_ofFn`), and the
  -- head has weight `foldWeight 0 = 1`.
  rcases accs with ⟨_ | ⟨a₀, rest⟩⟩
  · -- Step 1.
    simp [KzgAcc.accumulate] at h
  · -- Step 2.
    rw [accumulate_cons] at h
    cases h
    -- Step 3.
    have hmem : ∀ x ∈ rest.zip ((List.range rest.length).map fun j =>
        foldWeight F numBits r (j + 1)), x.1 ∈ (List.toArray (a₀ :: rest)).toList := fun x hx =>
      List.mem_cons_of_mem _ (List.of_mem_zip hx).1
    obtain ⟨h1, h2, h3⟩ := foldl_foldStep params fb _ a₀ (hs a₀ List.mem_cons_self)
      fun x hx => hs x.1 (hmem x hx)
    refine ⟨h1, fun hn => h2 (hn a₀ List.mem_cons_self) fun x hx => hn x.1 (hmem x hx), ?_⟩
    -- Step 4.
    have hz : rest.zip ((List.range rest.length).map fun j => foldWeight F numBits r (j + 1)) =
        List.ofFn fun i : Fin rest.length => (rest[i], foldWeight F numBits r (i + 1)) := by
      apply List.ext_getElem <;> simp
    rw [h3, hz, List.map_ofFn, List.sum_ofFn]
    erw [Fin.sum_univ_succ]
    simp [foldWeight]

/-- Lemma A for two inputs, the only arity the repository folds with truncation.
    Proof: `defect_accumulate` at size two (`Fin.sum_univ_two`, weight `0` is `1`). -/
theorem defect_accumulate_two (F : Features) (numBits : ℕ) (r : Fr p)
    (a₀ a₁ out : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (h₀ : WellSized a₀) (h₁ : WellSized a₁)
    (h : KzgAcc.accumulate F numBits r #[a₀, a₁] = .ok out) :
    defect params fb out = defect params fb a₀ + foldWeight F numBits r 1 • defect params fb a₁ := by
  -- Lemma A at size two: the `Fin 2` sum has the terms `0` (weight `1`) and `1`.
  have hs : ∀ a ∈ (#[a₀, a₁] : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)).toList, WellSized a := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl
    · exact h₀
    · exact h₁
  rw [(defect_accumulate F numBits r _ out params fb hs h).2.2]
  erw [Fin.sum_univ_two]
  simp [foldWeight]

/-- `collapse` keeps the defect (msm.rs:126-137). Proof: `eval_collapse` on both sides. -/
theorem defect_collapse (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (hs : WellSized a) :
    defect params fb a.collapse = defect params fb a := by
  -- Each side keeps its value (`eval_collapse`).
  unfold defect KzgAcc.collapse
  rw [eval_collapse _ _ hs.1, eval_collapse _ _ hs.2]

/-- **The trivial accumulator passes** whatever the bases (accumulator.rs:175-188): the
    non-vacuity anchor of T5. Proof: `accMsm_eval_single`, `gsmul_zero`, `map_one`-style
    pairing of the identity; names by induction on the `foldl` of `accMapInsert`. -/
theorem check_trivial (names : Array String) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁))
    (hn : ∀ n ∈ names.toList, (fb.findIdx? (fun b => b.1 == n)).isSome = true) :
    (KzgAcc.trivial (p := p) (G₂ := G₂) (Gₜ := Gₜ) names).check params fb = .ok true := by
  -- Strategy: 1. neither side panics: the left has no fixed name, the right only names of
  -- `names` (`mem_trivial_fixed`, `hn`), and both have one base and one scalar; 2. both sides
  -- evaluate to the identity (`accMsm_eval_single`: `1 • 1 = 1`, and every fixed scalar is `0`);
  -- 3. the defect of `(1, 1)` is zero.
  have hz : ∀ e ∈ (names.foldl (fun acc n => accMapInsert acc n (0 : Fr p)) #[]).toList,
      e.1 ∈ names.toList ∧ e.2 = 0 := mem_trivial_fixed names
  rw [kzgAcc_check_iff]
  refine ⟨AccMsm.evalChecked_of (by simp [KzgAcc.trivial]) rfl,
    AccMsm.evalChecked_of (fun e he => hn _ (hz e he).1) rfl, ?_⟩
  -- Step 2: both sides are the identity.
  have h1 : ∀ fixed : Array (String × Fr p), (∀ e ∈ fixed.toList, e.2 = 0) →
      AccMsm.eval { bases := #[(1 : G₁)], scalars := #[1], fixedBaseScalars := fixed } fb = 1 := by
    intro fixed hf
    rw [accMsm_eval_single, gsmul_one, one_mul]
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨nt, hnt, rfl⟩ := List.mem_map.1 hx
    rw [hf nt hnt, gsmul_zero]
  simp only [KzgAcc.trivial]
  rw [h1 _ (by simp), h1 _ (fun e he => (hz e he).2), rustPairingCheck_iff_defect]
  -- Step 3: `ofMul 1 = 0` on both sides.
  simp [pairingDefect]

/-- The value of one side of a `DualMSM` (labels dropped): `∏ s_i · b_i`. -/
def sideValue (side : Array (CommitmentLabel × Fr p × G₁)) : G₁ :=
  (side.toList.map fun t => gsmul t.2.1 t.2.2).prod

/-- No verifying-key label (`fixed i`, `permutation i`, `custom "-G"`) occurs twice on a side
    (hazard H6: `from_dual_msm` overwrites, accumulator.rs:106,111,115). -/
def FixedLabelsDistinct (d : DualMSM (Fr p) G₁ G₂ Gₜ) : Prop :=
  let key : CommitmentLabel → Option String := fun l => match l with
    | .fixed i => some ("f" ++ toString i)
    | .permutation i => some ("p" ++ toString i)
    | .custom s => if s == "-G" then some "-G" else none
    | _ => none
  ((DualMSM.split d).1.toList.filterMap (fun t => key t.1)).Nodup ∧
    ((DualMSM.split d).2.toList.filterMap (fun t => key t.1)).Nodup

/-! ### `fromDualMsm`, by induction on `processMsm`

`processMsm` walks one side's labelled terms in order. A term whose label is a verifying-key
commitment (`fixed i`, `permutation i`, `custom "-G"`) is moved into the fixed map under its
name, after `sameFixedBase` checked that the map the caller supplied holds that very base; every
other term stays in the variable part. `accMapInsert` overwrites a name already present
(hazard H6), and `FixedLabelsDistinct` is what rules that out: distinct labels have distinct
names (`labelKey_of_movedName`), so every insertion is of a new name. -/

/-- The name under which `fromDualMsm` files a term (accumulator.rs:103-116): a fixed or a
    permutation commitment under its `pre`-prefixed name, the custom label `-G` under `-G`;
    `none` for a term that stays in the variable part. -/
def movedName (pre : String) : CommitmentLabel → Option String
  | .fixed i => some (fixedCommitmentName pre i)
  | .permutation i => some (permCommitmentName pre i)
  | .custom s => if s == "-G" then some "-G" else none
  | _ => none

/-- The key `FixedLabelsDistinct` compares, as a named function: `fN` for `fixed N`, `pN` for
    `permutation N`, `-G` for the custom label `-G`, `none` otherwise. It is the local `key` of
    `FixedLabelsDistinct` (the two agree by definition). -/
def labelKey : CommitmentLabel → Option String
  | .fixed i => some ("f" ++ toString i)
  | .permutation i => some ("p" ++ toString i)
  | .custom s => if s == "-G" then some "-G" else none
  | _ => none

/-- **A `filterMap` stays duplicate-free under a finer key.** If `g a` is defined only where
    `f a` is, and two elements with the same `g`-value have the same `f`-value, then distinct
    `f`-values give distinct `g`-values. Proof: induction on the list; a repeated `g`-value
    `x` at the head would repeat the head's `f`-value in the tail. -/
theorem nodup_filterMap_of {α β γ : Type} (f : α → Option β) (g : α → Option γ)
    (hsome : ∀ a, (g a).isSome → (f a).isSome)
    (hinj : ∀ a b x, g a = some x → g b = some x → f a = f b) :
    ∀ l : List α, (l.filterMap f).Nodup → (l.filterMap g).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      -- Head with no `g`-value: the tail, by induction. Head with `g`-value `x`: its `f`-value
      -- `k` is not repeated in the tail, so neither is `x` (`hinj`).
      rw [List.filterMap_cons] at h
      rw [List.filterMap_cons]
      cases hg : g a with
      | none =>
          apply nodup_filterMap_of f g hsome hinj l
          cases hf : f a with
          | none => simpa [hf] using h
          | some k => simp only [hf] at h; exact (List.nodup_cons.1 h).2
      | some x =>
          obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (hsome a (by simp [hg]))
          simp only [hk] at h
          obtain ⟨hk1, hk2⟩ := List.nodup_cons.1 h
          refine List.nodup_cons.2 ⟨fun hx => hk1 ?_, nodup_filterMap_of f g hsome hinj l hk2⟩
          obtain ⟨b, hb, hgb⟩ := List.mem_filterMap.1 hx
          exact List.mem_filterMap.2 ⟨b, hb, (hinj a b x hg hgb).symm.trans hk⟩

/-- A fixed-commitment name is not a permutation-commitment name: after the common prefix the
    two infixes differ in their second character (`f` against `p`). -/
theorem fixed_ne_perm (pre a b : String) :
    pre ++ "_fixed_com_" ++ a ≠ pre ++ "_perm_com_" ++ b := by
  -- Compare the character lists after the common prefix.
  intro h
  have h' := congrArg String.toList h
  simp only [String.toList_append, List.append_assoc, List.append_cancel_left_eq] at h'
  simp at h'

/-- A fixed- or permutation-commitment name is not `-G`: it has at least ten characters. -/
theorem name_ne_G (pre a s : String) (hs : s = "_fixed_com_" ∨ s = "_perm_com_") :
    pre ++ s ++ a ≠ "-G" := by
  -- Compare lengths.
  intro h
  have h' := congrArg (fun t => t.toList.length) h
  rcases hs with rfl | rfl <;> simp [String.toList_append] at h' <;> omega

/-- **Two labels filed under the same name have the same key.** So `FixedLabelsDistinct`
    (distinct keys) gives distinct names, whatever the prefix `pre`.
    Proof: nine cases. Same kind: the names share the prefix up to the index, so the index
    strings agree (cancellation on `String.toList`). Different kinds: the names differ
    (`fixed_ne_perm`, `name_ne_G`). Two `-G` labels: equal keys. -/
theorem labelKey_of_movedName (pre : String) (l l' : CommitmentLabel) (n : String)
    (h : movedName pre l = some n) (h' : movedName pre l' = some n) : labelKey l = labelKey l' := by
  -- Strategy: as in the docstring, after four facts: left cancellation of `++`, the `-G`
  -- branch names `-G`, and the three name shapes are pairwise distinct.
  have hcanc : ∀ (s a b : String), s ++ a = s ++ b → a = b := fun s a b h =>
    String.ext (by simpa [String.toList_append] using congrArg String.toList h)
  have hG : ∀ (s : String) (m : String), (if (s == "-G") = true then some "-G" else none) = some m →
      m = "-G" := by
    intro s m hm
    split_ifs at hm with hs
    · exact (Option.some.inj hm).symm
  have hfG : ∀ i, fixedCommitmentName pre i ≠ "-G" := fun i => name_ne_G _ _ _ (Or.inl rfl)
  have hpG : ∀ i, permCommitmentName pre i ≠ "-G" := fun i => name_ne_G _ _ _ (Or.inr rfl)
  have hfp : ∀ i j, fixedCommitmentName pre i ≠ permCommitmentName pre j :=
    fun i j => fixed_ne_perm _ _ _
  cases l <;> cases l' <;> simp only [movedName, Option.some.injEq, reduceCtorEq] at h h' <;>
    simp only [labelKey]
  · rw [hcanc _ _ _ (h.trans h'.symm)]
  · exact absurd (h.trans h'.symm) (hfp _ _)
  · exact absurd (h.trans (hG _ _ h')) (hfG _)
  · exact absurd (h'.trans h.symm) (hfp _ _)
  · rw [hcanc _ _ _ (h.trans h'.symm)]
  · exact absurd (h.trans (hG _ _ h')) (hpG _)
  · exact absurd (h'.trans (hG _ _ h)) (hfG _)
  · exact absurd (h'.trans (hG _ _ h)) (hpG _)
  · rw [h, h']

/-- **`sameFixedBase` accepts exactly the base the name's lookup returns**: the name is in the
    map, and `lookupFixedBase` (what `eval` uses) returns `b`. Both read the first entry with
    the name (`findIdx?`). -/
theorem sameFixedBase_spec (fb : Array (String × G₁)) (name : String) (b : G₁)
    (h : KzgAcc.fromDualMsm.sameFixedBase (p := p) (G₂ := G₂) (Gₜ := Gₜ) fb name b = true) :
    (fb.findIdx? (fun e => e.1 == name)).isSome = true ∧ AccMsm.lookupFixedBase fb name = b := by
  -- Case on the lookup; in the found case `decideBool` is `true` only on the equality.
  unfold KzgAcc.fromDualMsm.sameFixedBase at h
  unfold AccMsm.lookupFixedBase
  split at h
  · rename_i i hi
    rw [hi]
    refine ⟨rfl, ?_⟩
    unfold decideBool at h
    split at h
    · assumption
    · cases h
  · cases h

/-- The value of a list of labelled terms, additively: `Σ s • b` (labels dropped). -/
def termSum (L : List (CommitmentLabel × Fr p × G₁)) : Additive G₁ :=
  (L.map fun t => t.2.1 • Additive.ofMul t.2.2).sum

/-- **The loop of `fromDualMsm`, by induction.** Started from a well-sized variable part and a
    fixed map whose names are all in `fb` and none of which a remaining term will be filed
    under, and with no name repeated among the remaining terms, a run of `processMsm` that
    does not panic returns a well-sized side whose names are in `fb` and whose value is the
    start's value plus the value of the terms.
    Proof: induction on the terms. A moved term: `sameFixedBase_spec` gives its name in `fb`
    and its base as the lookup's; the name is new, so `fixedSum_go` adds `s • b`. A kept term:
    `push` on both arrays adds `s • b` to the zipped sum (`List.zip_append`). -/
theorem processMsm_spec (pre : String) (fb : Array (String × G₁)) :
    ∀ (L : List (CommitmentLabel × Fr p × G₁)) (bases : Array G₁) (scalars : Array (Fr p))
      (fixed : Array (String × Fr p)) (m : AccMsm (Fr p) G₁),
      bases.size = scalars.size →
      (∀ e ∈ fixed.toList, (fb.findIdx? (fun b => b.1 == e.1)).isSome = true) →
      (L.filterMap (fun t => movedName pre t.1)).Nodup →
      (∀ e ∈ fixed.toList, e.1 ∉ L.filterMap (fun t => movedName pre t.1)) →
      KzgAcc.fromDualMsm.processMsm (G₂ := G₂) (Gₜ := Gₜ) L pre fb bases scalars fixed = .ok m →
      AccMsmWellSized m ∧
        (∀ e ∈ m.fixedBaseScalars.toList, (fb.findIdx? (fun b => b.1 == e.1)).isSome = true) ∧
        pairSum (m.scalars.toList.zip m.bases.toList) + fixedSum fb m.fixedBaseScalars.toList =
          pairSum (scalars.toList.zip bases.toList) + fixedSum fb fixed.toList + termSum L
  | [], bases, scalars, fixed, m, hs, hn, _, _, h => by
      -- The loop returns its arrays.
      simp only [KzgAcc.fromDualMsm.processMsm, Except.ok.injEq] at h
      subst h
      exact ⟨hs, hn, by simp [termSum]⟩
  | (label, s, b) :: rest, bases, scalars, fixed, m, hs, hn, hnd, hdis, h => by
      -- Strategy: the two kinds of step as `hins` and `hpush` (each the induction hypothesis
      -- plus the value of the step), then a case on the label picks the step the Reference
      -- takes; the `else` branches of `sameFixedBase` panic, so `h` excludes them.
      -- The step that moves the term into the fixed map under `name`.
      have hins : ∀ name : String, movedName pre label = some name →
          KzgAcc.fromDualMsm.sameFixedBase (p := p) (G₂ := G₂) (Gₜ := Gₜ) fb name b = true →
          KzgAcc.fromDualMsm.processMsm (G₂ := G₂) (Gₜ := Gₜ) rest pre fb bases scalars
            (accMapInsert fixed name s) = .ok m →
          AccMsmWellSized m ∧
            (∀ e ∈ m.fixedBaseScalars.toList, (fb.findIdx? (fun b => b.1 == e.1)).isSome = true) ∧
            pairSum (m.scalars.toList.zip m.bases.toList) + fixedSum fb m.fixedBaseScalars.toList =
              pairSum (scalars.toList.zip bases.toList) + fixedSum fb fixed.toList +
                termSum ((label, s, b) :: rest) := by
        intro name hname hsame hrec
        obtain ⟨hfound, hlook⟩ := sameFixedBase_spec fb name b hsame
        rw [List.filterMap_cons, hname] at hnd hdis
        obtain ⟨hnot, hnd'⟩ := List.nodup_cons.1 hnd
        obtain ⟨h1, h2, h3⟩ := processMsm_spec pre fb rest bases scalars _ m hs
          (fun e he => by
            rcases mem_accMapInsert fixed name s e he with rfl | he'
            · exact hfound
            · exact hn e he')
          hnd'
          (fun e he => by
            rcases mem_accMapInsert fixed name s e he with rfl | he'
            · exact hnot
            · exact fun h => hdis e he' (List.mem_cons_of_mem _ h))
          hrec
        refine ⟨h1, h2, ?_⟩
        have hall : ∀ e ∈ fixed.toList, (e.1 == name) = false := fun e he => by
          have := hdis e he
          simp only [List.mem_cons, not_or] at this
          simpa using this.1
        have hfs : fixedSum fb (accMapInsert fixed name s).toList =
            fixedSum fb fixed.toList + s • Additive.ofMul b := by
          unfold accMapInsert
          rw [← hlook]
          simpa using fixedSum_go fb name s fixed.toList hall
        rw [h3, hfs]
        simp only [termSum, List.map_cons, List.sum_cons]
        abel
      -- The step that keeps the term in the variable part.
      have hpush : movedName pre label = none →
          KzgAcc.fromDualMsm.processMsm (G₂ := G₂) (Gₜ := Gₜ) rest pre fb (bases.push b)
            (scalars.push s) fixed = .ok m →
          AccMsmWellSized m ∧
            (∀ e ∈ m.fixedBaseScalars.toList, (fb.findIdx? (fun b => b.1 == e.1)).isSome = true) ∧
            pairSum (m.scalars.toList.zip m.bases.toList) + fixedSum fb m.fixedBaseScalars.toList =
              pairSum (scalars.toList.zip bases.toList) + fixedSum fb fixed.toList +
                termSum ((label, s, b) :: rest) := by
        intro hname hrec
        rw [List.filterMap_cons, hname] at hnd hdis
        obtain ⟨h1, h2, h3⟩ := processMsm_spec pre fb rest (bases.push b) (scalars.push s) fixed m
          (by simp [hs]) hn hnd hdis hrec
        refine ⟨h1, h2, ?_⟩
        have hlen : scalars.toList.length = bases.toList.length := by simp [hs]
        rw [h3]
        simp only [Array.toList_push, List.zip_append hlen, pairSum, List.map_append,
          List.sum_append, termSum, List.map_cons, List.sum_cons, List.zip_cons_cons,
          List.zip_nil_left, List.map_nil, List.sum_nil, add_zero]
        abel
      cases label with
      | fixed i =>
          simp only [KzgAcc.fromDualMsm.processMsm] at h
          split_ifs at h with hsame
          exact hins _ rfl hsame h
      | permutation i =>
          simp only [KzgAcc.fromDualMsm.processMsm] at h
          split_ifs at h with hsame
          exact hins _ rfl hsame h
      | custom str =>
          simp only [KzgAcc.fromDualMsm.processMsm] at h
          split_ifs at h with hG hsame
          · exact hins "-G" (by simp [movedName, hG]) hsame h
          · exact hpush (by simp [movedName, hG]) h
      | advice i => exact hpush rfl h
      | instance_ i => exact hpush rfl h
      | noLabel => exact hpush rfl h

/-- **`from_dual_msm` keeps both values** when it does not panic and labels are distinct.
    * In words: if `fromDualMsm` returns an accumulator and no verifying-key label occurs twice
      on a side, the accumulator is well sized, names only bases of `fb`, and each side
      evaluates to the value of the corresponding side of the dual MSM.
    * Hypotheses: `hd`, no repeated verifying-key label (hazard H6: `accMapInsert` overwrites,
      where the circuit adds); `h`, no panic (each moved base is the one `fb` holds).
    * Does not say anything when a label repeats: then the value is in general different.
    * Proof: `processMsm_spec` on each side from empty arrays; its premise "no name repeated"
      is `hd` through `nodup_filterMap_of` and `labelKey_of_movedName`; `termSum` of a side is
      `sideValue` additively (`ofMul_list_prod`). -/
theorem eval_fromDualMsm (d : DualMSM (Fr p) G₁ G₂ Gₜ) (pre : String)
    (fb : Array (String × G₁)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (hd : FixedLabelsDistinct d)
    (h : KzgAcc.fromDualMsm d pre fb = .ok a) :
    WellSized a ∧ NamesIn fb a ∧ a.lhs.eval fb = sideValue (DualMSM.split d).1 ∧
      a.rhs.eval fb = sideValue (DualMSM.split d).2 := by
  -- Strategy: 1. `hd` with `labelKey` (its local `key`, by definition), then the name form of
  -- it; 2. a side's value is its `termSum`; 3. unfold the `do` block: two non-panicking runs of
  -- `processMsm`, read by `processMsm_spec`.
  -- Step 1.
  obtain ⟨hd1, hd2⟩ := hd
  have hk1 : ((DualMSM.split d).1.toList.filterMap (fun t => labelKey t.1)).Nodup := hd1
  have hk2 : ((DualMSM.split d).2.toList.filterMap (fun t => labelKey t.1)).Nodup := hd2
  have hnodup : ∀ side : Array (CommitmentLabel × Fr p × G₁),
      (side.toList.filterMap (fun t => labelKey t.1)).Nodup →
      (side.toList.filterMap (fun t => movedName pre t.1)).Nodup := fun side hk =>
    nodup_filterMap_of _ _
      (fun t ht => by
        rcases t with ⟨l, s, b⟩
        cases l <;> simp only [movedName, labelKey] at ht ⊢
        all_goals first | rfl | (split_ifs at ht ⊢ <;> simp_all) | simp at ht)
      (fun t t' x ht ht' => labelKey_of_movedName pre t.1 t'.1 x ht ht') _ hk
  -- Step 2.
  have hval : ∀ side : Array (CommitmentLabel × Fr p × G₁),
      Additive.ofMul (sideValue side) = termSum side.toList := fun side => by
    unfold sideValue termSum
    rw [ofMul_list_prod, List.map_map]
    rfl
  -- Step 3.
  unfold KzgAcc.fromDualMsm at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  · rename_i l hl
    split at h
    · cases h
    · rename_i r hr
      cases h
      obtain ⟨hl1, hl2, hl3⟩ := processMsm_spec pre fb _ #[] #[] #[] l rfl (by simp) (hnodup _ hk1)
        (by simp) hl
      obtain ⟨hr1, hr2, hr3⟩ := processMsm_spec pre fb _ #[] #[] #[] r rfl (by simp) (hnodup _ hk2)
        (by simp) hr
      refine ⟨⟨hl1, hr1⟩, fun e he => ?_, ?_, ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact hl2 e he
        · exact hr2 e he
      · apply Additive.ofMul.injective
        rw [ofMul_eval _ _ hl1, hl3, hval]
        simp [pairSum, fixedSum]
      · apply Additive.ofMul.injective
        rw [ofMul_eval _ _ hr1, hr3, hval]
        simp [pairSum, fixedSum]

/-! ## Lemma C: bad folding scalars, as counts -/

/-- The folding scalars that cancel a vector of defects `δ` with the fold's weights. -/
def foldBad (F : Features) (numBits : ℕ) {n : ℕ} (δ : Fin n → Additive Gₜ) : Set (Fr p) :=
  {r | ∑ i : Fin n, foldWeight F numBits r i • δ i = 0}

/-- **General count**: a non-zero vector of defects is cancelled by at most `batchErr` scalars.
    Hypothesis `hb`: `truncate numBits 1 = 1`, so weight 0 is the `batchWeights` weight
    (false only for `numBits = 0`). Proof: pick a dual functional `φ` with `φ (δ k) ≠ 0`
    (`Module.Projective.exists_dual_ne_zero`); `foldBad ⊆` the set of `ncard_le_batchErr` for
    `φ ∘ δ`, Core's weights being the fold's (`getD_batchWeights`). -/
theorem atMost_foldBad (F : Features) (fc : FieldConsts (Fr p)) {n : ℕ}
    (δ : Fin n → Additive Gₜ) (hδ : δ ≠ 0) (hb : truncate (p := p) fc.numBits 1 = 1) :
    AtMost (foldBad F fc.numBits δ) (batchErr F fc n) := by
  -- Strategy: 1. a coordinate `k` with `δ k ≠ 0` and a functional `φ` with `φ (δ k) ≠ 0`;
  -- 2. `e = φ ∘ δ` is a non-zero vector of scalars, and `φ` sends a cancelling combination of
  -- the `δ i` to a cancelling combination of the `e i` with the same weights, which are Core's
  -- `batchWeights` (`getD_batchWeights`); 3. the count of `ncard_le_batchErr`.
  classical
  -- Step 1.
  obtain ⟨k, hk⟩ : ∃ k, δ k ≠ 0 := by
    by_contra h
    exact hδ (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod p) (Additive Gₜ), φ (δ k) ≠ 0 :=
    Module.Projective.exists_dual_ne_zero (ZMod p) hk
  -- Step 2.
  set e : Fin n → Fr p := fun i => φ (δ i) with he_def
  have he : e ≠ 0 := fun h => hφ (congrFun h k)
  have hsub : foldBad F fc.numBits δ ⊆
      {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e j = 0} := by
    intro c hc
    simp only [foldBad, Set.mem_ofPred_eq] at hc ⊢
    have h := congrArg φ hc
    rw [map_sum, map_zero] at h
    simpa [getD_batchWeights F fc c n hb _ (Fin.isLt _), he_def, map_smul, smul_eq_mul] using h
  -- Step 3.
  unfold AtMost
  calc (foldBad F fc.numBits δ).encard
      ≤ {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e j = 0}.encard :=
        Set.encard_le_encard hsub
    _ = ({c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD (j : ℕ) 0 * e j = 0}.ncard :
          ℕ∞) := (Set.toFinite _).cast_ncard_eq.symm
    _ ≤ batchErr F fc n := Nat.cast_le.2 (ncard_le_batchErr F fc n e he)

/-- The two-input bound: `⌈p / 2^k⌉` with truncation, `1` without. -/
def fold2Bound (p : ℕ) (F : Features) (numBits : ℕ) : ℕ :=
  if F.truncatedChallenges then (p + 2 ^ truncBits numBits - 1) / 2 ^ truncBits numBits else 1

/-- **Two inputs (C2 and CT)**: at most `fold2Bound` scalars cancel two defects not both zero.
    Proof: at most one weight `t` gives `δ₀ + t • δ₁ = 0` (`smul_eq_zero`, `sub_smul`); under
    truncation its preimage is a fibre (`truncate_fibre_atMost`, `AtMost.preimage`). -/
theorem atMost_foldBad_two (F : Features) (numBits : ℕ) (δ₀ δ₁ : Additive Gₜ)
    (h : δ₀ ≠ 0 ∨ δ₁ ≠ 0) :
    AtMost {r : Fr p | δ₀ + foldWeight F numBits r 1 • δ₁ = 0} (fold2Bound p F numBits) := by
  -- Strategy: the weights `t` with `δ₀ + t • δ₁ = 0` form a subsingleton (`line_subsingleton`).
  -- Untruncated, the weight is `r` itself; truncated, the bad `r` are the preimage of that
  -- subsingleton under `truncate`, whose fibres `truncate_fibre_atMost` counts.
  have hT : AtMost {t : Fr p | δ₀ + t • δ₁ = 0} 1 :=
    Set.encard_le_one_iff.2 fun a b ha hb =>
      Midfall.Proofs.Rarity.line_subsingleton (K := ZMod p) δ₀ δ₁
        (fun h' => h.elim (· h'.1) (· h'.2)) ha hb
  unfold fold2Bound foldWeight
  by_cases ht : F.truncatedChallenges
  · simp only [ht, one_ne_zero, ↓reduceIte, pow_one]
    have := hT.preimage (truncate numBits) fun c _ => truncate_fibre_atMost numBits c
    simpa using this
  · simp only [ht, one_ne_zero, ↓reduceIte, pow_one, Bool.false_eq_true]
    exact hT

/-! ## T5 on the Reference's `accumulate` and `check` -/

/-- **A passing fold cancels the vector of input defects**: every scalar whose fold passes
    `check` lies in `foldBad` of the defects `δ i = defect accs[i]` (Lemma A, then
    `defect_eq_zero_of_check` on the output). The common step of the T5 statements. -/
theorem passing_subset_foldBad (F : Features) (numBits : ℕ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ))
    (hs : ∀ a ∈ accs.toList, WellSized a) :
    {r : Fr p | ∃ out, KzgAcc.accumulate F numBits r accs = .ok out ∧
      out.check params fb = .ok true} ⊆
      foldBad F numBits fun i : Fin accs.size => defect params fb accs[i] := by
  -- The output's defect is zero and is the weighted sum of the inputs' defects.
  rintro r ⟨out, hacc, hcheck⟩
  have h0 := defect_eq_zero_of_check out params fb hcheck
  rw [(defect_accumulate F numBits r accs out params fb hs hacc).2.2] at h0
  exact h0

/-- **A failing input makes the vector of defects non-zero**: an input that does not pass
    `check`, but cannot panic, has a non-zero defect (`check_iff_defect`). -/
theorem defects_ne_zero (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hfail : ¬ ∀ a ∈ accs.toList, a.check params fb = .ok true) :
    (fun i : Fin accs.size => defect params fb accs[i]) ≠ 0 := by
  -- If every defect were zero, every input would pass.
  intro h0
  apply hfail
  intro a ha
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
  rw [check_iff_defect _ _ _ (hs _ ha) (hn _ ha)]
  have := congrFun h0 ⟨i, by simpa using hi⟩
  simpa using this

/-- **T5, deferred-check soundness (general count).** If some input fails `check`, at most
    `batchErr F fc n` scalars `r` make the fold pass. The bad set depends on the inputs only.
    Hypotheses: `hs`, `hn`: no panic (else `check` rejects for another reason); `hb` as in
    `atMost_foldBad`. Does not say how `r` is drawn. Proof: `defect_accumulate`,
    `check_iff_defect`, `atMost_foldBad`. -/
theorem deferredCheck_sound (F : Features) (fc : FieldConsts (Fr p))
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hb : truncate (p := p) fc.numBits 1 = 1)
    (hfail : ¬ ∀ a ∈ accs.toList, a.check params fb = .ok true) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      out.check params fb = .ok true} (batchErr F fc accs.size) :=
  -- The passing scalars lie in `foldBad` of a non-zero vector of defects; `atMost_foldBad`.
  (atMost_foldBad F fc _ (defects_ne_zero params fb accs hs hn hfail) hb).mono
    (passing_subset_foldBad F fc.numBits params fb accs hs) le_rfl

/-- **T5, two inputs**, both profiles: at most `fold2Bound` bad scalars (about `2^-128 · p`
    truncated, one untruncated). Proof: `defect_accumulate_two`, `atMost_foldBad_two`. -/
theorem deferredCheck_two (F : Features) (numBits : ℕ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (a₀ a₁ : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (h₀ : WellSized a₀) (h₁ : WellSized a₁) (n₀ : NamesIn fb a₀) (n₁ : NamesIn fb a₁)
    (hfail : ¬ (a₀.check params fb = .ok true ∧ a₁.check params fb = .ok true)) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F numBits r #[a₀, a₁] = .ok out ∧
      out.check params fb = .ok true} (fold2Bound p F numBits) := by
  -- Strategy: an input fails, so its defect is not zero (`check_iff_defect`); a passing scalar
  -- cancels `δ₀ + w₁ δ₁` (`defect_accumulate_two`, `defect_eq_zero_of_check`);
  -- `atMost_foldBad_two`.
  have hne : defect params fb a₀ ≠ 0 ∨ defect params fb a₁ ≠ 0 := by
    by_contra h
    push Not at h
    exact hfail ⟨(check_iff_defect a₀ params fb h₀ n₀).2 h.1,
      (check_iff_defect a₁ params fb h₁ n₁).2 h.2⟩
  refine (atMost_foldBad_two F numBits _ _ hne).mono ?_ le_rfl
  rintro r ⟨out, hacc, hcheck⟩
  have h0 := defect_eq_zero_of_check out params fb hcheck
  rw [defect_accumulate_two F numBits r a₀ a₁ out params fb h₀ h₁ hacc] at h0
  exact h0

/-- **T5, untruncated, any arity**: at most `n - 1` bad scalars.
    Proof: not through `batchErr` (that route would need `truncate 1 = 1` and Core's
    `batchErr_powers`): the passing scalars lie in `foldBad` (`passing_subset_foldBad`), where
    the weights are the powers `r ^ i`; a functional `φ` that does not vanish on the non-zero
    defect vector turns the cancelling sum into a non-zero polynomial of degree at most `n - 1`
    in `r` (`atMost_sum_mul_pow`). -/
theorem deferredCheck_powers (F : Features) (fc : FieldConsts (Fr p))
    (hF : F.truncatedChallenges = false) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hfail : ¬ ∀ a ∈ accs.toList, a.check params fb = .ok true) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      out.check params fb = .ok true} (accs.size - 1) := by
  -- Steps: 1. the defect vector is non-zero, so the array is not empty; write it `a₀ :: rest`
  -- so that its size is `rest.length + 1`; 2. a functional `φ` and `e = φ ∘ δ ≠ 0`; 3. a passing
  -- scalar is a root of `∑ e i * r ^ i` (untruncated weights are the powers); 4. the root count.
  have hδ := defects_ne_zero params fb accs hs hn hfail
  have hsub := passing_subset_foldBad F fc.numBits params fb accs hs
  rcases accs with ⟨_ | ⟨a₀, rest⟩⟩
  · -- Step 1: an empty array has no failing input.
    exact absurd (fun a ha => by simp at ha) hfail
  · -- Step 2.
    set δ : Fin (rest.length + 1) → Additive Gₜ :=
      fun i => defect params fb (List.toArray (a₀ :: rest))[i] with hδ_def
    obtain ⟨k, hk⟩ : ∃ k, δ k ≠ 0 := by
      by_contra h
      exact hδ (funext fun i => not_not.1 fun hi => h ⟨i, hi⟩)
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual (ZMod p) (Additive Gₜ), φ (δ k) ≠ 0 :=
      Module.Projective.exists_dual_ne_zero (ZMod p) hk
    set e : Fin (rest.length + 1) → Fr p := fun i => φ (δ i) with he_def
    have he : e ≠ 0 := fun h => hφ (congrFun h k)
    -- Step 3 and 4.
    refine (atMost_sum_mul_pow he).mono (fun r hr => ?_) (by simp)
    have h := congrArg φ (hsub hr)
    simp only [map_sum, map_smul, map_zero, smul_eq_mul] at h
    simp only [Set.mem_ofPred_eq]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hw : foldWeight F fc.numBits r i = r ^ (i : ℕ) := by
      unfold foldWeight
      split_ifs with h0 h1
      · rw [h0, pow_zero]
      · simp [hF] at h1
      · rfl
    rw [hw, mul_comm]

/-- **Lemma B (completeness)**: if every input passes, the fold passes, for every `r`.
    Proof: `defect_accumulate` gives a sum of zeros; `check_iff_defect`. -/
theorem accumulate_check_of_all (F : Features) (numBits : ℕ) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) (out : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (fb : Array (String × G₁))
    (hs : ∀ a ∈ accs.toList, WellSized a) (hn : ∀ a ∈ accs.toList, NamesIn fb a)
    (hall : ∀ a ∈ accs.toList, a.check params fb = .ok true)
    (h : KzgAcc.accumulate F numBits r accs = .ok out) :
    out.check params fb = .ok true := by
  -- Lemma A: the output is well sized, names its bases, and its defect is a sum of zeros.
  obtain ⟨h1, h2, h3⟩ := defect_accumulate F numBits r accs out params fb hs h
  rw [check_iff_defect out params fb h1 (h2 hn), h3]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hi : accs[i] ∈ accs.toList := by simp
  rw [defect_eq_zero_of_check _ params fb (hall _ hi), smul_zero]

/-- **T5 as a proposition** (SPEC §7.5 `Statements.DeferredCheckSound`), for the assembly to
    reuse: the statement of `deferredCheck_sound` for every group, profile and input. -/
def DeferredCheckSound : Prop :=
  ∀ (F : Features) (fc : FieldConsts (Fr p)) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)),
    (∀ a ∈ accs.toList, WellSized a) → (∀ a ∈ accs.toList, NamesIn fb a) →
    truncate (p := p) fc.numBits 1 = 1 →
    ¬ (∀ a ∈ accs.toList, a.check params fb = .ok true) →
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F fc.numBits r accs = .ok out ∧
      out.check params fb = .ok true} (batchErr F fc accs.size)

/-- T5 holds, from `deferredCheck_sound`. -/
theorem deferredCheckSound : DeferredCheckSound (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) :=
  -- Direct application.
  fun F fc params fb accs hs hn hb hf => deferredCheck_sound F fc params fb accs hs hn hb hf

end Midfall.Security.Accumulator
