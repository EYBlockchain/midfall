import Midfall.Proofs.Algebra.Stages.Garbage.Middle
import Midfall.Proofs.Algebra.Stages.Garbage.Success
import Midfall.Proofs.Algebra.Stages.Opening.MsmFrame

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.MsmCut: which words the last multiplication gets

## Purpose
The code writes the frame of the last multiplication pair by pair. This file says, for any words in
the slots, that the frame then has the four words of each source at the place of its pair.
`finalMsm_takes` (`LastMsm.lean`) uses it. Layer: algebra (SPEC §10), part 1, group W0 of
docs/STAGES.md.

## Main definitions
* `FrameFrom n cs`: `cs` writes only words of the frame, from word `n` on.
* `HasPair S n sl cs`: `cs` has a pair whose point is copied from the slot `sl`, at a place below
  `n`; what follows it writes behind it.

## Main statements
* `HasPair.words`: **after a run of `cs`, the pair's four words are the words of the slot.**
* `pairs_point`, `pairs_limb`: the pairs of a list of commitments have a pair for each commitment
  that is a point, and, if the linearized polynomial is in the list, for each limb.
* `pairs_frame`: they write the frame only.

## Proof strategy
Induction on the list of commitments, on the code alone. The places grow, so a pair is not written
over by those after it; the slots are not in the frame, so they are not written at all. The run is
read off the cut with `keepsL`. No word is typed: `Opening/MsmFrame.lean` has the same frame for
typed points, which are not known here.

## Assumptions
None.

## Not covered
The scalars: they are any words here.

## References
`Ir/Blocks/Opening/FinalMsm.lean`; `proofs/solidity-verifier/src/lowering/kzg/mod.rs:1604-1662`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Ir

/-! ### Code that writes the frame only -/

/-- **`cs` writes only words of the frame `msm`, from word `n` on.** -/
def FrameFrom (n : ℕ) (cs : List PCode) : Prop :=
  ∀ k, slotsWL (toACodeL cs) k → ∃ i, n ≤ i ∧ k = .mem "msm" i

/-- A later start is a stronger statement. -/
theorem FrameFrom.mono {n m : ℕ} {cs : List PCode} (h : FrameFrom n cs) (hm : m ≤ n) :
    FrameFrom m cs := fun k hk => by
  obtain ⟨i, hi, e⟩ := h k hk
  exact ⟨i, by omega, e⟩

/-- One after the other. -/
theorem FrameFrom.append {n : ℕ} {a b : List PCode} (ha : FrameFrom n a) (hb : FrameFrom n b) :
    FrameFrom n (a ++ b) := fun k hk => by
  rw [toACodeL_append, slotsWL_append] at hk
  exact hk.elim (ha k) (hb k)

/-- A list of pieces. -/
theorem FrameFrom.flatMap {α : Type} {n : ℕ} {f : α → List PCode} : ∀ {l : List α},
    (∀ a ∈ l, FrameFrom n (f a)) → FrameFrom n (l.flatMap f)
  | [], _ => fun k hk => by simp [toACodeL, slotsWL] at hk
  | a :: l, h => by
      rw [List.flatMap_cons]
      exact (h a (List.mem_cons_self ..)).append
        (FrameFrom.flatMap fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Code that writes nothing. -/
theorem FrameFrom.of_none {n : ℕ} {cs : List PCode} (h : ∀ k, ¬ slotsWL (toACodeL cs) k) :
    FrameFrom n cs := fun k hk => absurd hk (h k)

variable (S : OpeningSchedule)

/-- A pair writes its five words. -/
theorem pair_frame (k : ℕ) (src : PExpr) (sl : RegionName × ℕ) (e : PExpr) :
    FrameFrom (5 * k) (pairPC S.msmFrame k src sl e) := fun t ht => by
  simp only [pairPC, copyPt, toACodeL, PCode.toACode, slotsWL, slotsW, cells,
    OpeningSchedule.msmFrame, or_false] at ht
  rcases ht with ⟨j, -, rfl⟩ | rfl
  · exact ⟨_, by omega, rfl⟩
  · exact ⟨_, by omega, rfl⟩

/-- A limb's pair, and the step of its scalar. -/
theorem limb_frame (k j : ℕ) : FrameFrom (5 * (k + j)) (S.limbPC S.msmFrame k j) := by
  refine (pair_frame S (k + j) _ _ _).append (.of_none fun t => ?_)
  split <;> simp [toACodeL, PCode.toACode, slotsWL, slotsW]

/-- A selector's pair. -/
theorem selector_frame (k j a : ℕ) :
    FrameFrom (5 * (k + S.numQuotients)) (S.selectorPC S.msmFrame k j a) :=
  (pair_frame S (k + S.numQuotients + j) _ _ _).mono (by omega)

/-- The pairs of one commitment. -/
theorem comPairs_frame (k s i : ℕ) : ∀ c : ComRef,
    FrameFrom (5 * k) (S.comPairsPC S.msmFrame k s i c)
  | .point a => pair_frame S k _ _ _
  | .identity => .of_none fun t => by simp [OpeningSchedule.comPairsPC, toACodeL, slotsWL]
  | .linearization => by
      refine (FrameFrom.append (.of_none fun t => ?_) (.flatMap fun j _ => ?_)).append
        (.flatMap fun a _ => ?_)
      · simp [toACodeL, PCode.toACode, slotsWL, slotsW]
      · exact (limb_frame S k j).mono (by omega)
      · exact (selector_frame S k a.2 a.1).mono (by omega)

/-- **The pairs of a list of commitments are in the frame**, from the first one's place on. -/
theorem pairs_frame : ∀ (es : List (ℕ × ℕ × ComRef)) (k : ℕ),
    FrameFrom (5 * k) (S.pairsPC S.msmFrame k es)
  | [], _ => .of_none fun t => by simp [OpeningSchedule.pairsPC, toACodeL, slotsWL]
  | (s, i, c) :: es, k =>
      (comPairs_frame S k s i c).append ((pairs_frame es (k + S.comTerms c)).mono (by omega))

/-! ### A pair in the code -/

/-- **`cs` has a pair whose point is copied from the slot `sl`**, at a place below `n`. What comes
    before it writes the frame only, and what comes after it writes the frame behind it. -/
def HasPair (n : ℕ) (sl : RegionName × ℕ) (cs : List PCode) : Prop :=
  ∃ (A B : List PCode) (k : ℕ) (src e : PExpr), cs = A ++ (pairPC S.msmFrame k src sl e ++ B) ∧
    FrameFrom 0 A ∧ FrameFrom (5 * (k + 1)) B ∧ k < n

variable {S}

/-- The pair itself. -/
theorem HasPair.pair (k : ℕ) (src : PExpr) (sl : RegionName × ℕ) (e : PExpr) :
    HasPair S (k + 1) sl (pairPC S.msmFrame k src sl e) :=
  ⟨[], [], k, src, e, by simp, .of_none fun t => by simp [toACodeL, slotsWL],
    .of_none fun t => by simp [toACodeL, slotsWL], by omega⟩

/-- More code after it, which writes behind all places so far. -/
theorem HasPair.left {n m : ℕ} {sl : RegionName × ℕ} {cs ds : List PCode} (h : HasPair S n sl cs)
    (hd : FrameFrom (5 * n) ds) (hm : n ≤ m) : HasPair S m sl (cs ++ ds) := by
  obtain ⟨A, B, k, src, e, rfl, hA, hB, hk⟩ := h
  exact ⟨A, B ++ ds, k, src, e, by simp, hA, hB.append (hd.mono (by omega)), by omega⟩

/-- More code before it, which writes the frame. -/
theorem HasPair.right {n : ℕ} {sl : RegionName × ℕ} {cs ds : List PCode} (h : HasPair S n sl cs)
    (hd : FrameFrom 0 ds) : HasPair S n sl (ds ++ cs) := by
  obtain ⟨A, B, k, src, e, rfl, hA, hB, hk⟩ := h
  exact ⟨ds ++ A, B, k, src, e, by simp, hd.append hA, hB, hk⟩

/-- **After a run of the code, the pair's four words are the words that the slot had before.** -/
theorem HasPair.words {n : ℕ} {sl : RegionName × ℕ} {cs : List PCode} (h : HasPair S n sl cs)
    (hsl : sl.1 ≠ "msm") {C : Ctx} {env : ExecEnv} {ω : Oracle} {V V' : Vars} {σ σ' : Store}
    (hr : semL C env ω (toACodeL cs) V σ = .next V' σ') :
    ∃ k < n, ∀ j < 4, σ' (.mem "msm" (5 * k + j)) = σ (.mem sl.1 (sl.2 + j)) := by
  obtain ⟨A, B, k, src, e, rfl, hA, hB, hk⟩ := h
  refine ⟨k, hk, fun j hj => ?_⟩
  rw [toACodeL_append, toACodeL_append] at hr
  obtain ⟨V₁, σ₁, h₁, hr⟩ := next_split hr
  obtain ⟨V₂, σ₂, h₂, h₃⟩ := next_split hr
  -- the part before does not write the slot
  have k₁ := keepsL C env ω (.mem sl.1 (sl.2 + j)) _ (fun hw => by
    obtain ⟨i, -, e⟩ := hA _ hw
    exact hsl (Slot.mem.inj e).1) V σ
  -- the part after does not write the pair
  have k₃ := keepsL C env ω (.mem "msm" (5 * k + j)) _ (fun hw => by
    obtain ⟨i, hi, e⟩ := hB _ hw
    have := (Slot.mem.inj e).2
    omega) V₂ σ₂
  rw [h₁] at k₁
  rw [h₃] at k₃
  have k₁ : σ₁ (.mem sl.1 (sl.2 + j)) = σ (.mem sl.1 (sl.2 + j)) := k₁
  have k₃ : σ' (.mem "msm" (5 * k + j)) = σ₂ (.mem "msm" (5 * k + j)) := k₃
  rw [k₃, ← k₁]
  -- the pair copies the slot, then stores the scalar behind the four words
  simp only [pairPC, copyPt, toACodeL, PCode.toACode, semL, ACode.sem, Res.next.injEq,
    OpeningSchedule.msmFrame] at h₂
  rw [← h₂.2]
  have h1 : 5 * k + j ≠ 0 + 5 * k + 4 := by omega
  have h2 : 0 + 5 * k ≤ 5 * k + j ∧ 5 * k + j < 0 + 5 * k + 4 := by omega
  simp only [Store.set, Slot.mem.injEq, true_and, h1, ite_false, Store.setM, h2, and_self, ite_true]
  rw [show 5 * k + j - (0 + 5 * k) = j by omega]

/-! ### The pairs of the commitments -/

/-- The number of pairs of a list of commitments. -/
def termsOf (S : OpeningSchedule) (es : List (ℕ × ℕ × ComRef)) : ℕ :=
  (es.map fun e => S.comTerms e.2.2).sum

/-- **Every commitment that is a point has its pair.** -/
theorem pairs_point {s i a : ℕ} : ∀ (es : List (ℕ × ℕ × ComRef)) (k : ℕ),
    (s, i, ComRef.point a) ∈ es → HasPair S (k + termsOf S es) (S.slot a)
      (S.pairsPC S.msmFrame k es)
  | [], _, h => by cases h
  | (s', i', c) :: es, k, h => by
      simp only [termsOf, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      rcases List.mem_cons.1 h with h | h
      · obtain ⟨-, -, rfl⟩ : s = s' ∧ i = i' ∧ ComRef.point a = c := by simpa using h
        exact (HasPair.pair k _ _ _).left (pairs_frame S es (k + 1))
          (Nat.le_add_right (k + 1) _)
      · exact (pairs_point es (k + S.comTerms c) h).right
          ((comPairs_frame S k s' i' c).mono (by omega))

/-- Every limb of the first `n` has its pair. -/
theorem limbs_pair (k : ℕ) {j : ℕ} : ∀ n, j < n → HasPair S (k + n) (S.slot (S.limbMptr + 128 * j))
    ((List.range n).flatMap (S.limbPC S.msmFrame k))
  | 0, h => by omega
  | n + 1, h => by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      by_cases hj : j < n
      · exact (limbs_pair k n hj).left (limb_frame S k n) (by omega)
      · obtain rfl : j = n := by omega
        refine HasPair.right ?_ (.flatMap fun i _ => (limb_frame S k i).mono (by omega))
        refine (HasPair.pair (k + j) _ _ _).left (.of_none fun t => ?_) (by omega)
        split <;> simp [toACodeL, PCode.toACode, slotsWL, slotsW]

/-- **If the linearized polynomial is among the commitments, every limb has its pair.** -/
theorem pairs_limb {s i j : ℕ} (hj : j < S.numQuotients) : ∀ (es : List (ℕ × ℕ × ComRef)) (k : ℕ),
    (s, i, ComRef.linearization) ∈ es → HasPair S (k + termsOf S es)
      (S.slot (S.limbMptr + 128 * j)) (S.pairsPC S.msmFrame k es)
  | [], _, h => by cases h
  | (s', i', c) :: es, k, h => by
      simp only [termsOf, List.map_cons, List.sum_cons, ← Nat.add_assoc]
      rcases List.mem_cons.1 h with h | h
      · obtain ⟨-, -, rfl⟩ : s = s' ∧ i = i' ∧ ComRef.linearization = c := by simpa using h
        have h1 : HasPair S (k + S.linTerms) (S.slot (S.limbMptr + 128 * j))
            (S.linearizedPC S.msmFrame k (S.scalarOf s' i')) :=
          ((limbs_pair k _ hj).right (.of_none fun t => by
            simp [toACodeL, PCode.toACode, slotsWL, slotsW])).left
              (.flatMap fun a _ => selector_frame S k a.2 a.1)
              (by unfold OpeningSchedule.linTerms; omega)
        exact h1.left (pairs_frame S es (k + S.linTerms)) (Nat.le_add_right _ _)
      · exact (pairs_limb hj es (k + S.comTerms c) h).right
          ((comPairs_frame S k s' i' c).mono (by omega))

end Midfall.Proofs.Algebra.Stages
