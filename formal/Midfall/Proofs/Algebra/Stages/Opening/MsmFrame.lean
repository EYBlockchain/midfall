import Midfall.Proofs.Algebra.Stages.Opening.MsmPairs
import Midfall.Proofs.Algebra.Stages.Opening.Powers

/-!
# Midfall.Proofs.Algebra.Stages.Opening.MsmFrame: one pair in the frame of the multiplication

## Purpose
What the code that writes the pairs of the last multiplication does and reads, one pair at a time:
the block's own variables, the frame, and the values it reads. `MsmWrite.lean` uses it for all
pairs. Layer: algebra (SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
* `LinVars`: the block's own variables are the scalars of the linearization.
* `PairsOut`: **the pairs `ps` are written from pair `k` on, and nothing else changed.**
* `MsmVars`, `MsmSlots`: the variables and the slots that the pairs read.

## Main statements
* `PairsOut.append`: pairs, then more pairs.
* `pair_sem`: **one pair**, the copy of the point and the store of the scalar.
* `MsmVars.own`, `MsmSlots.keep`: what is read stays while the frame is written.
* `scalar_ev`: the scalar of a commitment, `x4^s · x1^i`, with its factors 1 left out.

## Proof strategy
The frame is the region `msm`, and nothing that is read is in it. So a value read after some pairs
are written is the one from the start (`PairsOut.other`).

## Assumptions
None.

## Not covered
**That the frame does not overlap the buckets in memory**: the regions are different names; the
bytes are the business of the certified check.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1587-1662`;
`Midfall/Ir/Blocks/Opening/FinalMsm.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan PointSet comRef)

/-! ### The block's own variables -/

/-- **All these variables are `lin_query_scalar_k` or `lin_cur_scalar_k`.** -/
def LinVars (A : Vars) : Prop :=
  ∀ b ∈ A, ∃ k, b.1 = OpeningSchedule.linQ k ∨ b.1 = OpeningSchedule.linC k

/-- Another name reads through them. -/
theorem LinVars.look {A : Vars} (h : LinVars A) (V : Vars) {y : String}
    (hy : ¬ In ["lin_query_scalar_", "lin_cur_scalar_"] y) : look (A ++ V) y = look V y := by
  induction A with
  | nil => rfl
  | cons b A ih =>
      have hb : b.1 ≠ y := by
        rintro rfl
        obtain ⟨k, hk | hk⟩ := h b (by simp) <;> rw [hk] at hy
        · exact hy ((in_idx _ _ _).mpr (by decide))
        · exact hy ((in_idx _ _ _).mpr (by decide))
      rw [List.cons_append, look_cons, ite_eq_right hb]
      exact ih fun b hb => h b (by simp [hb])

/-- An assignment declares nothing. -/
theorem LinVars.vset {A : Vars} (h : LinVars A) (x : String) (v : U256) :
    LinVars (Midfall.Ir.vset A x v) := by
  intro b hb
  have hm : b.1 ∈ (Midfall.Ir.vset A x v).map Prod.fst := List.mem_map_of_mem hb
  rw [vset_names] at hm
  obtain ⟨c, hc, he⟩ := List.mem_map.mp hm
  rw [← he]
  exact h c hc

/-- The two names of a commitment are different. -/
theorem linQ_ne_linC (i j : ℕ) : OpeningSchedule.linQ i ≠ OpeningSchedule.linC j := by
  intro h
  have := congrArg stem h
  simp only [stem_idx] at this
  exact absurd this (by decide)

/-! ### Pairs in the frame -/

section
variable {G : Type}

/-- **The pairs `ps` are written from pair `k` on**, four words of the point and one of the scalar
    each, and nothing else has changed from `σ` to `σ'`. -/
def PairsOut (g1 : G1Codec G) (k : ℕ) (ps : List (G × Fr r)) (σ σ' : Store) : Prop :=
  (∀ i q, ps[i]? = some q → (∀ j < 4, σ' (.mem "msm" (5 * (k + i) + j)) = ptWord g1 q.1 j) ∧
    σ' (.mem "msm" (5 * (k + i) + 4)) = wd q.2) ∧
  ∀ s, ¬ regionW "msm" (5 * k) (5 * ps.length) s → σ' s = σ s

variable {g1 : G1Codec G} {k : ℕ} {ps qs : List (G × Fr r)} {σ σ₁ σ₂ : Store}

/-- No pair. -/
theorem PairsOut.nil : PairsOut g1 k [] σ σ := ⟨fun i q h => by simp at h, fun _ _ => rfl⟩

/-- Pairs, then more pairs. -/
theorem PairsOut.append (h : PairsOut g1 k ps σ σ₁) (h' : PairsOut g1 (k + ps.length) qs σ₁ σ₂) :
    PairsOut g1 k (ps ++ qs) σ σ₂ := by
  refine ⟨fun i q hq => ?_, fun s hs => ?_⟩
  · by_cases hi : i < ps.length
    · -- a pair of the first list: the others are written after it
      rw [List.getElem?_append_left hi] at hq
      obtain ⟨h₁, h₂⟩ := h.1 i q hq
      have hn : ∀ j < 5, ¬ regionW "msm" (5 * (k + ps.length)) (5 * qs.length)
          (.mem "msm" (5 * (k + i) + j)) := by
        rintro j hj ⟨t, -, he⟩
        have := (Slot.mem.inj he).2
        omega
      exact ⟨fun j hj => (h'.2 _ (hn j (by omega))).trans (h₁ j hj),
        (h'.2 _ (hn 4 (by omega))).trans h₂⟩
    · obtain ⟨t, rfl⟩ : ∃ t, i = ps.length + t := ⟨i - ps.length, by omega⟩
      rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at hq
      rw [← Nat.add_assoc k]
      exact h'.1 t q hq
  · refine (h'.2 s fun ⟨t, ht, he⟩ => hs ⟨5 * ps.length + t, ?_, ?_⟩).trans
      (h.2 s fun ⟨t, ht, he⟩ => hs ⟨t, ?_, he⟩)
    · rw [List.length_append]; omega
    · rw [he]; congr 1; omega
    · rw [List.length_append]; omega

/-- **The other regions are unchanged.** -/
theorem PairsOut.other (h : PairsOut g1 k ps σ σ₁) {reg : RegionName} (hr : reg ≠ "msm") (i : ℕ) :
    σ₁ (.mem reg i) = σ (.mem reg i) :=
  h.2 _ fun ⟨_, _, he⟩ => hr (Slot.mem.inj he).1

/-- **One pair** (`pairPC`): the point is copied, then the scalar is stored. The scalar may read any
    region except the frame. -/
theorem pair_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} (S : OpeningSchedule) (V : Vars) {k : ℕ}
    {src : PExpr} {sl : RegionName × ℕ} {e : PExpr} {Q : G} {s : Fr r}
    (hQ : RepPt g1 sl.1 sl.2 Q σ)
    (he : ∀ τ : Store, (∀ reg i, reg ≠ "msm" → τ (.mem reg i) = σ (.mem reg i)) → Ev env V τ e s) :
    ∃ σ', semL C env ω (toACodeL (pairPC S.msmFrame k src sl e)) V σ = .next V σ' ∧
      PairsOut g1 k [(Q, s)] σ σ' := by
  -- the store after the copy
  set τ := Store.setM σ "msm" (0 + 5 * k) sl.1 sl.2 4 with hτ
  have hτo : ∀ reg i, reg ≠ "msm" → τ (.mem reg i) = σ (.mem reg i) := fun reg i hr => by
    simp only [hτ, Store.setM, hr, false_and, ite_false]
  have hv : e.toAExpr.eval env V τ = wd s := he τ hτo
  refine ⟨τ.set (.mem "msm" (0 + 5 * k + 4)) (wd s), ?_, fun i q hq => ?_, fun t ht => ?_⟩
  · simp only [pairPC, copyPt, toACodeL, PCode.toACode, semL, ACode.sem, OpeningSchedule.msmFrame]
    rw [← hτ, hv]
  · obtain ⟨rfl, rfl⟩ : i = 0 ∧ q = (Q, s) := by
      cases i with
      | zero => exact ⟨rfl, by simpa using hq.symm⟩
      | succ i => simp at hq
    refine ⟨fun j hj => ?_, by simp [Store.set]⟩
    have h1 : 5 * (k + 0) + j ≠ 0 + 5 * k + 4 := by omega
    have h2 : 0 + 5 * k ≤ 5 * (k + 0) + j ∧ 5 * (k + 0) + j < 0 + 5 * k + 4 := by omega
    simp only [Store.set, Slot.mem.injEq, true_and, h1, ite_false, hτ, Store.setM, h2, and_self,
      ite_true]
    rw [show 5 * (k + 0) + j - (0 + 5 * k) = j by omega]
    exact hQ j hj
  · have h1 : t ≠ .mem "msm" (0 + 5 * k + 4) := fun h => ht ⟨4, by simp, by rw [h]; simp⟩
    simp only [Store.set, h1, ite_false]
    cases t with
    | var x => rfl
    | mem reg i =>
        refine ite_eq_right fun ⟨h, h'⟩ => ht ⟨i - 5 * k, by simp; omega, ?_⟩
        rw [h]; congr 1; omega

/-! ### What the pairs read -/

/-- **The variables that the pairs read**, all declared before them. -/
structure MsmVars (p : Plan) (a : OpenArg G) (V : Vars) : Prop where
  /-- The modulus. -/
  mod : look V "r" = some rW
  /-- The powers of `x4`, except the power 0, which the code never reads. -/
  x4 : ∀ s, 1 ≤ s → s ≤ p.sets.length → Holds V (idxName "x4_pow_" s) (powT (cutT p) a.1.x4 s)
  /-- `x^(n-1)`. -/
  split : Holds V "lin_x_split" a.2.2.1
  /-- `1 - x^n`. -/
  oneMinus : Holds V "lin_one_minus_x_n" a.2.2.2

variable {env : ExecEnv} {p : Plan} {a : OpenArg G} {V : Vars}

/-- The variables of the linearization do not hide them. -/
theorem MsmVars.own {A : Vars} (h : MsmVars p a V) (hA : LinVars A) : MsmVars p a (A ++ V) where
  mod := (hA.look V (by decide)).trans h.mod
  x4 s h1 h2 := (hA.look V (not_in_idx s)).trans (h.x4 s h1 h2)
  split := (hA.look V (by decide)).trans h.split
  oneMinus := (hA.look V (by decide)).trans h.oneMinus

/-- **The scalar of commitment `i` of set `s`** (`scalarOf`), with its factors 1 left out. -/
theorem scalar_ev (hV : MsmVars p a V) (hσ : RepX1 p a.1.x1 σ) {s i : ℕ} (hs : s < p.sets.length)
    (hi : i < p.opening.x1Count) : Ev env V σ (p.opening.scalarOf s i)
      (powT (cutT p) a.1.x1 i * powT (cutT p) a.1.x4 s) := by
  have hx1 : Ev env V σ (if i = 0 then pd 1 else p.opening.winLd .x1Powers i)
      (powT (cutT p) a.1.x1 i) := by
    split
    · rename_i h; rw [h, powT_zero]; exact .one
    · exact winLd_pow hσ V hi
  unfold OpeningSchedule.scalarOf
  by_cases h0 : s = 0
  · rw [ite_eq_left h0, h0, powT_zero, mul_one]; exact hx1
  · have hx4 : Ev env V σ (pv (idxName "x4_pow_" s)) (powT (cutT p) a.1.x4 s) :=
      .var (hV.x4 s (by omega) (by omega))
    rw [ite_eq_right h0]
    by_cases hi0 : i = 0
    · rw [ite_eq_left hi0, hi0, powT_zero, one_mul]; exact hx4
    · rw [ite_eq_right hi0]; exact .mul hV.mod hx1 hx4

end

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-- **The slots that the pairs read**: the powers of `x1`, the buckets, the points. -/
structure MsmSlots (g1 : G1Codec G) (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G)
    (σ : Store) : Prop where
  /-- The powers of `x1`. -/
  x1 : RepX1 p a.1.x1 σ
  /-- The buckets. -/
  buckets : ∀ j < p.protocol.selectors.length, σ (.mem "sel" j) = wd (a.2.1.buckets.getD j 0)
  /-- The points. -/
  coms : ComsAt g1 p vk a σ

variable {g1 : G1Codec G} {p : Plan} {vk : VerifyingKey (Fr r) G} {a : OpenArg G} {σ : Store}

/-- The region of an address of the schedule is not the frame. -/
theorem slot_ne_msm (S : OpeningSchedule) (ad : ℕ) : (S.slot ad).1 ≠ "msm" := by
  unfold OpeningSchedule.slot
  split <;> simp

/-- Writing the frame does not change the slots that are read. -/
theorem MsmSlots.keep (h : MsmSlots g1 p vk a σ) {τ : Store}
    (hτ : ∀ reg i, reg ≠ "msm" → τ (.mem reg i) = σ (.mem reg i)) : MsmSlots g1 p vk a τ := by
  have hp : ∀ {reg i Q}, reg ≠ "msm" → RepPt g1 reg i Q σ → RepPt g1 reg i Q τ :=
    fun hr hQ j hj => (hτ _ _ hr).trans (hQ j hj)
  exact ⟨fun i hi => (hτ _ _ (by simp)).trans (h.x1 i hi),
    fun j hj => (hτ _ _ (by simp)).trans (h.buckets j hj),
    ⟨fun S hS s hs ad had => hp (slot_ne_msm _ _) (h.coms.named S hS s hs ad had),
      fun j hj => hp (slot_ne_msm _ _) (h.coms.limbs j hj),
      fun c hc => hp (slot_ne_msm _ _) (h.coms.selectors c hc), hp (by simp) h.coms.fCom⟩⟩

end

end Midfall.Proofs.Algebra.Stages
