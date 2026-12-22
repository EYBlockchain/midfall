import Midfall.Proofs.Algebra.Stages.Opening.PairStore
import Midfall.Proofs.Algebra.Stages.Scope
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairStable: what the opening section keeps

## Purpose
The opening section is six sub-blocks in a row, and each reads values that an earlier one, or an
earlier section, left in memory. This file proves that no sub-block overwrites a value that is read
later. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `openingW_data`, `openingW_later`: **where the section writes in the region `data`**: only from
  word 38 after `THETA_MPTR` on, and before word 201 when the tables fit in their windows.
* `openingW_vk`, `openingW_sel`: it writes no word of the key and no selector bucket.
* `comRef_data`: where a commitment of the proof is: at word 220 after `THETA_MPTR` or later.
* `openingIn_stable`: the entry of the section survives the section.
* `opening_stable`: **no sub-block overwrites what a later sub-block reads.**
  `opening_stable_later`: **the section keeps the accumulator's points and the key.**

## Proof strategy
All statements are about slots, not about bytes: a slot is a region name and a number. Regions with
different names have no slot in common. Inside `data`, every place is the number of user challenges
plus a constant of the memory map (`openIx_word`), so every question is linear arithmetic. The words
written are between 38 and 201, the words read by a later part are below 38, or are 201 or more;
between the sub-blocks, the windows are disjoint because their contents fit (`OpenShape.wf`).

## Assumptions
`OpenShape p`, as a hypothesis (`openShape_of_plan`). `opening_stable_later` needs nothing.

## Not covered
Overlap in bytes between regions of different names: the certified check of the layout excludes it.

## References
`Midfall/Gen/MemoryMap.lean` (`ThetaSlot.word`, `Window.word`);
`src/lowering/layout/mod.rs:486-591`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Ir (Store Slot RegionName OpeningWord OpeningSet dataIx evalTab)
open Midfall.Gen (Plan ThetaSlot comRef)

/-! ### Names and numbers -/

/-- The name of a table of addresses starts with `ptr`, so it is not another region's name that
    starts with another letter. -/
theorem evalTab_ne (s : ℕ) (n : RegionName) (c : Char) (l : List Char) (hn : n.toList = c :: l)
    (hc : c ≠ 'p') : evalTab s ≠ n := by
  intro h
  have h1 : (evalTab s).toList = 'p' :: 't' :: 'r' :: (toString s).toList := by
    simp [evalTab]
    rfl
  rw [h, hn] at h1
  exact hc (List.cons.inj h1).1

/-! ### Where the section writes -/

/-- **The section writes in `data` only from word 38 after `THETA_MPTR` on.** No hypothesis on the
    plan: every window starts after word 38. -/
theorem openingW_data {p : Plan} {i : ℕ} (h : openingW p (.mem "data" i)) :
    p.layout.userChallenges + 38 ≤ i := by
  have tab : ∀ s, "data" ≠ evalTab s := fun s =>
    (evalTab_ne s "data" 'd' ['a', 't', 'a'] (by decide) (by decide)).symm
  simp only [openingW, rotationsW, x1PowersW, evalSetsW, evalSetW, fEvalW, finalMsmW,
    pairingInputsW, dataW_mem, regionW_mem, openIx_word, OpeningWord.entry] at h
  rcases h with h | h | ⟨s, S, -, h | h⟩ | h | h | h
  · omega
  · omega
  · omega
  · exact absurd h.2.1 (tab s)
  · rcases h with h | ⟨j, h⟩
    · injection h with _ h; omega
    · injection h with h _; exact absurd h (by decide)
  · rcases h with ⟨h, -⟩ | h | h
    · exact absurd h (by decide)
    · omega
    · omega
  · rcases h with ⟨h, -⟩ | h | h
    · exact absurd h (by decide)
    · omega
    · omega

/-- **The section writes in `data` only before word 201 after `THETA_MPTR`**, because the tables fit
    in their windows (`hs`). Word 201 is `Q_EVAL_CPTR_MPTR`; the evaluations and the commitments of
    the proof start at word 220. -/
theorem openingW_later {p : Plan} (hs : OpenShape p) {i : ℕ} (h : openingW p (.mem "data" i)) :
    i < p.layout.userChallenges + 201 := by
  obtain ⟨w1, w2, w3⟩ := hs.windows
  have tab : ∀ s, "data" ≠ evalTab s := fun s =>
    (evalTab_ne s "data" 'd' ['a', 't', 'a'] (by decide) (by decide)).symm
  simp only [openingW, rotationsW, x1PowersW, evalSetsW, evalSetW, fEvalW, finalMsmW,
    pairingInputsW, dataW_mem, regionW_mem, openIx_word, OpeningWord.entry] at h
  rcases h with h | h | ⟨s, S, hS, h | h⟩ | h | h | h
  · omega
  · omega
  · have := evalOff_add_le p.opening hS (List.getElem?_eq_some_iff.mp hS).1
    omega
  · exact absurd h.2.1 (tab s)
  · rcases h with h | ⟨j, h⟩
    · injection h with _ h; omega
    · injection h with h _; exact absurd h (by decide)
  · rcases h with ⟨h, -⟩ | h | h
    · exact absurd h (by decide)
    · omega
    · omega
  · rcases h with ⟨h, -⟩ | h | h
    · exact absurd h (by decide)
    · omega
    · omega

/-- **The section writes only regions of its own and `data`**: a region whose name is none of
    theirs, and does not start like a table's, is not written. Used for `vk` and `sel`. -/
theorem openingW_other {p : Plan} {n : RegionName} {i : ℕ} (c : Char) (l : List Char)
    (hn : n.toList = c :: l) (hc : c ≠ 'p')
    (h1 : n ≠ "data") (h2 : n ≠ "fr") (h3 : n ≠ "msm") : ¬ openingW p (.mem n i) := by
  have h4 : n ≠ "pcs" := by
    rintro rfl
    have h : "pcs".toList = 'p' :: ['c', 's'] := by decide
    exact hc (List.cons.inj (h.symm.trans hn)).1.symm
  have tab : ∀ s, n ≠ evalTab s := fun s => (evalTab_ne s n c l hn hc).symm
  intro h
  simp only [openingW, rotationsW, x1PowersW, evalSetsW, evalSetW, fEvalW, finalMsmW,
    pairingInputsW, dataW_mem, regionW_mem] at h
  rcases h with h | h | ⟨s, S, -, h | h⟩ | h | h | h
  · exact h1 h.1
  · exact h1 h.1
  · exact h1 h.1
  · exact tab s h.2.1
  · rcases h with h | ⟨j, h⟩
    · injection h with h _; exact h1 h
    · injection h with h _; exact h2 h
  · rcases h with h | h | h
    · exact h3 h.1
    · exact h1 h.1
    · exact h1 h.1
  · rcases h with h | h | h
    · exact h4 h.1
    · exact h1 h.1
    · exact h1 h.1

/-- The section writes no word of the key. -/
theorem openingW_vk (p : Plan) (i : ℕ) : ¬ openingW p (.mem "vk" i) :=
  openingW_other 'v' ['k'] (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The section writes no selector bucket. -/
theorem openingW_sel (p : Plan) (i : ℕ) : ¬ openingW p (.mem "sel" i) :=
  openingW_other 's' ['e', 'l'] (by decide) (by decide) (by decide) (by decide) (by decide)

/-! ### Where the commitments of the proof are -/

/-- **Where a commitment of the proof is**: at word 220 after `THETA_MPTR` or later, after the last
    window. The commitments of the key are not commitments of the proof. -/
theorem comRef_data (p : Plan) {c : CommitSlot} (hc : c ∈ p.protocol.commitments)
    {a : ℕ} (ha : comRef p.layout p.protocol (some c) = .point a) :
    p.layout.userChallenges + 220 ≤ datIx p a := by
  have hb : p.layout.commsBase ≤ a := by
    simp only [Midfall.Gen.ProtocolPlan.commitments, List.mem_append, List.mem_map] at hc
    have hk : (∃ i j, c = .advice i j) ∨ (∃ i j, c = .lookupM i j) ∨ (∃ i j, c = .permProduct i j) ∨
        (∃ i l j, c = .lookupHelper i l j) ∨ (∃ i j, c = .lookupAcc i j) ∨
          ∃ i j, c = .trash i j := by
      rcases hc with (((⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | h) | ⟨j, -, rfl⟩
      · exact .inl ⟨_, _, rfl⟩
      · exact .inr (.inl ⟨_, _, rfl⟩)
      · exact .inr (.inr (.inl ⟨_, _, rfl⟩))
      · obtain ⟨l, -, ⟨j, -, rfl⟩ | rfl⟩ := mem_lookupComs h
        · exact .inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))
        · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))
    -- each kind has its base after the advice commitments' base
    rcases hk with ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, l, j, rfl⟩ | ⟨i, j, rfl⟩ |
      ⟨i, j, rfl⟩
    all_goals
      simp only [comRef, Midfall.Ir.ComRef.point.injEq] at ha
      subst ha
    · exact Nat.le_add_right _ _
    all_goals
      simp only [Midfall.Gen.LayoutPlan.lookupMBase, Midfall.Gen.LayoutPlan.permZBase,
        Midfall.Gen.LayoutPlan.lookupHelperBase, Midfall.Gen.LayoutPlan.lookupZBase,
        Midfall.Gen.LayoutPlan.trashcanBase, Nat.add_assoc]
      exact Nat.le_add_right _ _
  have h0 : p.layout.commsBase = p.layout.challengeMptr + 32 * p.layout.userChallenges +
      32 * 220 + 32 * p.layout.numEvals := rfl
  show _ ≤ (a - p.layout.challengeMptr) / 32
  omega

/-- The limbs of the quotient's commitment are at word 220 or later too. -/
theorem limb_data (p : Plan) (i : ℕ) :
    p.layout.userChallenges + 220 ≤
      datIx p (p.layout.quotientLimbBase + Midfall.Gen.g1Bytes * i) := by
  have hb : p.layout.commsBase ≤ p.layout.quotientLimbBase := by
    simp only [Midfall.Gen.LayoutPlan.quotientLimbBase, Midfall.Gen.LayoutPlan.lookupMBase,
      Midfall.Gen.LayoutPlan.permZBase, Midfall.Gen.LayoutPlan.lookupHelperBase,
      Midfall.Gen.LayoutPlan.lookupZBase, Midfall.Gen.LayoutPlan.trashcanBase, Nat.add_assoc]
    exact Nat.le_add_right _ _
  have h0 : p.layout.commsBase = p.layout.challengeMptr + 32 * p.layout.userChallenges +
      32 * 220 + 32 * p.layout.numEvals := rfl
  show _ ≤ (_ - p.layout.challengeMptr) / 32
  omega

/-- The evaluations of the proof are at word 220 or later. -/
theorem evalPtr_data (p : Plan) (i : ℕ) :
    datIx p (p.evalPtr i) = p.layout.userChallenges + 220 + i := by
  show (p.addresses.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 + 32 * i -
    p.addresses.challengeMptr) / 32 = _
  omega

/-! ### What the section keeps -/

section Tasks
variable {G : Type} {g1 : G1Codec G}

/-- **The entry is kept**: a store that differs from an entry of the section only on words that the
    section writes is an entry of the section, for the same typed input. First part of
    `opening_stable`. -/
theorem openingIn_stable [One G] {env : ExecEnv} {p : Plan} (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G) (g : G) (a : OpenArg G) :
    Stable (openingW p) (RepOpenIn g1 env p vk g a) := by
  intro σ σ' hf h
  -- a word of `data` before word 38 or from word 201 on is unchanged
  have lo : ∀ i, i < p.layout.userChallenges + 38 → σ' (.mem "data" i) = σ (.mem "data" i) :=
    fun i hi => hf _ fun hw => by have := openingW_data hw; omega
  have hi : ∀ i, p.layout.userChallenges + 201 ≤ i → σ' (.mem "data" i) = σ (.mem "data" i) :=
    fun i hi => hf _ fun hw => by have := openingW_later hs hw; omega
  have sl : ∀ s : ThetaSlot, s.word < 38 →
      σ' (.mem "data" (slotIx p s)) = σ (.mem "data" (slotIx p s)) :=
    fun s h => lo _ (by rw [slotIx_word]; omega)
  have key : ∀ i, σ' (.mem "vk" i) = σ (.mem "vk" i) := fun i => hf _ (openingW_vk p i)
  have ptLo : ∀ (s : ThetaSlot) (Q : G), s.word + 4 ≤ 38 →
      RepPt g1 "data" (slotIx p s) Q σ → RepPt g1 "data" (slotIx p s) Q σ' :=
    fun s Q h hQ j hj => by rw [lo _ (by rw [slotIx_word]; omega), hQ j hj]
  have ptHi : ∀ i (Q : G), p.layout.userChallenges + 220 ≤ i →
      RepPt g1 "data" i Q σ → RepPt g1 "data" i Q σ' :=
    fun i Q h hQ j hj => by rw [hi _ (by omega), hQ j hj]
  have ptKey : ∀ i (Q : G), RepPt g1 "vk" i Q σ → RepPt g1 "vk" i Q σ' :=
    fun i Q hQ j hj => by rw [key, hQ j hj]
  have R := h.reads
  have K := h.key
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, h.qEvalsLength⟩
  · exact
      { coms := fun c hc a ha => ptHi _ _ (comRef_data p hc ha) (R.coms c hc a ha)
        limbs := fun i hi' => ptHi _ _ (limb_data p i) (R.limbs i hi')
        fCom := ptLo .fCom _ (by decide) R.fCom
        pi := ptLo .pi _ (by decide) R.pi
        evals := fun i hi' => by
          rw [hi _ (by rw [evalPtr_data]; omega)]; exact R.evals i hi'
        user := fun i hi' => by
          have : i < p.layout.userChallenges := hi'
          rw [lo i (by omega)]; exact R.user i hi'
        theta := (sl .theta (by decide)).trans R.theta
        beta := (sl .beta (by decide)).trans R.beta
        gamma := (sl .gamma (by decide)).trans R.gamma
        trash := (sl .trash (by decide)).trans R.trash
        y := (sl .y (by decide)).trans R.y
        x := (sl .x (by decide)).trans R.x
        x1 := (sl .x1 (by decide)).trans R.x1
        x2 := (sl .x2 (by decide)).trans R.x2
        x3 := (sl .x3 (by decide)).trans R.x3
        x4 := (sl .x4 (by decide)).trans R.x4
        qCptr := by
          have hq : datIx p (p.layout.window .qEvalCptr) = p.layout.userChallenges + 201 :=
            openIx_word p .qEvalCptr
          rw [hi _ (by omega)]; exact R.qCptr
        qEvals := R.qEvals }
  · exact
      { omega := (key _).trans K.omega
        omegaInv := (key _).trans K.omegaInv
        g1Base := ptKey _ _ K.g1Base
        fixed := fun i hi' => ptKey _ _ (K.fixed i hi')
        perm := fun i hi' => ptKey _ _ (K.perm i hi') }
  · exact (sl .quotientEval (by decide)).trans h.quotEval
  · exact fun j hj => (hf _ (openingW_sel p j)).trans (h.buckets j hj)
  · exact (sl .quotient (by decide)).trans h.split
  · rw [lo _ (by rw [slotIx_word]; exact Nat.add_lt_add_left (by decide : 33 + 1 < 38) _)]
    exact h.oneMinus

/-- A word of `data` that a set's sub-block does not write: one before the window of the batched
    evaluations. The tables of addresses are in other regions. -/
theorem evalSetsW_data {p : Plan} {i : ℕ} (h : evalSetsW p (.mem "data" i)) :
    p.layout.userChallenges + 145 ≤ i := by
  obtain ⟨s, S, -, h | h⟩ := h
  · simp only [regionW_mem, openIx_word, OpeningWord.entry] at h
    omega
  · have h1 := (regionW_mem _ _ _ _ _).mp h.2
    exact absurd h1.1.symm (evalTab_ne s "data" 'd' ['a', 't', 'a'] (by decide) (by decide))

/-- **What the section keeps while it runs.**

    Reading, one line for each part: no sub-block writes a word of the entry; sub-block 2 keeps the
    rotation points; sub-blocks 3 keep the points and the powers; sub-block 4 keeps the powers. So
    each value is still there when a later sub-block reads it.

    Inside `data` the named words and the windows are at fixed distances from `THETA_MPTR`
    (`OpeningWord.entry`), and the tables fit in their windows (`OpenShape.wf`,
    `PlanError.window`); the evaluations and the commitments start at word 220, after the last
    window. The other regions have other names. The bytes behind the names are the business of the
    certified check, not of this statement. -/
theorem opening_stable [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
    {env : ExecEnv} {p : Plan} (hs : OpenShape p)
    (vk : VerifyingKey (Fr r) G) (g : G) (a : OpenArg G) :
    Stable (openingW p) (RepOpenIn g1 env p vk g a) ∧
    Stable (x1PowersW p) (RepRots p vk a.1.x) ∧
    Stable (evalSetsW p) (fun σ => RepRots p vk a.1.x σ ∧ RepX1 p a.1.x1 σ) ∧
    Stable (fEvalW p) (RepX1 p a.1.x1) := by
  obtain ⟨w1, w2, -⟩ := hs.windows
  have iR := openIx_word p .rotPoints
  have iX := openIx_word p .x1Powers
  simp only [OpeningWord.entry] at iR iX
  refine ⟨openingIn_stable hs vk g a, ?_, ?_, ?_⟩
  · intro σ σ' hf h k hk
    rw [hf _ fun hw => ?_, h k hk]
    have := (dataW_mem p .x1Powers _ _ _).mp hw
    omega
  · intro σ σ' hf h
    refine ⟨fun k hk => ?_, fun i hi => ?_⟩
    · rw [hf _ fun hw => ?_, h.1 k hk]
      have := evalSetsW_data hw
      omega
    · rw [hf _ fun hw => ?_, h.2 i hi]
      have := evalSetsW_data hw
      omega
  · intro σ σ' hf h i hi
    rw [hf _ fun hw => ?_, h i hi]
    rcases hw with hw | ⟨j, hw⟩
    · injection hw with _ hw
      have iF := openIx_word p .fEval
      simp only [OpeningWord.entry] at iF
      omega
    · injection hw with hw _
      exact absurd hw (by decide)

/-- **What the section keeps for later sections.** The accumulator's two points and the words of the
    key are read by the batching and by the pairing. Used by `chainFrames`
    (`Stages/Glue/ChainFrames.lean`).

    `ACC_LHS_MPTR`, `ACC_RHS_MPTR` are the words 18 to 25 after `THETA_MPTR`; the section writes no
    word before 38, and nothing in `vk`. No hypothesis on the plan: all windows are after word
    25. -/
theorem opening_stable_later (p : Plan) (A : Option (G × G)) :
    Stable (openingW p) (RepAcc g1 p A) ∧
    ∀ R : Store → Prop, (∀ σ σ' : Store, (∀ j, σ' (.mem "vk" j) = σ (.mem "vk" j)) → R σ → R σ') →
      Stable (openingW p) R := by
  refine ⟨?_, fun R hR σ σ' hf h => hR σ σ' (fun j => hf _ (openingW_vk p j)) h⟩
  intro σ σ' hf h
  cases A with
  | none => trivial
  | some A =>
      obtain ⟨L, R⟩ := A
      have iL := slotIx_word p .accLhs
      have iR := slotIx_word p .accRhs
      simp only [ThetaSlot.word] at iL iR
      exact ⟨h.1.frame hf fun j hj hw => by have := openingW_data hw; omega,
        h.2.frame hf fun j hj hw => by have := openingW_data hw; omega⟩

end Tasks

end Midfall.Proofs.Algebra.Stages
