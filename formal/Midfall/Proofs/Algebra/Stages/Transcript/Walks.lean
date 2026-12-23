import Midfall.Proofs.Algebra.Stages.Transcript.Steps

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Walks: the small parts of the transcript

## Purpose
For each small part of the transcript section (`Midfall.Proofs.Algebra.Stages.TranscriptCode`): its
code does the step of the typed walk with the same name (`WalkStep`). A squeeze, a section of
points, the evaluations at `x`, one point, `x3` with its cut, the evaluations at `x3`, the closing
checks. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `squeeze_walk`, `points_walk`, `evals_walk`, `point_walk`, `x3_walk`, `qEvals_walk`: the parts,
  each for every count, 0 included, and every number of words in the buffer that it allows.
* `close_walk`: the closing checks pass at the end of the proof.
* `wd_mask`: the contract's 128-bit mask is the cut of the typed walk.

## Proof strategy
Each part is one step of `Transcript/Steps.lean`, with the walk variable declared in front of it
(`AtWalk.cons`) and, for the evaluations at `x`, dropped after it (`AtWalk.tail`).

## Assumptions
None. `TrCtx` is a hypothesis.

## Not covered
The parts that are inductions over a list of the plan: `Transcript/Head.lean` (the public inputs),
`Transcript/Phases.lean`, `Transcript/Lookups.lean`.

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean` (the code); template
`templates/partials/verifier/TranscriptProofParser.yul`; docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-- **A squeeze into a named challenge.** For every number `k`, constant `cn` and number of words
    `w`: the slot has the word of the challenge, and one word is in the buffer. -/
theorem squeeze_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) (cn : String) (k w : ℕ) :
    WalkStep g1 env tp (fun s => TrW 1 s ∨ DataW (tp.chIdx k) 1 s) (squeezeT H) w 1
      (fun c _ σ => σ (.mem .data (tp.chIdx k)) = wd c)
      (semL C env ω (squeezeCode tp cn k w)) := by
  intro s c s' V σ h hr
  obtain ⟨V', σ', hm, hd, hc⟩ := squeeze_step cx ω (pn cn (tp.chAt k)) (tp.chIdx k) h hr
  exact ⟨V', σ', (semL_single _ V σ).trans hm, ⟨hd.at_, hc⟩, hd.frame⟩

/-- **A section of points**: the multiplicities, the permutation products, the trash commitments,
    the quotient's limbs. `n = 0` is allowed. -/
theorem points_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) (wk cn : String) (base n w : ℕ)
    (hwk : wk ∈ ["lookup_m_walk", "perm_z_walk", "trashcan_walk", "quotient_walk"]) :
    WalkStep g1 env tp (fun k => TrW (w + 4 * n) k ∨ DataW (tp.dIx base) (4 * n) k)
      (timesT (pointT g1) n) w (w + 4 * n)
      (fun l _ σ => l.length = n ∧ PtsAt g1 (tp.dIx base) l σ)
      (semL C env ω (pointsCode tp wk cn base n w)) := by
  intro s l s' V σ h hr
  have h1 : wk ∉ ["buf_len", "proof_cptr", "end", "success", "r"] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwk
    rcases hwk with rfl | rfl | rfl | rfl <;> decide
  have h2 : wk ∉ ["buf_len", "proof_cptr", "success", "r"] := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hwk
    rcases hwk with rfl | rfl | rfl | rfl <;> decide
  obtain ⟨V', σ', hm, hd, hl, hp⟩ := g1Loop_step cx ω (tp.dIx base) h1
    (h.cons (BitVec.ofNat 256 base) h2) (by rw [look_cons, ite_eq_left rfl]; rfl) hr
  exact ⟨V', σ', (semL_cons_next _ rfl).trans ((semL_single _ _ σ).trans hm), ⟨hd.at_, hl, hp⟩,
    hd.frame⟩

omit [Group G] in
/-- Dropping a variable that is no cursor and no flag does not change a cut. The converse of
    `AtWalk.cons`, for the end of a block. -/
theorem AtWalk.tail {s : Sponge (Fr r) G} {w : ℕ} {V : Vars} {σ : Store} {x : String} {v : U256}
    (h : AtWalk g1 env tp s w ((x, v) :: V) σ)
    (hx : x ∉ ["buf_len", "proof_cptr", "success", "r"]) : AtWalk g1 env tp s w V σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  have hl : ∀ y, x ≠ y → look ((x, v) :: V) y = look V y := fun y hy => by
    rw [look_cons, ite_eq_right hy]
  exact ⟨⟨⟨(hl _ hx.2.2.1).symm.trans h.flags.1, (hl _ hx.2.2.2).symm.trans h.flags.2⟩,
    (hl _ hx.1).symm.trans h.buf, h.state⟩, h.fits, (hl _ hx.2.1).symm.trans h.cursor, h.unread⟩

/-- **The evaluations.** Each is copied to its place from `REVERSED_EVALS_MPTR` on. `numEvals = 0`
    is allowed. -/
theorem evals_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) :
    WalkStep g1 env tp
      (fun k => TrW (1 + tp.numEvals) k ∨ DataW (tp.dIx tp.reversedEvalsMptr) tp.numEvals k)
      (timesT scalarT tp.numEvals) 1 (1 + tp.numEvals)
      (fun l _ σ => l.length = tp.numEvals ∧ WordsAt (tp.dIx tp.reversedEvalsMptr) l σ)
      (semL C env ω (evalsCode tp)) := by
  intro s l s' V σ h hr
  obtain ⟨V', σ', hm, hd, hV, hl, hw, -⟩ := frLoop_step cx ω [] true (rg := .data) (by decide)
    (tp.dIx tp.reversedEvalsMptr) (h.cons (x := "eval_buf") (BitVec.ofNat 256 tp.reversedEvalsMptr)
      (by decide)) (fun _ => rfl) hr
  obtain ⟨⟨x, v⟩, V'', rfl⟩ : ∃ y W, V' = y :: W := by
    cases V' with
    | nil => simp at hV
    | cons y W => exact ⟨y, W, rfl⟩
  simp only [List.map_cons, List.cons.injEq] at hV
  obtain ⟨rfl, hV⟩ := hV
  have hlen : V''.length = V.length := by simpa using congrArg List.length hV
  refine ⟨V'', σ', ?_, ⟨hd.at_.tail (by decide), hl, fun k hk => hw rfl k (by omega)⟩,
    fun k hk => hd.frame k (by rintro (e | ⟨-, e⟩); · exact hk (.inl e)
                               · exact hk (.inr e))⟩
  refine (semL_single _ V σ).trans ?_
  change blockRes V (semL C env ω [_, _] V σ) = _
  rw [semL_cons_next _ (V' := ("eval_buf", BitVec.ofNat 256 tp.reversedEvalsMptr) :: V) rfl,
    semL_single]
  rw [hm]
  simp [blockRes, restoreV, hlen]

/-- **One point**, `f_com` or `pi`, copied to the address `a`. -/
theorem point_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) (cn : String) (a : ℕ) :
    WalkStep g1 env tp (fun k => TrW 5 k ∨ DataW (tp.dIx a) 4 k) (pointT g1) 1 5
      (fun Q _ σ => RepPt g1 .data (tp.dIx a) Q σ) (semL C env ω (pointCode tp cn a 1)) := by
  intro s P s' V σ h hr
  obtain ⟨V', σ', hm, hd, hp⟩ := g1Read_step cx ω [] [] (pn cn a) none (tp.dIx a) (by simp) h hr
  exact ⟨V', σ', hm, ⟨hd.at_, hp⟩, hd.frame⟩

/-- The contract's mask is the cut of the typed walk: the lowest 128 bits. -/
theorem wd_mask (a : Fr r) : wd a &&& BitVec.ofNat 256 mask128 = wd (cutX3 true a) := by
  apply eq_wd
  have h : a.val % 2 ^ 128 < r := Nat.lt_of_le_of_lt (Nat.mod_le _ _) (ZMod.val_lt a)
  rw [cutX3, ite_eq_left rfl, ZMod.val_natCast, Nat.mod_eq_of_lt h, BitVec.toNat_and,
    show (wd a).toNat = a.val from wd_toNat a, BitVec.toNat_ofNat,
    show mask128 % 2 ^ 256 = 2 ^ 128 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]

/-- **`x3` and its cut.** The slot has the word of the cut challenge; the buffer has the whole
    digest, so the next challenge does not depend on the cut. -/
theorem x3_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) :
    WalkStep g1 env tp (fun k => TrW 1 k ∨ DataW (tp.chIdx 8) 1 k) (squeezeT H) 5 1
      (fun c _ σ => σ (.mem .data (tp.chIdx 8)) = wd (cutX3 tp.truncatedChallenges c))
      (semL C env ω (x3Code tp)) := by
  intro s c s' V σ h hr
  obtain ⟨V', σ', hm, ⟨hw, hc⟩, hf⟩ := squeeze_walk cx ω "X3_MPTR" 8 5 s c s' V σ h hr
  unfold x3Code RunsTo
  rw [semL_append_next _ hm]
  cases tp.truncatedChallenges with
  | false => exact ⟨V', σ', rfl, ⟨hw, hc⟩, hf⟩
  | true =>
    refine ⟨V', σ'.set (.mem .data (tp.chIdx 8)) (σ' (.mem .data (tp.chIdx 8)) &&&
      BitVec.ofNat 256 mask128), rfl, ⟨⟨⟨hw.flags, hw.buf, ?_⟩, hw.fits, hw.cursor, hw.unread⟩,
      ?_⟩, fun k hk => ?_⟩
    · rw [← hw.state]
      exact wordsBytes_congr fun j _ => by simp [Store.set]
    · refine (ite_eq_left rfl).trans ?_
      rw [hc]
      exact wd_mask c
    · exact (ite_eq_right fun e : k = _ => hk (.inr ⟨0, by omega, e⟩)).trans (hf k hk)

/-- **The evaluations at `x3`.** They stay in the calldata; memory gets the position of the first.
    The position is counted from the end of the proof: what is unread afterwards, and the
    evaluations themselves. -/
theorem qEvals_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) :
    WalkStep g1 env tp
      (fun k => TrW (1 + tp.numPointSets) k ∨ DataW (tp.dIx tp.qEvalCptrMptr) 1 k)
      (timesT scalarT tp.numPointSets) 1 (1 + tp.numPointSets)
      (fun l s σ => l.length = tp.numPointSets ∧ QEvalsAt env tp
        (tp.numInstanceCptr - (encodeContractProof g1 s.rest).size - 32 * tp.numPointSets) l σ)
      (semL C env ω (qEvalsCode tp)) := by
  intro s l s' V σ h hr
  let σ₁ := σ.set (.mem .data (tp.dIx tp.qEvalCptrMptr)) (BitVec.ofNat 256 (nextCptr g1 tp s))
  have h1 : AtWalk g1 env tp s 1 V σ₁ := by
    refine ⟨⟨h.flags, h.buf, ?_⟩, h.fits, h.cursor, h.unread⟩
    rw [← h.state]
    exact wordsBytes_congr fun j _ => by simp [σ₁, Store.set]
  obtain ⟨V', σ', hm, hd, -, hl, -, hw, hn⟩ := frLoop_step cx ω [] false (rg := .evals) (by decide)
    0 h1 (fun e => absurd e (by decide)) hr
  have hs : (ACode.store (pn "Q_EVAL_CPTR_MPTR" tp.qEvalCptrMptr).toAExpr .data
      (tp.dIx tp.qEvalCptrMptr) (av "proof_cptr")).sem C env ω V σ = .next V σ₁ := by
    simp [ACode.sem, AExpr.eval, h.cursor, σ₁, nextCptr]
  have ho : tp.numInstanceCptr - (encodeContractProof g1 s'.rest).size - 32 * tp.numPointSets =
      nextCptr g1 tp s := by
    unfold nextCptr at hn ⊢; omega
  refine ⟨V', σ', (semL_cons_next _ hs).trans ((semL_single _ _ _).trans hm), ⟨hd.at_,
    hl, ?_, ?_⟩, fun k hk => ?_⟩
  · rw [ho, hd.frame _ (by rintro (⟨i, -, e⟩ | ⟨e, -⟩); · simp at e
                           · cases e)]
    simp [σ₁, Store.set]
  · rw [ho, hl]; exact hw
  · rw [hd.frame k (by rintro (e | ⟨e, -⟩); · exact hk (.inl e)
                       · cases e)]
    exact ite_eq_right fun e : k = _ => hk (.inr ⟨0, by omega, e⟩)

omit [Group G] in
/-- **The closing checks** pass when no message is left. Nothing changes. -/
theorem close_walk (ω : Oracle) (s : Sponge (Fr r) G) (w : ℕ) (V : Vars)
    (σ : Store) (h : AtWalk g1 env tp s w V σ) (hr : s.rest = []) :
    semL C env ω (closeCode tp) V σ = .next V σ := by
  have hc := h.cursor
  rw [hr] at hc
  have hc : look V "proof_cptr" = some (BitVec.ofNat 256 tp.numInstanceCptr) := hc
  simp [closeCode, closePC, toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval,
    Op1.eval, Op2.eval, hc, h.flags.1, YulSemantics.EVM.b2w]

end Midfall.Proofs.Algebra.Stages
