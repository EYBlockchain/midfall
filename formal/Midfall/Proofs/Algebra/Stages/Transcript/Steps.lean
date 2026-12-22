import Midfall.Proofs.Algebra.Stages.Transcript.Reads

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Steps: the four steps of the walk

## Purpose
Every part of the transcript section is made of four pieces of code: the loop over points, the read
of one point, the loop over scalars, the squeeze. This file says what each does from one cut of the
walk (`AtWalk`) to the next: if the typed step has a result, the code ends normally, the buffer
holds the new sponge, the cursor points to what is left, and the points, words or challenge are
where the code put them. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `Done g1 env tp W s' w' V σ V' σ'`: **what every step has in common**: the cut reached, the
  variables still bound, the slots changed.

## Main statements
* `g1Loop_step`: the loop over points.
* `g1Read_step`: one point.
* `frLoop_step`: the loop over scalars, with or without copies.
* `squeeze_step`: the squeeze.

## Proof strategy
Each is the meaning of its code (`Transcript/Calls.lean`) and `AtWalk.next`
(`Transcript/Reads.lean`). The range checks hold by `g1Ok_of_toEip` for points and because
`wd a < r` for scalars: no step rejects.

## Assumptions
None. `TrCtx`, the context of the section, is a hypothesis.

## Not covered
What the code does where the typed step has no result: `Stages/Garbage/Parse.lean`.

## References
`Midfall/Ir/Blocks/Transcript/Reads.lean` (the code); docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-- **One step of the walk, done**: from the variables `V` and the store `σ`, the code reached the
    cut of `s'` with `w'` words in the buffer; every variable is still bound; and only slots of `W`
    have changed. -/
structure Done (g1 : G1Codec G) (env : ExecEnv) (tp : TranscriptPlan) (W : Slot → Prop)
    (s' : Sponge (Fr r) G) (w' : ℕ) (V : Vars) (σ : Store) (V' : Vars) (σ' : Store) : Prop where
  /-- The cut reached. -/
  at_ : AtWalk g1 env tp s' w' V' σ'
  /-- The variables. -/
  keeps : StaysBound V V'
  /-- The slots. -/
  frame : ∀ k, ¬ W k → σ' k = σ k

omit [Group G] in
/-- Two steps in a row. Used by the inductions over the phases and the lookups. -/
theorem Done.trans {W W' W'' : Slot → Prop} {s' s'' : Sponge (Fr r) G} {w' w'' : ℕ}
    {V V' V'' : Vars} {σ σ' σ'' : Store} (h : Done g1 env tp W s' w' V σ V' σ')
    (h' : Done g1 env tp W' s'' w'' V' σ' V'' σ'') (hW : ∀ k, W k ∨ W' k → W'' k) :
    Done g1 env tp W'' s'' w'' V σ V'' σ'' :=
  ⟨h'.at_, h.keeps.trans h'.keeps, fun k hk =>
    (h'.frame k fun e => hk (hW k (.inr e))).trans (h.frame k fun e => hk (hW k (.inl e)))⟩

/-- The word of a field element is below the modulus. -/
theorem wd_ult (a : Fr r) : (wd a).ult rW = true := by
  rw [BitVec.ult, show (wd a).toNat = a.val from wd_toNat a, show rW.toNat = r by decide]
  exact decide_eq_true (ZMod.val_lt a)

/-- The calldata positions of a read are inside the proof, so they do not overflow. -/
theorem TrCtx.cptr (cx : TrCtx g1 H C env tp) {s s' : Sponge (Fr r) G} {w : ℕ} {V : Vars}
    {σ : Store} {ms : List (Msg (Fr r) G)} (h : AtWalk g1 env tp s w V σ) (ht : Took g1 ms s s') :
    nextCptr g1 tp s + (encodeContractProof g1 ms).size < 2 ^ 256 := by
  obtain ⟨-, t2, t3, -⟩ := h.took ht
  have := cx.fits
  have := cx.order
  omega

/-- The words of `n` points, copied from the calldata, are the points in memory. -/
theorem ptsAt_of (hc : G1CodecLaws g1) {cd : List UInt8} {l : List G} {q i : ℕ} {σ : Store}
    (h : (cd.drop q).take (32 * (4 * l.length)) =
      (encodeContractProof g1 (l.map (Msg.g1 (Fr := Fr r)))).data.toList)
    (hw : ∀ j < 4 * l.length, σ (.mem "data" (i + j)) = wordFrom cd (q + 32 * j)) :
    PtsAt g1 i l σ := by
  intro k hk j hj
  rw [show i + 4 * k + j = i + (4 * k + j) by omega, hw _ (by omega), ptWord,
    ← points_at hc l q h k hk, ← wordFrom_slice _ _ _ _ (by omega)]
  congr 1
  omega

/-- **The loop over `n` points, from cut to cut.** Every point passes the range checks, because it
    is one of the encoding; the points are in memory from word `a0` of `data` on. -/
theorem g1Loop_step (cx : TrCtx g1 H C env tp) (ω : Oracle) {s s' : Sponge (Fr r) G} {w : ℕ}
    {V : Vars} {σ : Store} {n : ℕ} {l : List G} (a0 : ℕ) {wk : String}
    (hwk : wk ∉ ["buf_len", "proof_cptr", "end", "success", "r"])
    (h : AtWalk g1 env tp s w V σ) (ha : (look V wk).isSome)
    (hr : (timesT (pointT g1) n).run s = some (l, s')) :
    ∃ V' σ', (g1LoopP wk "data" n w a0).sem C env ω V σ = .next V' σ' ∧
      Done g1 env tp (fun k => TrW (w + 4 * n) k ∨ DataW a0 (4 * n) k) s' (w + 4 * n) V σ V' σ' ∧
      l.length = n ∧ PtsAt g1 a0 l σ' := by
  obtain ⟨hl, ht⟩ := timesT_took (fun _ _ _ => pointT_took) n hr
  obtain ⟨aw, ha⟩ := Option.isSome_iff_exists.mp ha
  have hm := size_points cx.codec l
  have hcp := cx.cptr h ht
  obtain ⟨t1, -⟩ := h.took ht
  rw [hm] at t1 hcp
  have hok : ∀ j < n, g1Ok env.calldata (nextCptr g1 tp s + 128 * j) := fun j hj =>
    g1Ok_of_toEip cx.codec _ _ _ (points_at cx.codec l _ t1 j (by omega))
  subst hl
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hwk
  have hsem := g1Loop_sem C env ω V σ _ aw wk "data" l.length (nextCptr g1 tp s) w a0 cx.helpers.g1
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hwk.1, hwk.2.1, hwk.2.2.1⟩) h.buf h.cursor ha (by omega)
  rw [ite_eq_left hok, loopStore_eq _ _ (by decide)] at hsem
  obtain ⟨c1, c2, c3⟩ := cdStore_at env.calldata σ (rg := "data") (by decide) (nextCptr g1 tp s) w
    a0 (4 * l.length)
  have hb := mem_of_look h.buf
  have hp := mem_of_look h.cursor
  refine ⟨_, _, hsem, ⟨h.next ht hm ⟨?_, ?_⟩ ?_ ?_ (fun j hj => c3 _ ?_ ?_) c1, ?_, fun k hk =>
    c3 k ?_ ?_⟩, rfl, ptsAt_of cx.codec t1 c2⟩
  · rw [loopVars, look_vset_ne _ _ _ _ (by decide), look_vset_ne _ _ _ _ hwk.2.2.2.1,
      look_vset_ne _ _ _ _ (by decide)]
    exact h.flags.1
  · rw [loopVars, look_vset_ne _ _ _ _ (by decide), look_vset_ne _ _ _ _ hwk.2.2.2.2,
      look_vset_ne _ _ _ _ (by decide)]
    exact h.flags.2
  · rw [loopVars, look_vset_ne _ _ _ _ (by decide), look_vset_ne _ _ _ _ hwk.1,
      look_vset_same _ _ _ hb, BitVec.ofNat_add_ofNat]
    congr 2
    omega
  · rw [loopVars, look_vset_same _ _ _ (by simp [vset_names, hp])]
    congr 2
    omega
  · rintro ⟨i, hi, e⟩
    simp only [Slot.mem.injEq] at e
    omega
  · rintro ⟨i, hi, e⟩
    simp at e
  · exact ((StaysBound.vset _ _ _).trans (StaysBound.vset _ _ _)).trans (StaysBound.vset _ _ _)
  · rintro ⟨i, hi, e⟩
    exact hk (.inl ⟨_, by omega, e⟩)
  · exact fun e => hk (.inr e)

/-- **The read of one point, from cut to cut**, with or without a walk. -/
theorem g1Read_step (cx : TrCtx g1 H C env tp) (ω : Oracle) {s s' : Sponge (Fr r) G} {w : ℕ}
    {V : Vars} {σ : Store} {P : G} (pre note : List Trivia) (dst : PExpr) (wk : Option String)
    (a0 : ℕ) (hwk : ∀ x ∈ wk, x ∉ ["buf_len", "proof_cptr", "success", "r"])
    (h : AtWalk g1 env tp s w V σ) (hr : (pointT g1).run s = some (P, s')) :
    ∃ V' σ', semL C env ω (toACodeL (g1ReadPC pre note dst wk "data" w a0)) V σ = .next V' σ' ∧
      Done g1 env tp (fun k => TrW (w + 4) k ∨ DataW a0 4 k) s' (w + 4) V σ V' σ' ∧
      RepPt g1 "data" a0 P σ' := by
  have ht := pointT_took hr
  have hm := size_points cx.codec [P]
  have hcp := cx.cptr h ht
  obtain ⟨t1, -⟩ := h.took ht
  have hm : (encodeContractProof g1 [Msg.g1 (Fr := Fr r) P]).size = 32 * 4 := hm
  rw [hm] at t1 hcp
  have hok := g1Ok_of_toEip cx.codec P env.calldata (nextCptr g1 tp s)
    (by simpa using points_at cx.codec [P] (nextCptr g1 tp s) t1 0 (by simp))
  have hwk' : ∀ x ∈ wk, (x ≠ "buf_len" ∧ x ≠ "proof_cptr") ∧ x ≠ "success" ∧ x ≠ "r" := by
    intro x hx
    have := hwk x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  obtain ⟨V', hsem, hb, hp, -, hv, hk⟩ := g1Read_sem C env ω V σ _ pre note dst wk "data"
    (nextCptr g1 tp s) w a0 cx.helpers.g1 h.buf h.cursor (fun x hx => (hwk' x hx).1) (by omega) hok
  obtain ⟨c1, c2, c3⟩ := cdStore_at env.calldata σ (rg := "data") (by decide) (nextCptr g1 tp s) w
    a0 4
  refine ⟨_, _, hsem, ⟨h.next ht hm ⟨?_, ?_⟩ ?_ hp (fun j hj => c3 _ ?_ ?_) c1, hk, fun k hk =>
    c3 k ?_ ?_⟩, ?_⟩
  · exact (hv _ (by decide) (by decide) fun hx => (hwk' _ hx).2.1 rfl).trans h.flags.1
  · exact (hv _ (by decide) (by decide) fun hx => (hwk' _ hx).2.2 rfl).trans h.flags.2
  · rw [hb, show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.ofNat_add_ofNat]
    congr 2
  · rintro ⟨i, hi, e⟩
    simp only [Slot.mem.injEq] at e
    omega
  · rintro ⟨i, hi, e⟩
    simp at e
  · rintro ⟨i, hi, e⟩
    exact hk (.inl ⟨_, by omega, e⟩)
  · exact fun e => hk (.inr e)
  · simpa using ptsAt_of (l := [P]) cx.codec t1 c2 0 (by simp)

/-- **The loop over `n` scalars, from cut to cut.** Each is below `r`, because it is the word of a
    field element. The words are in the calldata from the cursor on and, with copies, in memory from
    word `e0` of `rg` on. -/
theorem frLoop_step (cx : TrCtx g1 H C env tp) (ω : Oracle) {s s' : Sponge (Fr r) G} {w : ℕ}
    {V : Vars} {σ : Store} {n : ℕ} {l : List (Fr r)} (chk : List Trivia) (spill : Bool)
    {rg : RegionName} (hrg : rg ≠ "tr") (e0 : ℕ)
    (h : AtWalk g1 env tp s w V σ) (he : spill = true → (look V "eval_buf").isSome)
    (hr : ((timesT scalarT n : SpongeM (Fr r) G (List (Fr r)))).run s = some (l, s')) :
    ∃ V' σ', (frLoopPC chk spill n w e0 rg).toACode.sem C env ω V σ = .next V' σ' ∧
      Done g1 env tp (fun k => TrW (w + n) k ∨ (spill = true ∧ ∃ j < n, k = .mem rg (e0 + j))) s'
        (w + n) V σ V' σ' ∧ V'.map Prod.fst = V.map Prod.fst ∧ l.length = n ∧
      (spill = true → ∀ k < n, σ' (.mem rg (e0 + k)) = wd (l.getD k 0)) ∧
      (∀ k < n, wordFrom env.calldata (nextCptr g1 tp s + 32 * k) = wd (l.getD k 0)) ∧
      nextCptr g1 tp s' = nextCptr g1 tp s + 32 * n := by
  obtain ⟨hl, ht⟩ := timesT_took (g1 := g1) (fun _ _ _ => scalarT_took) n hr
  obtain ⟨ew, he⟩ : ∃ ew, spill = true → look V "eval_buf" = some ew := by
    cases spill
    · exact ⟨0, fun h => absurd h (by decide)⟩
    · obtain ⟨ew, h⟩ := Option.isSome_iff_exists.mp (he rfl)
      exact ⟨ew, fun _ => h⟩
  have hm := size_scalars (g1 := g1) l
  have hcp := cx.cptr h ht
  obtain ⟨t1, t2, -⟩ := h.took ht
  rw [hm] at t1 t2 hcp
  have hcd := scalars_at l _ t1
  subst hl
  have hok : ∀ j < l.length, (wordFrom env.calldata (nextCptr g1 tp s + 32 * j)).ult rW :=
    fun j hj => by rw [hcd j hj]; exact wd_ult _
  have hsem := frLoop_sem C env ω V σ _ ew chk spill rg l.length (nextCptr g1 tp s) w e0
    cx.helpers.word h.flags.2 h.buf h.cursor he (by omega)
  rw [ite_eq_left hok] at hsem
  obtain ⟨c1, c2, c3⟩ := frStore_at spill env.calldata σ hrg (nextCptr g1 tp s) w e0 l.length
  have hb := mem_of_look h.buf
  have hp := mem_of_look h.cursor
  have hf : ∀ x v, x ≠ "eval_buf" →
      look (if spill then vset V "eval_buf" v else V) x = look V x := by
    intro x v hx
    cases spill
    · rfl
    · exact look_vset_ne _ _ _ _ (Ne.symm hx)
  refine ⟨_, _, hsem, ⟨h.next ht hm ⟨?_, ?_⟩ ?_ ?_ (fun j hj => c3 _ ?_ ?_) c1, ?_, fun k hk =>
    c3 k ?_ ?_⟩, ?_, rfl, fun hs k hk => (c2 hs k hk).trans (hcd k hk), hcd, t2⟩
  · rw [frVars, look_vset_ne _ _ _ _ (by decide), look_vset_ne _ _ _ _ (by decide),
      hf _ _ (by decide)]
    exact h.flags.1
  · rw [frVars, look_vset_ne _ _ _ _ (by decide), look_vset_ne _ _ _ _ (by decide),
      hf _ _ (by decide)]
    exact h.flags.2
  · rw [frVars, look_vset_ne _ _ _ _ (by decide), look_vset_same _ _ _ (by
      cases spill <;> simp [vset_names, hb]), BitVec.ofNat_add_ofNat]
    congr 2
    omega
  · rw [frVars, look_vset_same _ _ _ (by cases spill <;> simp [vset_names, hp])]
  · rintro ⟨i, hi, e⟩
    simp only [Slot.mem.injEq] at e
    omega
  · rintro - ⟨i, hi, e⟩
    simp only [Slot.mem.injEq] at e
    exact hrg e.1.symm
  · unfold frVars
    cases spill
    · exact (StaysBound.vset _ _ _).trans (StaysBound.vset _ _ _)
    · exact ((StaysBound.vset _ _ _).trans (StaysBound.vset _ _ _)).trans (StaysBound.vset _ _ _)
  · rintro ⟨i, hi, e⟩
    exact hk (.inl ⟨_, by omega, e⟩)
  · exact fun hs e => hk (.inr ⟨hs, e⟩)
  · unfold frVars
    cases spill <;> simp [vset_names]

/-- **The squeeze, from cut to cut**: the slot `data[ic]` has the word of the challenge, and the
    buffer has the digest. For every form of the address, `ic` being its word. -/
theorem squeeze_step (cx : TrCtx g1 H C env tp) (ω : Oracle) {s s' : Sponge (Fr r) G} {w : ℕ}
    {V : Vars} {σ : Store} {c : Fr r} (a : PExpr) (ic : ℕ)
    (h : AtWalk g1 env tp s w V σ) (hr : (squeezeT H).run s = some (c, s')) :
    ∃ V' σ', (sqCallPC a tp.transcriptMptr w ic "data").toACode.sem C env ω V σ = .next V' σ' ∧
      Done g1 env tp (fun k => TrW 1 k ∨ DataW ic 1 k) s' 1 V σ V' σ' ∧
      σ' (.mem "data" ic) = wd c := by
  cases hr
  have hq : sqHash env σ w = H s.state := by rw [sqHash, h.state, cx.keccak]
  have hb := mem_of_look h.buf
  refine ⟨_, _, squeezeAt_sem C env ω V σ a tp.transcriptMptr w ic "data" cx.helpers.squeeze,
    ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, h.fits, ?_, h.unread⟩, StaysBound.vset _ _ _, fun k hk => ?_⟩, ?_⟩
  · rw [look_vset_ne _ _ _ _ (by decide)]; exact h.flags.1
  · rw [look_vset_ne _ _ _ _ (by decide)]; exact h.flags.2
  · rw [look_vset_same _ _ _ hb, show (32#256 : U256) = BitVec.ofNat 256 32 from rfl,
      BitVec.ofNat_add_ofNat]
  · simp only [wordsBytes, Store.set]
    simp [hq, wordBytes_word]
  · rw [look_vset_ne _ _ _ _ (by decide)]; exact h.cursor
  · rw [Store.set, Store.set]
    rw [ite_eq_right fun e : k = .mem "data" ic => hk (.inr ⟨0, by omega, e⟩),
      ite_eq_right fun e => hk (.inl ⟨0, by omega, e⟩)]
  · rw [Store.set, ite_eq_left rfl, hq]
    apply BitVec.eq_of_toNat_eq
    rw [show (wd (frOfDigest (H s.state))).toNat = (frOfDigest (p := r) (H s.state)).val from
      wd_toNat _, frOfDigest, ZMod.val_natCast, BitVec.toNat_umod, show rW.toNat = r by decide]

end Midfall.Proofs.Algebra.Stages
