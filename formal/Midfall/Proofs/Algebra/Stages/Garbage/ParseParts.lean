import Midfall.Proofs.Algebra.Stages.Garbage.Parse
import Midfall.Proofs.Algebra.Stages.Transcript.Head
import Midfall.Proofs.Algebra.Stages.Transcript.Shape

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.ParseParts: the parts of the transcript, if they go on

## Purpose
`Parse.lean` has the statement and its proof for one loop, one read, one squeeze. This file has the
larger parts: the public inputs, the user phases, a section of points, the lookups, the evaluations.
Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `LookupsCopied`: the points of the lookups in memory. In the calldata each lookup's running sum
  comes behind its helpers; in memory all helpers are together, and all running sums.

## Main statements
* `parse_head`: if the public data goes on, every public input is below `r`, and `proof_cptr` is at
  the first byte of the proof.
* `parses_points`, `parses_phases`, `parses_lookups`, `parses_evals`: these parts.

## Proof strategy
The user phases and the lookups are recursive in the plan's lists; the proofs are inductions with
`Parses.append`. The public inputs are different from the proof: a wrong one does not stop the loop,
it sets `success` to 0, and the test behind the loop rejects. So the loop has a normal end from
every calldata, and `success` not 0 at its end says that all inputs were below `r`.

## Assumptions
The helper functions of the main block (`TranscriptHelpers`).

## Not covered
The section as a whole: `TranscriptWords.lean`.

## References
`Midfall/Ir/Blocks/Transcript/{Absorb,Segment}.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Ir Midfall.Proofs.Algebra

variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {tp : TranscriptPlan}

/-! ### Sections of points -/

/-- **A section of `n` points**, or no code when there are none. -/
theorem parses_points (hF : TranscriptHelpers C tp.transcriptMptr) {wk : String} (cn : String)
    (hwk : wk ∉ ["buf_len", "proof_cptr", "end", "r"]) (base n w : ℕ) :
    Parses C env ω [] (pointsCode tp wk cn base n w) (128 * n)
      (fun o σ => CdCopied env (tp.dIx base) o (4 * n) σ)
      fun q => q < tp.dIx base ∨ tp.dIx base + 4 * n ≤ q :=
  (parses_g1Loop hF (X := [wk]) (by simp) hwk n w (tp.dIx base)).declare (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hwk ⊢
    exact ⟨hwk.2.2.2, hwk.1, hwk.2.1⟩)

/-- The same for a section that the template leaves out when it is empty. -/
theorem parses_points' (hF : TranscriptHelpers C tp.transcriptMptr) {wk : String} (cn : String)
    (hwk : wk ∉ ["buf_len", "proof_cptr", "end", "r"]) (base n w : ℕ) :
    Parses C env ω [] (if n = 0 then [] else pointsCode tp wk cn base n w) (128 * n)
      (fun o σ => CdCopied env (tp.dIx base) o (4 * n) σ)
      fun q => q < tp.dIx base ∨ tp.dIx base + 4 * n ≤ q := by
  split
  · rename_i h
    subst h
    exact Parses.nil.mono rfl (fun o σ _ j hj => absurd hj (by omega)) fun _ _ => trivial
  · exact parses_points hF cn hwk base n w

/-! ### The user phases -/

/-- **The user phases**: all advice commitments, in one piece from word `a` on. The challenges have
    slots below `c`, which is in front of the commitments. -/
theorem parses_phases (hF : TranscriptHelpers C tp.transcriptMptr) (c : ℕ) :
    ∀ (us : List UserPhase) (k tw a : ℕ),
      (∀ u ∈ us, u.challengeOffset + u.numChallenges ≤ c) → c ≤ a →
      Parses C env ω ["advice_walk"] (toACodeL (phasesPC tp k tw a us))
        (128 * (us.map UserPhase.adviceCount).sum)
        (fun o σ => CdCopied env a o (4 * (us.map UserPhase.adviceCount).sum) σ)
        fun q => c ≤ q ∧ (q < a ∨ a + 4 * (us.map UserPhase.adviceCount).sum ≤ q)
  | [], _, _, _, _, _ =>
      Parses.nil.mono rfl (fun o σ _ j hj => absurd hj (by simp)) fun _ _ => trivial
  | u :: us, k, tw, a, hu, hc => by
      -- the advice loop, the squeezes, the other phases
      have h1 : Parses C env ω ["advice_walk"] _ _ _ _ :=
        parses_g1Loop hF (wk := "advice_walk") (by simp) (by decide) u.adviceCount tw a
      have h2 : Parses C env ω ["advice_walk"] (toACodeL ((List.range u.numChallenges).map fun j =>
          userSqPC tp j (u.challengeOffset + j) (if j = 0 then tw + 4 * u.adviceCount else 1))) 0
          (fun _ _ => True) fun q => c ≤ q := by
        refine Parses.map _ fun j hj => ?_
        have hj := List.mem_range.1 hj
        have := hu u (by simp)
        exact (parses_squeeze hF _ _ _).mono rfl (fun _ _ h => h) fun q hq => by omega
      have h3 := parses_phases hF c us (k + 1) (if u.numChallenges = 0 then tw + 4 * u.adviceCount
        else 1) (a + 4 * u.adviceCount) (fun v hv => hu v (List.mem_cons_of_mem _ hv)) (by omega)
      have e : toACodeL (phasesPC tp k tw a (u :: us)) = [g1LoopP "advice_walk" "data"
          u.adviceCount tw a] ++ (toACodeL ((List.range u.numChallenges).map fun j =>
          userSqPC tp j (u.challengeOffset + j) (if j = 0 then tw + 4 * u.adviceCount else 1)) ++
          toACodeL (phasesPC tp (k + 1) (if u.numChallenges = 0 then tw + 4 * u.adviceCount
            else 1) (a + 4 * u.adviceCount) us)) := by
        rw [phasesPC, List.cons_append, ← toACodeL_append]
        rfl
      rw [e, List.map_cons, List.sum_cons]
      refine (h1.append (h2.append h3 fun _ _ _ _ h => h) fun o σ σ' hk hP =>
        hP.keep fun j hj => hk _ (by omega)).mono (by omega) (fun o σ h => ?_)
        fun q hq => by omega
      have h' := h.2.2
      rw [Nat.add_zero, show o + 128 * u.adviceCount = o + 32 * (4 * u.adviceCount) by omega] at h'
      rw [Nat.mul_add]
      exact h.1.append h'

/-! ### The lookups -/

/-- **The points of the lookups are in memory**, where the calldata has them from byte `o` on. `ns`
    are the numbers of helpers. The helpers of all lookups are together, from word `h` on, and the
    running sums from word `z` on. -/
def LookupsCopied (env : ExecEnv) (h z o : ℕ) (ns : List ℕ) (σ : Store) : Prop :=
  ∀ i < ns.length,
    CdCopied env (h + 4 * (ns.take i).sum) (o + 128 * ((ns.take i).sum + i)) (4 * ns.getD i 0) σ ∧
    CdCopied env (z + 4 * i) (o + 128 * ((ns.take (i + 1)).sum + i)) 4 σ

/-- The lookups' points stay when their slots stay. -/
theorem LookupsCopied.keep {h z o : ℕ} {ns : List ℕ} {σ σ' : Store}
    (hl : LookupsCopied env h z o ns σ)
    (h1 : ∀ j < 4 * ns.sum, σ' (.mem "data" (h + j)) = σ (.mem "data" (h + j)))
    (h2 : ∀ j < 4 * ns.length, σ' (.mem "data" (z + j)) = σ (.mem "data" (z + j))) :
    LookupsCopied env h z o ns σ' := by
  intro i hi
  have hs := take_sum_le ns i hi
  refine ⟨(hl i hi).1.keep fun j hj => ?_, (hl i hi).2.keep fun j hj => ?_⟩
  · rw [Nat.add_assoc]; exact h1 _ (by omega)
  · rw [Nat.add_assoc]; exact h2 _ (by omega)

/-- **The lookups**: for each its helpers and its running sum. -/
theorem parses_lookups (hF : TranscriptHelpers C tp.transcriptMptr) :
    ∀ (ns : List ℕ) (i tw h z : ℕ), h + 4 * ns.sum ≤ z →
      Parses C env ω ["lookup_helper_walk", "lookup_z_walk"] (toACodeL (lookupsPC i tw h z ns))
        (128 * (ns.sum + ns.length)) (fun o σ => LookupsCopied env h z o ns σ)
        fun q => q < h ∨ (h + 4 * ns.sum ≤ q ∧ q < z) ∨ z + 4 * ns.length ≤ q
  | [], _, _, _, _, _ =>
      Parses.nil.mono rfl (fun o σ _ i hi => absurd hi (by simp)) fun _ _ => trivial
  | n :: ns, i, tw, h, z, hz => by
      simp only [List.sum_cons, List.length_cons] at hz ⊢
      have h1 : Parses C env ω ["lookup_helper_walk", "lookup_z_walk"] _ _ _ _ :=
        parses_g1Loop hF (wk := "lookup_helper_walk") (by simp) (by decide) n tw h
      have h2 : Parses C env ω ["lookup_helper_walk", "lookup_z_walk"] _ _ _ _ :=
        parses_g1Read hF [c' s!"Accumulator commitment for lookup {i}. This is",
          c' "always one G1 when the lookup section is present."] [] (pv "lookup_z_walk")
          (some "lookup_z_walk") (by simp) (tw + 4 * n) z
      have h3 := parses_lookups hF ns (i + 1) (tw + 4 * n + 4) (h + 4 * n) (z + 4) (by omega)
      have e : toACodeL (lookupsPC i tw h z (n :: ns)) =
          [g1LoopP "lookup_helper_walk" "data" n tw h] ++ (toACodeL (g1ReadPC
            [c' s!"Accumulator commitment for lookup {i}. This is",
              c' "always one G1 when the lookup section is present."] [] (pv "lookup_z_walk")
            (some "lookup_z_walk") "data" (tw + 4 * n) z) ++
          toACodeL (lookupsPC (i + 1) (tw + 4 * n + 4) (h + 4 * n) (z + 4) ns)) := by
        rw [lookupsPC, List.cons_append, ← toACodeL_append]
        rfl
      rw [e]
      refine (h1.append (h2.append h3 fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega))
        fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega)).mono (by omega)
        (fun o σ hP => ?_) fun q hq => by omega
      obtain ⟨p1, p2, p3⟩ := hP
      intro j hj
      match j with
      | 0 => simpa using ⟨p1, p2⟩
      | j + 1 =>
          obtain ⟨q1, q2⟩ := p3 j (by simpa using hj)
          simp only [List.take_succ_cons, List.sum_cons, List.getD_cons_succ] at q1 q2 ⊢
          constructor
          · convert q1 using 1 <;> omega
          · convert q2 using 1 <;> omega

/-- The lookups' part of the section, or no code when there is no lookup. -/
theorem parses_lookupsCode (hF : TranscriptHelpers C tp.transcriptMptr)
    (hz : tp.dIx tp.lookupHelperBase + 4 * tp.lookupHelpers.sum ≤ tp.dIx tp.lookupZBase) :
    Parses C env ω [] (if tp.numLookups = 0 then [] else lookupsCode tp)
      (128 * (tp.lookupHelpers.sum + tp.lookupHelpers.length))
      (fun o σ => LookupsCopied env (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase) o
        tp.lookupHelpers σ)
      fun q => q < tp.dIx tp.lookupHelperBase ∨
        (tp.dIx tp.lookupHelperBase + 4 * tp.lookupHelpers.sum ≤ q ∧ q < tp.dIx tp.lookupZBase) ∨
        tp.dIx tp.lookupZBase + 4 * tp.lookupHelpers.length ≤ q := by
  split
  · rename_i h
    have h : tp.lookupHelpers = [] := List.length_eq_zero_iff.1 h
    rw [h]
    exact Parses.nil.mono rfl (fun o σ _ i hi => absurd hi (by simp)) fun _ _ => trivial
  · refine Parses.declare (Parses.declare ((parses_lookups hF _ _ _ _ _ hz).walks fun x => ?_)
      (by decide)) (by decide)
    simp [or_comm]

/-! ### The scalars -/

/-- **The evaluations**: each is below `r`. They are copied to their slots. -/
theorem parses_evals (hF : TranscriptHelpers C tp.transcriptMptr) :
    Parses C env ω [] (evalsCode tp) (32 * tp.numEvals)
      (fun o _ => ∀ j < tp.numEvals, (wordFrom env.calldata (o + 32 * j)).toNat < r)
      fun q => q < tp.dIx tp.reversedEvalsMptr ∨ tp.dIx tp.reversedEvalsMptr + tp.numEvals ≤ q :=
  Parses.block (Parses.declare ((parses_frLoop hF [] true (X := ["eval_buf"]) (by simp)
    (by decide) tp.numEvals 1 (tp.dIx tp.reversedEvalsMptr)).mono rfl (fun _ _ h => h)
      fun _ h _ => h) (by decide)) fun x hx => by
    have hx : x = "r" ∨ x = "buf_len" ∨ x = "proof_cptr" := by simpa using hx
    change x ∉ ["eval_buf"]
    rcases hx with rfl | rfl | rfl <;> decide

/-- **The evaluations at `x3`**: each is below `r`. They stay in the calldata; memory gets their
    position. -/
theorem parses_qEvals (hF : TranscriptHelpers C tp.transcriptMptr) :
    Parses C env ω [] (qEvalsCode tp) (32 * tp.numPointSets)
      (fun o _ => ∀ j < tp.numPointSets, (wordFrom env.calldata (o + 32 * j)).toNat < r)
      fun q => q ≠ tp.dIx tp.qEvalCptrMptr := by
  have h2 := parses_frLoop (env := env) (ω := ω) (X := []) hF [] false (by simp)
    (rg := "evals") (by decide) tp.numPointSets 1 0
  refine ((parses_store _ _ _).append h2 fun _ _ _ _ h => h).mono (Nat.zero_add _)
    (fun o σ h => ?_) fun q hq => ⟨hq, fun h => absurd h (by decide)⟩
  simpa using h.2

/-! ### The public inputs -/

/-- The variables at the head of round `j` of the loop over the public inputs. `U` are the variables
    in front of the block; the loop sets `success` in them. -/
def instVars (U : Vars) (b n c j : ℕ) : Vars :=
  ("instance_cptr_end", BitVec.ofNat 256 c + BitVec.ofNat 256 (32 * n)) ::
  ("instance_cptr", BitVec.ofNat 256 (c + 32 * j)) :: ("buf_len", BitVec.ofNat 256 (b + 32 * j)) ::
  U

/-- **One round over the public inputs, for any word**: it goes on. `success` becomes 0 unless the
    word is below `r`. -/
theorem inst_round (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2) (U : Vars)
    (σ : Store) (b n c j : ℕ) (hr : look U "r" = some rW) (hc : c + 32 * j < 2 ^ 256) :
    ∃ τ, iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP 5 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ)) j (instVars U b n c j) σ =
    .next (instVars (vset U "success" ((look U "success").getD 0 &&&
      b2w ((wordFrom env.calldata (c + 32 * j)).ult rW))) b n c (j + 1)) τ := by
  have m0 : (c + 32 * j) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936
      = c + 32 * j := Nat.mod_eq_of_lt (by omega)
  have e : ∀ q : ℕ, BitVec.ofNat 256 (q + 32 * j) + 32#256 =
      BitVec.ofNat 256 (q + 32 * (j + 1)) := by
    intro q
    rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.ofNat_add_ofNat]
    congr 1
  refine ⟨σ.set (.mem "tr" (6 + j)) (wordFrom env.calldata (c + 32 * j)), ?_⟩
  simp [iterStep, blockRes, semL, ACode.sem, instBodyP, instPostP, cwI, hF, fnEnv, vsetMany,
    instVars, look_cons, AExpr.eval, Op2.eval, restoreV, hr, m0, vset, vset_length, PFn.sig,
    commonWordPF, e]

/-- A conjunction of flags that is not 0 has no part that is 0. -/
theorem and_ne_zero {a b : U256} (h : a &&& b ≠ 0) : a ≠ 0 ∧ b ≠ 0 :=
  ⟨fun e => h (by rw [e]; exact BitVec.zero_and), fun e => h (by rw [e]; exact BitVec.and_zero)⟩

/-- **All rounds over the public inputs**: they go on, and at the end `success` is not 0 only if all
    `n` words are below `r`. Used by `inst_block`. -/
theorem inst_rounds (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2) (V : Vars)
    (σ : Store) (b n c : ℕ) (hr : look V "r" = some rW) (hc : c + 32 * n < 2 ^ 256) :
    ∃ U τ, forIter (iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP 5 i) W τ))
        (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ))) n 0 (instVars V b n c 0) σ =
        .next (instVars U b n c n) τ ∧ U.length = V.length ∧ look U "r" = some rW ∧
      ((look U "success").getD 0 ≠ 0 →
        ∀ j < n, (wordFrom env.calldata (c + 32 * j)).toNat < r) := by
  obtain ⟨V', τ, hl, U, rfl, h1, h2, h3⟩ := forIter_inv
    (iterStep (fun i W τ => blockRes W (semL C env ω (instBodyP 5 i) W τ))
      (fun i W τ => blockRes W (semL C env ω (instPostP i) W τ)))
    (fun j W _ => ∃ U, W = instVars U b n c j ∧ U.length = V.length ∧ look U "r" = some rW ∧
      ((look U "success").getD 0 ≠ 0 →
        ∀ i < j, (wordFrom env.calldata (c + 32 * i)).toNat < r)) n 0
    (fun j _ hj W τ ⟨U, hW, h1, h2, h3⟩ => by
      obtain ⟨τ', hs⟩ := inst_round (env := env) (ω := ω) hF U τ b n c j h2 (by omega)
      refine ⟨_, τ', by rw [hW]; exact hs, _, rfl, (vset_length _ _ _).trans h1,
        (look_vset_ne _ _ _ _ (by decide)).trans h2, fun hs => ?_⟩
      by_cases hm : "success" ∈ U.map Prod.fst
      · rw [look_vset_same _ _ _ hm] at hs
        obtain ⟨s1, s2⟩ := and_ne_zero hs
        intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h3 s1 i hi
        · by_contra hn
          refine s2 ?_
          rw [BitVec.ult, show rW.toNat = r by decide, decide_eq_false hn]
          rfl
      · -- an unbound `success` stays unbound
        exfalso
        refine hs ?_
        have : look (vset U "success" ((look U "success").getD 0 &&&
            b2w ((wordFrom env.calldata (c + 32 * j)).ult rW))) "success" = none := by
          unfold look
          rw [Option.map_eq_none_iff, List.find?_eq_none]
          intro x hx he
          refine hm ?_
          rw [← vset_names U "success"]
          exact List.mem_map.mpr ⟨x, hx, by simpa using he⟩
        rw [this]
        rfl) (instVars V b n c 0) σ ⟨V, rfl, rfl, hr, fun _ i hi => absurd hi (by omega)⟩
  rw [Nat.zero_add] at hl h3
  exact ⟨U, τ, hl, h1, h2, h3⟩

/-- The test of `success`: it rejects exactly when `success` is 0 or unbound. -/
theorem guard_success (V : Vars) (σ : Store) :
    semL C env ω [ACode.guard (.op1 .iszero (av "success"))] V σ =
      if (look V "success").getD 0 = 0 then .reject else .next V σ := by
  rw [semL_single]
  change (ACode.ifNZ (.op1 .iszero (.var "success")) [.revert0]).sem C env ω V σ = _
  have hv : (AExpr.op1 .iszero (.var "success")).eval env V σ =
    b2w (decide ((look V "success").getD 0 = 0)) := rfl
  rw [ACode.sem, hv]
  by_cases h : (look V "success").getD 0 = 0
  · rw [ite_eq_left h, decide_eq_true h, ite_eq_left (by decide)]
    simp only [semL, ACode.sem, blockRes]
  · rw [ite_eq_right h, decide_eq_false h, ite_eq_right (by decide)]

/-- **The block of the public inputs**: it goes on only if every public input is below `r`. Used by
    `parse_head`. -/
theorem inst_block (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2) (V : Vars)
    (σ : Store) (b n c : ℕ) (hr : look V "r" = some rW) (hc : c + 32 * n < 2 ^ 256)
    {V' : Vars} {σ' : Store}
    (h : (instBlockP n c 5).sem C env ω (("buf_len", BitVec.ofNat 256 b) :: V) σ = .next V' σ') :
    look V' "r" = some rW ∧ (look V' "buf_len").isSome ∧
      ∀ j < n, (wordFrom env.calldata (c + 32 * j)).toNat < r := by
  obtain ⟨U, τ, hl, h1, h2, h3⟩ := inst_rounds (env := env) (ω := ω) hF V
    (σ.set (.mem "tr" 5) (BitVec.ofNat 256 n)) (b + 32) n c hr hc
  -- the four statements of the block
  have s1 : (ACode.call false ["buf_len"] "common_word" [av "buf_len", al n] (cwI 5)).sem C env ω
      (("buf_len", BitVec.ofNat 256 b) :: V) σ =
      .next (("buf_len", BitVec.ofNat 256 (b + 32)) :: V)
        (σ.set (.mem "tr" 5) (BitVec.ofNat 256 n)) := by
    have e : BitVec.ofNat 256 b + 32#256 = BitVec.ofNat 256 (b + 32) := BitVec.ofNat_add_ofNat ..
    simp [semL, ACode.sem, AExpr.eval, Op2.eval, look_cons, cwI, hF, fnEnv, vsetMany, vset, PFn.sig,
      commonWordPF, blockRes, restoreV, e]
  have s2 : (ACode.forN n [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
      (.op2 .lt (av "instance_cptr") (av "instance_cptr_end")) instPostP (instBodyP 5)).sem C env ω
      (("instance_cptr", BitVec.ofNat 256 c) :: ("buf_len", BitVec.ofNat 256 (b + 32)) :: V)
      (σ.set (.mem "tr" 5) (BitVec.ofNat 256 n)) =
      .next (("instance_cptr", BitVec.ofNat 256 (c + 32 * n)) ::
        ("buf_len", BitVec.ofNat 256 (b + 32 + 32 * n)) :: U) τ := by
    have hl' := congrArg (blockRes (("instance_cptr", BitVec.ofNat 256 c) ::
      ("buf_len", BitVec.ofNat 256 (b + 32)) :: V)) hl
    refine hl'.trans ?_
    simp [blockRes, restoreV, instVars, h1]
  change blockRes _ (semL C env ω [_, _, _, _] _ _) = _ at h
  rw [semL_cons_next _ s1, semL_cons_next _ (rfl : ACode.sem C env ω (.letE "instance_cptr" (al c))
    _ _ = .next _ _)] at h
  replace h := (congrArg (blockRes _) (semL_cons_next [ACode.guard (.op1 .iszero (av "success"))]
    s2)).symm.trans h
  rw [guard_success, show look (("instance_cptr", BitVec.ofNat 256 (c + 32 * n)) ::
    ("buf_len", BitVec.ofNat 256 (b + 32 + 32 * n)) :: U) "success" = look U "success" by
      simp [look_cons]] at h
  split at h
  · cases h
  · rename_i h0
    simp only [blockRes, Res.next.injEq] at h
    obtain ⟨rfl, -⟩ := h
    have e : restoreV (("buf_len", BitVec.ofNat 256 b) :: V)
        (("instance_cptr", BitVec.ofNat 256 (c + 32 * n)) ::
          ("buf_len", BitVec.ofNat 256 (b + 32 + 32 * n)) :: U) =
        ("buf_len", BitVec.ofNat 256 (b + 32 + 32 * n)) :: U := by simp [restoreV, h1]
    rw [e]
    exact ⟨by rw [look_cons, ite_eq_right (by decide)]; exact h2, rfl, h3 h0⟩

/-- **The public data, if it goes on**: the key's digest, the identity, the public inputs and
    `proof_cptr`.

    In words: from variables with `r`, a run of this part that ends normally ends at a cut with
    `proof_cptr` at the first byte of the proof, and every public input is below `r`. Nothing is
    asked of `success`: where it is unbound, it reads as 0 and the part rejects. -/
theorem parse_head (hF : TranscriptHelpers C tp.transcriptMptr) {V V' : Vars} {σ σ' : Store}
    (hr : look V "r" = some rW) (hc : tp.instanceCptr + 32 * tp.numInstances < 2 ^ 256)
    (h : semL C env ω (headCode tp) V σ = .next V' σ') :
    Cut [] V' tp.proofCptr ∧ ∀ j < tp.numInstances,
      (wordFrom env.calldata (tp.instanceCptr + 32 * j)).toNat < r := by
  have e : headCode tp = toACodeL (headPC tp.vkDigestMptr tp.transcriptMptr ++ [idAbsorbPC 1]) ++
      ([instBlockP tp.numInstances tp.instanceCptr 5] ++
        [.letE "proof_cptr" (al tp.proofCptr)]) := rfl
  rw [e, semL_append_next _ (head_start C env ω V σ _ _ hF)] at h
  obtain ⟨V₁, σ₁, h₁, h₂⟩ := next_split h
  rw [semL_single] at h₁
  obtain ⟨h1, h2, h3⟩ := inst_block hF.word V _ _ _ _ hr hc h₁
  simp only [semL, ACode.sem, Res.next.injEq] at h₂
  obtain ⟨rfl, rfl⟩ := h₂
  refine ⟨⟨?_, ?_, ?_, fun x hx => absurd hx (by simp)⟩, h3⟩
  · rw [look_cons, ite_eq_right (by decide)]; exact h1
  · rw [look_cons, ite_eq_right (by decide)]; exact h2
  · rw [look_cons, ite_eq_left rfl]; rfl

end Midfall.Proofs.Algebra.Stages
