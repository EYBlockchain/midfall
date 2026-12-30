import MidfallSecurity.Completeness.Defs
import MidfallSecurity.Assembly.LinearizeRows
import MidfallSecurity.Abstract.Refinement
import Midfall.Proofs.Algebra.Stages.Split
import Midfall.Proofs.Algebra.Schedule.Layout
import Midfall.Proofs.Algebra.Schedule.PointSets
import Midfall.Proofs.Algebra.Stages.TranscriptV

/-!
# Completeness.Stages: T2, one lemma per stage of `prepare`

## What this file is
T2 (`Statements.VerifierComplete`, SECURITY-SPEC §7.2) for the definitions of
`Completeness/Defs.lean`, in the form of proposal C11 (chapter T2 §1): `verifierComplete'`. The
run is cut as the main package cuts it (`prepareMsgs_ok_iff`, `Proofs/Algebra/Stages/Split.lean`):
the first half up to the evaluations (`runUpToAlgebra`), the linearisation (`linearizeAt`), the
multi-open (`openRun`), then the pairing check.

## What it is for
The assembly (`Assembly/Layers.lean`) plugs `Honest`, `honestMsgs`, `IdentitiesHold`,
`NoFailurePoint` into `Layers` once C11 is decided; until then `verifierComplete'` is a
standalone theorem with T2's hypotheses (plus `E F vk inst` for the two predicates and
`inst.size < 2^31`) and T2's conclusion. **It is not `Statements.VerifierComplete`.**

## Main declarations
* S0 `honestMsgs_schedule` [proved]; S0' `verify_of_verifyMsgs` [proved];
* S1 `verifyMsgs_of_stages` [proved];
* S2 `firstHalf_ok` [proved]; S3 `linearize_ok` [false as stated]; S4a `opening_run`
  [false as stated]; `opening_stage_corrected` [proved]: the corrected opening-stage interface
  (well-formed query commitments, sorted `Grouped.ofRun` grouping and `DescribesRun`);
* S4b `opening_algebra` [proved]: honest opening polynomials make `τ·L = R`;
* `verifierComplete'` [conditional on the two false stages].

## How to read it
`QueriesHonest` is the interface between S3 and S4: the queries of the linearisation are the
key's query points at `x`, each with the commitment `[f(τ)]₁` and the true value of the honest
polynomial `f` of its slot.

## What it does not do
Prove the two false stages `linearize_ok` (S3: `KeyOf` lacks bounds on queried fixed columns and
phase coverage) and `opening_run` (S4a: `QueriesHonest` does not enforce well-formed linear term
lists and `honestSets` uses unsorted point sets while `buildQ` sorts them).  Both proofs remain
`sorry`; see the report for concrete counterexamples and proposal C25.
-/

set_option autoImplicit false

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Gen (ProtocolPlan)
open Midfall.Security.Abstract Midfall.Security.Assembly
open Midfall.Proofs.Algebra.Stages (openRun prepareMsgs_ok_iff)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {C : Circuit (Fr p)} {N : ℕ}

/-- The challenges of the honest run (layer A's `Abs.challenges` on the honest messages). -/
noncomputable abbrev honestCh (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N) (τ : Fr p) :
    Challenges (Fr p) :=
  Abstract.Abs.challenges H E F vk inst (honestMsgs (P := P) h τ)

/-- **Corrected query well-formedness**: a linear commitment has one scalar per point and at
    least one label per term, the two conditions `asTerms` and `buildQ` rely on. -/
def QueryCommitmentWF (q : VerifierQuery (Fr p) G₁) : Prop :=
  match q.commitment with
  | .onePiece _ _ => True
  | .linear pts scs labs => pts.size = scs.size ∧ pts.size ≤ labs.size

/-- **The interface between S3 and S4**: the queries are at the key's query points around `x`,
    in the key's order, each commitment is `[f(τ)]₁` of the honest polynomial `f` of its slot
    (`slotPoly`, with the linearisation polynomial for the linear commitment), and each value is
    `f` at the query's point.  Also requires every commitment to be well formed (C26). -/
def QueriesHonest (F : Features) (vk : VerifyingKey (Fr p) G₁) (h : Honest C N)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) : Prop :=
  qs.toList.map (·.point) = (queryShape vk F).map (fun s => vk.domain.rotateOmega ch.x s.2) ∧
  (∀ q ∈ qs.toList,
    Opening.comValue q.commitment =
      commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) q.commitment) ∧
    q.eval = (slotPoly C h (linPoly F vk C h inst ch) q.commitment).eval q.point) ∧
  (∀ q ∈ qs.toList, QueryCommitmentWF (G₁ := G₁) q)

/-! ### Auxiliary list, transcript and count lemmas -/

/-- The length of a `flatMap` is the sum of the lengths of the mapped lists. -/
theorem flatMap_len {α β : Type} (l : List α) (f : α → List β) :
    (l.flatMap f).length = (l.map fun a => (f a).length).sum := by
  -- Induction on the list; append lengths and add the one head contribution.
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]

/-- The sum of a constant list is its length times the constant. -/
theorem sum_map_const_nat {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  -- Induction on the list; `List.sum_cons` and `Nat.succ_mul`.
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
    omega

/-- A zip of two lists of the same length keeps the second list when the second component is
    projected out. -/
theorem map_snd_zip_of_length {α β : Type} :
    ∀ {xs : List α} {ys : List β}, xs.length = ys.length →
      (xs.zip ys).map Prod.snd = ys
  | [], [], _ => rfl
  | _ :: xs, _ :: ys, h => by
    have h' : xs.length = ys.length := Nat.succ.inj h
    simp [List.zip_cons_cons, map_snd_zip_of_length h']

/-- Mapping a function of the second component over `zip (List.range xs.length) xs` is mapping it
    over `xs`. -/
theorem map_zip_range {α β : Type} (xs : List α) (f : α → β) :
    ((List.range xs.length).zip xs).map (fun e => f e.2) = xs.map f := by
  -- Rewrite the function as `f ∘ Prod.snd`, pull the projection out, and use
  -- `map_snd_zip_of_length`.
  rw [show (fun e : ℕ × α => f e.2) = f ∘ Prod.snd from rfl, ← List.map_map]
  rw [map_snd_zip_of_length (xs := List.range xs.length) (ys := xs) (by simp)]

/-- The length of the flat map of `3`- and `2`-element lists over `List.range k` is
    `3 * k - 1`, the permutation-evaluation count `permEvals k`. -/
theorem sum_range_if_perm (k : ℕ) :
    ((List.range k).map fun i => if i + 1 < k then (3 : ℕ) else 2).sum = 3 * k - 1 := by
  cases k with
  | zero => rfl
  | succ n =>
    -- Split `range (n + 1)` at its last entry `n`.
    rw [List.range_succ, List.map_append, List.sum_append]
    have h1 : ((List.range n).map fun i =>
        if i + 1 < n + 1 then (3 : ℕ) else 2).sum =
        ((List.range n).map fun _ => (3 : ℕ)).sum := by
      congr 1
      apply List.map_congr_left
      intro i hi
      have hi' : i < n := List.mem_range.mp hi
      have : i + 1 < n + 1 := by omega
      simp [this]
    rw [h1, sum_map_const_nat]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_range]
    have : ¬ n + 1 < n + 1 := by omega
    simp [this]
    omega

/-- A filter after a map has the length of the filter by the pulled-back predicate. -/
theorem filter_map_length {α β : Type} (p : β → Bool) (f : α → β) (l : List α) :
    (l.map f |>.filter p).length = (l.filter (fun a => p (f a))).length := by
  -- Induction on the list; both filters take the same branches.
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.map_cons, List.filter_cons]
    cases hp : p (f a) <;> simp [hp, ih]

/-- The framing of a polynomial identity: `∑_{i<k} (if i + 1 < k then 3 else 2)`-style
    counting for the evaluations at a point (`evalsAt`) gives `evalCount`. -/
theorem evalsAt_length (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (h : Honest C N) (z : Fr p) (hcounts : CountsAgree vk F) :
    (evalsAt F vk C h z).length = evalCount vk F := by
  -- Compare the seven blocks of `evalsAt` with those of `evalReads`.
  unfold evalsAt evalCount
  -- The fixed block uses `CountsAgree` (`fixedEvals = openedFixedQueries`).
  -- The permutation-products block has `3k - 1` entries.
  have hperm : ((List.range (permSets vk)).flatMap fun i =>
      [(h.prod i).eval z, (h.prod i).eval (vk.domain.rotateOmega z .next)] ++
        (if i + 1 < permSets vk then [(h.prod i).eval (vk.domain.rotateOmega z
          (.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))))] else [])).length =
      permEvals (permSets vk) := by
    rw [flatMap_len]
    have hmap : (List.map (fun i =>
        ([(h.prod i).eval z, (h.prod i).eval (vk.domain.rotateOmega z .next)] ++
          (if i + 1 < permSets vk then [(h.prod i).eval (vk.domain.rotateOmega z
            (.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))))] else [])).length)
        (List.range (permSets vk))) =
        ((List.range (permSets vk)).map fun i =>
          if i + 1 < permSets vk then (3 : ℕ) else 2) := by
      apply List.map_congr_left
      intro i _
      split <;> simp
    rw [hmap, sum_range_if_perm]
    rfl
  have hlk :
      (((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap
        (fun e => [(h.mult e.1).eval z] ++
          (List.range e.2).map (fun j => (h.helper e.1 j).eval z) ++
            [(h.acc e.1).eval z, (h.acc e.1).eval (vk.domain.rotateOmega z .next)])).length =
        ((helperCounts vk).map (fun n => n + 3)).sum := by
    rw [flatMap_len]
    have hzip : ((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => (([(h.mult e.1).eval z] ++
          (List.range e.2).map (fun j => (h.helper e.1 j).eval z) ++
            [(h.acc e.1).eval z, (h.acc e.1).eval (vk.domain.rotateOmega z .next)]).length)) =
        (helperCounts vk).map (fun n => n + 3) := by
      have hlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
      have hmap := map_zip_range (xs := helperCounts vk) (f := fun n => n + 3)
      rw [hlen] at hmap
      -- Replace the inner length by `e.2 + 3`, then use `hmap`.
      rw [← hmap]
      apply List.map_congr_left
      intro e _
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range]
      omega
    rw [hzip]
  -- Rewrite the filter length of the fixed block using `CountsAgree`.
  have hfix : (vk.cs.fixedQueries.toList.filter fun q =>
      !vk.cs.hasSimpleSelectorCol q.1.index).length = fixedEvals vk := hcounts.1.symm
  -- Put the seven lengths together.
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons,
    List.length_nil, List.length_replicate]
  rw [hfix, hperm, hlk]
  -- The remaining equalities are definitional or simple list reductions.
  simp only [Schedule.helperCounts, List.length_map, Array.length_toList]
  rfl

/-- Adding one to every entry adds the length to the sum. -/
theorem sum_map_succ_nat (l : List ℕ) :
    (l.map fun n => n + 1).sum = l.sum + l.length := by
  -- Induction on the list.
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons, List.sum_cons, ih, List.length_cons, List.sum_cons]
    omega

/-- The evaluations of the permutation products from number `i` on have `permEvals n`
    entries. -/
theorem protocolPlan_permEvals_length (P : ProtocolPlan) :
    ∀ (i n : ℕ), (P.permEvals i n).length = permEvals n
  | _, 0 => rfl
  | i, n + 1 => by
      have h := protocolPlan_permEvals_length P (i + 1) n
      unfold Reference.Schedule.permEvals at h ⊢
      rw [ProtocolPlan.permEvals]
      simp only [List.length_append, List.length_cons, List.length_nil, h]
      split <;> simp <;> omega

/-- The evaluations of the lookups from number `l` on have as many entries as the count
    `(ns.map (· + 3)).sum`. -/
theorem protocolPlan_lookupEvals_length :
    ∀ (l : ℕ) (ns : List ℕ), (ProtocolPlan.lookupEvals l ns).length =
      (ns.map (· + 3)).sum
  | l, [] => rfl
  | l, n :: ns => by
      rw [ProtocolPlan.lookupEvals]
      simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
        List.length_range, protocolPlan_lookupEvals_length (l + 1) ns, List.map_cons,
        List.sum_cons]
      omega

/-- The first block of the key's protocol plan has the schedule's prefix count. -/
theorem protocolPlan_commit_length (vk : VerifyingKey (Fr p) G₁) (F : Features) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk) :
    (ProtocolPlan.ofKey vk F).commitments.length +
      (ProtocolPlan.ofKey vk F).limbs = prefixCount vk F := by
  unfold ProtocolPlan.commitments prefixCount
  simp only [ProtocolPlan.ofKey, List.length_append, List.length_map, List.length_range,
    List.length_flatten, List.map_map, Function.comp_def]
  rw [Midfall.Proofs.Algebra.Stages.lookupComs_length]
  have hlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
  have hsum : ((helperCounts vk).map fun n => n + 1).sum =
      (helperCounts vk).sum + (helperCounts vk).length := sum_map_succ_nat _
  rw [hsum, hlen]
  simp only [advicePhaseCounts, List.length_map, Function.comp_def]

/-- The evaluation block of the key's protocol plan has the schedule's evaluation count. -/
theorem protocolPlan_evals_length (vk : VerifyingKey (Fr p) G₁) (F : Features) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk) :
    (ProtocolPlan.ofKey vk F).evals.length = evalCount vk F := by
  unfold ProtocolPlan.evals evalCount
  simp only [ProtocolPlan.ofKey, List.length_append, List.length_map, List.length_range]
  rw [protocolPlan_permEvals_length, protocolPlan_lookupEvals_length]
  -- The instance and fixed blocks are filtered mapped query lists.
  unfold Midfall.Gen.queryKeys Reference.Schedule.committedInstanceEvals
  simp only [List.length_map, Array.length_toList]
  rw [filter_map_length
      (fun q : ℕ × Int => decide (q.1 < committedColumns F))
      (fun q : Column × Rotation => (q.1.index, q.2.int)),
    filter_map_length
      (fun q : ℕ × Int => !vk.cs.hasSimpleSelectorCol q.1)
      (fun q : Column × Rotation => (q.1.index, q.2.int))]
  have hc := hk.shape.trace.counts
  rw [hc.1, hc.2.1]
  rfl

/-- The first half of the honest messages has the kinds of the key's schedule prefix. -/
theorem schedule_prefix_kinds (vk : VerifyingKey (Fr p) G₁) (F : Features) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk) :
    List.replicate ((ProtocolPlan.ofKey vk F).commitments.length +
        (ProtocolPlan.ofKey vk F).limbs) WireSlot.g1 ++
      List.replicate (ProtocolPlan.ofKey vk F).evals.length WireSlot.fr =
    commitReads vk F ++ evalReads vk F := by
  -- Both sides of the schedule are blocks of one kind with the plan's lengths.
  rw [Reference.Schedule.commitReads_eq, Reference.Schedule.evalReads_eq,
    protocolPlan_commit_length vk F τ hk, protocolPlan_evals_length vk F τ hk]

/-- The three length facts needed to parse the honest messages: the committed polynomials,
    evaluations and opening scalars have the key's counts. -/
theorem honest_lengths (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    (comPolys C h).length = (commitReads vk F).length ∧
      h.evals.length = (evalReads vk F).length ∧
      h.qEvals.length = pointSetCount vk F := by
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hcomlen : (comPolys C h).length =
      (ProtocolPlan.ofKey vk F).commitments.length + h.limbs.length := by
    unfold comPolys ProtocolPlan.commitments
    rw [← hk.cs, hperm, hhelp]
    have hlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
    have hzip : ((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => e.2 + 1) = (helperCounts vk).map (fun n => n + 1) := by
      have hm := map_zip_range (xs := helperCounts vk) (f := fun n => n + 1)
      rw [hlen] at hm
      exact hm
    simp only [ProtocolPlan.ofKey, List.length_append, List.length_map, List.length_range,
      List.length_flatten, List.length_cons, List.length_nil, List.map_map,
      Function.comp_def, flatMap_len]
    rw [Midfall.Proofs.Algebra.Stages.lookupComs_length]
    have hsum := sum_map_succ_nat (helperCounts vk)
    rw [← hsum]
    rw [show ((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => e.2 + 1) = (helperCounts vk).map (fun n => n + 1) from hzip]
    omega
  have hevlen : h.evals.length = evalCount vk F := by
    rw [hI.evals]
    exact evalsAt_length F vk C h ch.x hk.shape.trace.counts
  have hqlen : h.qEvals.length = pointSetCount vk F := by
    obtain ⟨S, hS, hq, -⟩ := hI.opening
    obtain ⟨S0, hS0, hSlen⟩ := honestSets_length_of_some F vk ch.x hS
    have hpts : pointSetsAt vk F ch.x = some S0.2.size := by
      unfold pointSetsAt
      rw [hS0]
    have hcount : S.length = pointSetCount vk F := by
      rw [hSlen]
      exact pointSetsAt_eq_count (Or.inr hk.shape.pointSets) hpts
    have hlen : h.qEvals.length = S.length := by
      rw [hq]
      simp [groupedOf]
    rw [hlen, hcount]
  refine ⟨?_, ?_, ?_⟩
  · rw [hcomlen, hI.limbs]
    have hcommit : (ProtocolPlan.ofKey vk F).commitments.length + quotientLimbs vk F =
        prefixCount vk F := by
      simpa [ProtocolPlan.ofKey] using protocolPlan_commit_length (P := P) (C := C) (N := N) vk F τ hk
    rw [hcommit]
    exact (Midfall.Security.Abstract.commitReads_length_prefixCount vk F).symm
  · rw [hI.evals]
    rw [evalsAt_length F vk C h ch.x hk.shape.trace.counts]
    rw [Reference.Schedule.evalReads_eq]
    simp [scalars]
  · exact hqlen

/-- The parsed honest proof has exactly the honest polynomials and scalars. -/
theorem parse_honestMsgs_s (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (h : Honest C N)
    (hcom : (comPolys C h).length = (commitReads vk F).length)
    (hev : h.evals.length = (evalReads vk F).length)
    (hq : h.qEvals.length = pointSetCount vk F) :
    Abs.parse vk F (honestMsgs (P := P) h τ) =
      { coms := (comPolys C h).map (fun f => commit (P := P) τ f)
        limbs := ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
          (fun f => commit (P := P) τ f)
        evals := h.evals
        fCom := commit (P := P) τ h.fPoly
        qEvals := h.qEvals
        pi := commit (P := P) τ h.piPoly } := by
  have hdrop (n : ℕ) :
      List.drop ((comPolys C h).length + n)
        ((comPolys C h).map (fun f => (Msg.g1 (commit (P := P) τ f) : Msg (Fr p) G₁))) =
        ([] : List (Msg (Fr p) G₁)) :=
    List.drop_eq_nil_of_le (by simp)
  have hpi : List.drop (1 + h.qEvals.length)
      (Msg.g1 (commit (P := P) τ h.fPoly) ::
        (h.qEvals.map Msg.fr ++ [Msg.g1 (commit (P := P) τ h.piPoly)])) =
      [Msg.g1 (commit (P := P) τ h.piPoly)] := by
    rw [show 1 + h.qEvals.length = h.qEvals.length + 1 by omega, List.drop_succ_cons]
    exact List.drop_left' (by simp)
  unfold Abs.parse honestMsgs
  dsimp only
  simp only [← hcom, ← hev, ← hq]
  simp [Abstract.points, Abstract.scalarsOf, List.take_append, List.drop_append,
    List.filterMap_append, hdrop, hpi]

/-- The parsed honest proof, with the read-length hypotheses discharged from `honest_lengths`. -/
theorem parse_honestMsgs_of_s (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    Abs.parse vk F (honestMsgs (P := P) h τ) =
      { coms := (comPolys C h).map (fun f => commit (P := P) τ f)
        limbs := ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
          (fun f => commit (P := P) τ f)
        evals := h.evals
        fCom := commit (P := P) τ h.fPoly
        qEvals := h.qEvals
        pi := commit (P := P) τ h.piPoly } := by
  obtain ⟨hcom, hev, hq⟩ := honest_lengths E F τ vk inst h ch hk hI hN
  exact parse_honestMsgs_s F vk τ h hcom hev hq

/-- The honest parsed evaluations have identity values: from the quotient identity at `x`,
    with `DeltaOf E C` and the parsed honest proof. -/
theorem identitiesOf_honest_s (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) (hD : DeltaOf E C) :
    ∃ ids : List (Option Nat × Fr p),
      Formulas.identitiesOf E.delta vk F inst ch
        (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = some ids := by
  obtain ⟨ids, hids, -⟩ := hI.quotient ch.x hN.xOff
  refine ⟨ids, ?_⟩
  have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = h.evals := by
    rw [hparse]
  rw [hev, hI.evals]
  have hch : ({ ch with x := ch.x } : Challenges (Fr p)) = ch := by
    cases ch; rfl
  change Formulas.identitiesOf C.δ vk F inst ch (evalsAt F vk C h ch.x) = some ids at hids
  rw [hD]
  simpa [idsAt, hch] using hids

theorem lookupValues_den_s (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (θ β : Fr p) (arg : LogupChunkedArgument (Fr p)) (ev : Fr p × List (Fr p) × Fr p × Fr p)
    (v : List (Fr p)) :
    Formulas.lookupValues ae fe ie ch tri θ β arg ev = some v →
    ∃ fss, Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 = some fss := by
  intro h
  unfold Formulas.lookupValues at h
  simp only [bind, Option.bind] at h
  cases h1 : Formulas.compress ae fe ie ch θ arg.tableExpressions.toList with
  | none => simp [h1] at h
  | some t =>
    simp only [h1] at h
    cases h2 : Formulas.evalE ae fe ie ch arg.selector with
    | none => simp [h2] at h
    | some s =>
      simp only [h2] at h
      cases h3 : Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 with
      | none => simp [h3] at h
      | some fss => exact ⟨fss, rfl⟩

theorem list_mapM_exists_of_pointwise_s {α β γ : Type} {f : α → Option β} {g : α → Option γ}
    (h : ∀ a b, f a = some b → ∃ c, g a = some c) :
    ∀ (l : List α) (r : List β), List.mapM f l = some r → ∃ s, List.mapM g l = some s := by
  intro l
  induction l with
  | nil =>
    intro r hr
    simp only [List.mapM_nil] at hr
    exact ⟨[], by simp⟩
  | cons a l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    cases hf : f a with
    | none => simp [hf] at hr
    | some b =>
      cases hm : List.mapM f l with
      | none => simp [hf, hm] at hr
      | some s =>
        simp [hf, hm] at hr
        obtain ⟨c, hc⟩ := h a b hf
        obtain ⟨t, ht⟩ := ih s hm
        refine ⟨c :: t, ?_⟩
        rw [List.mapM_cons]
        simp [hc, ht]

/-- `denominatorsOf` succeeds whenever `identitiesOf` does. -/
theorem denominatorsOf_exists_of_identitiesOf_s (δ : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p))
    (ids : List (Option Nat × Fr p))
    (hid : Formulas.identitiesOf δ vk F inst ch evals = some ids) :
    ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds := by
  unfold Formulas.identitiesOf at hid
  unfold Formulas.denominatorsOf
  simp only [bind, Option.bind] at hid ⊢
  cases hbf : vk.cs.blindingFactors.toOption with
  | none => simp [hbf] at hid
  | some bf =>
    simp only [hbf] at hid
    cases hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x (Formulas.splitEvals vk F evals).committed with
    | none => simp [hie] at hid
    | some ie =>
      simp only [hie] at hid ⊢
      cases hg : Formulas.gateValues vk.cs (Formulas.splitEvals vk F evals).advice.toArray
          (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray ch.user with
      | none => simp [hg] at hid
      | some gates =>
        simp only [hg] at hid
        cases hp : Formulas.permValues vk.cs vk.csDegree (permSets vk) (Formulas.splitEvals vk F evals).perm
            (Formulas.splitEvals vk F evals).sigma (Formulas.splitEvals vk F evals).advice.toArray
            (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
            (Formulas.lagrangeOf vk.domain bf ch.x) ch.β ch.γ ch.x δ with
        | none => simp [hp] at hid
        | some perm =>
          simp only [hp] at hid
          cases hc : List.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) vk.cs.lookups.toList with
          | none => simp [hc] at hid
          | some chunked =>
            simp only [hc] at hid ⊢
            cases hl : List.mapM (fun x =>
                Formulas.lookupValues (Formulas.splitEvals vk F evals).advice.toArray
                  (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
                  ch.user (Formulas.lagrangeOf vk.domain bf ch.x) ch.θ ch.β x.2 x.1)
                ((Formulas.splitEvals vk F evals).lookups.zip chunked) with
            | none => simp [hl] at hid
            | some lk =>
              simp only [hl] at hid
              cases ht : List.mapM (fun x =>
                  Formulas.trashValues (Formulas.splitEvals vk F evals).advice.toArray
                    (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
                    ch.user ch.trash x.2 x.1)
                  ((Formulas.splitEvals vk F evals).trash.zip vk.cs.trashcans.toList) with
              | none => simp [ht] at hid
              | some tr =>
                simp only [ht] at hid
                let e := Formulas.splitEvals vk F evals
                let ae := e.advice.toArray
                let fe := (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray
                let tri := Formulas.lagrangeOf vk.domain bf ch.x
                let lkArgs := e.lookups.zip chunked
                have hl' : List.mapM (fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
                    LogupChunkedArgument (Fr p) =>
                    Formulas.lookupValues ae fe ie.toArray ch.user tri ch.θ ch.β x.2 x.1) lkArgs = some lk := by
                  simpa only [e, ae, fe, tri, lkArgs] using hl
                obtain ⟨dss, hdss⟩ := list_mapM_exists_of_pointwise_s
                  (f := fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
                    LogupChunkedArgument (Fr p) =>
                    Formulas.lookupValues ae fe ie.toArray ch.user tri ch.θ ch.β x.2 x.1)
                  (g := fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
                    LogupChunkedArgument (Fr p) =>
                    Formulas.lookupDenominators ae fe ie.toArray ch.user ch.θ ch.β x.2 x.1.2.1)
                  (fun x v hv => lookupValues_den_s _ _ _ _ _ _ _ _ _ v hv)
                  lkArgs lk hl'
                refine ⟨dss.flatten.flatten, ?_⟩
                simp only [e, ae, fe, lkArgs] at hdss ⊢
                rw [hdss]
                rfl

theorem mapM_some_exists_s {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (r : List β), List.mapM f l = some r → ∀ x ∈ l, ∃ y, f x = some y := by
  intro l
  induction l with
  | nil => intro r _ x hx; cases hx
  | cons a l ih =>
    intro r hr x hx
    rw [List.mapM_cons] at hr
    cases hf : f a with
    | none => simp [hf] at hr
    | some b =>
      cases hm : List.mapM f l with
      | none => simp [hf, hm] at hr
      | some t =>
        simp [hf, hm] at hr
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨b, hf⟩
        · exact ih t hm x hx

theorem mem_flatten_of_mem_mapM_s {α β : Type} {f : α → Option (List (List β))} :
    ∀ (l : List α) (r : List (List (List β))), List.mapM f l = some r →
      ∀ d ∈ r.flatten.flatten,
        ∃ x ∈ l, ∃ s, f x = some s ∧ ∃ fs ∈ s, d ∈ fs := by
  intro l
  induction l with
  | nil =>
    intro r hr d hd
    simp at hr
    subst hr
    simp at hd
  | cons a l ih =>
    intro r hr d hd
    rw [List.mapM_cons] at hr
    cases hf : f a with
    | none => simp [hf] at hr
    | some s =>
      cases hm : List.mapM f l with
      | none => simp [hf, hm] at hr
      | some t =>
        have hrt : r = s :: t := by simpa [hf, hm] using hr.symm
        subst r
        rw [List.flatten_cons, List.flatten_append, List.mem_append] at hd
        rcases hd with hd | hd
        · rw [List.mem_flatten] at hd
          obtain ⟨fs, hfs, hdfs⟩ := hd
          exact ⟨a, List.mem_cons_self, s, hf, fs, hfs, hdfs⟩
        · obtain ⟨x, hx, s', hs', fs, hfs, hdfs⟩ := ih t hm d hd
          exact ⟨x, List.mem_cons_of_mem _ hx, s', hs', fs, hfs, hdfs⟩

theorem denominatorsOf_nz_s {F : Features} {inst : Array (Fr p)} {ch : Challenges (Fr p)}
    {evals : List (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    (hN : DenominatorsNonzero F vk inst ch evals)
    {ds : List (Fr p)}
    (hds : Formulas.denominatorsOf vk F inst ch evals = some ds) :
    ∀ d ∈ ds, d ≠ 0 := by
  unfold Formulas.denominatorsOf at hds
  simp only [bind, Option.bind] at hds
  dsimp only [DenominatorsNonzero] at hN
  cases hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
      (Formulas.splitEvals vk F evals).committed with
  | none => simp [hie] at hds
  | some ie =>
    simp only [hie] at hds
    cases hc : List.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) vk.cs.lookups.toList with
    | none => simp [hc] at hds
    | some chunked =>
      simp only [hc] at hds
      cases hd : List.mapM (fun x =>
          Formulas.lookupDenominators (Formulas.splitEvals vk F evals).advice.toArray
            (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
            ch.user ch.θ ch.β x.2 x.1.2.1)
          ((Formulas.splitEvals vk F evals).lookups.zip chunked) with
      | none => simp [hd] at hds
      | some dss =>
        have hds' : ds = dss.flatten.flatten := by simpa [hd] using hds.symm
        subst ds
        intro d hmem
        obtain ⟨x, hx, fss, hfss, fs, hfs, hdfs⟩ :=
          mem_flatten_of_mem_mapM_s _ _ hd d (by simpa [List.flatten_append] using hmem)
        exact hN ie hie chunked hc x.1 x.2 hx fss hfss fs hfs d hdfs

/-- `denominatorsOf` succeeds with non-zero entries whenever `identitiesOf` does and the
    denominators are known non-zero (`NoFailurePoint.denominators`). -/
theorem denominatorsOf_spec_of_identitiesOf_s (δ : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p))
    (ids : List (Option Nat × Fr p))
    (hN : DenominatorsNonzero F vk inst ch evals)
    (hid : Formulas.identitiesOf δ vk F inst ch evals = some ids) :
    ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds ∧ ∀ d ∈ ds, d ≠ 0 := by
  obtain ⟨ds, hds⟩ := denominatorsOf_exists_of_identitiesOf_s δ vk F inst ch evals ids hid
  exact ⟨ds, hds, denominatorsOf_nz_s hN hds⟩

/-- The honest parsed proof has a denominator list, and every entry is non-zero. -/
theorem denominatorsOf_honest_s (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) (hD : DeltaOf E C) :
    ∃ ds, Formulas.denominatorsOf vk F inst ch
        (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = some ds ∧
      ∀ d ∈ ds, d ≠ 0 := by
  have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = h.evals := by
    rw [hparse]
  have hN' : DenominatorsNonzero F vk inst ch
      (Abs.parse vk F (honestMsgs (P := P) h τ)).evals := by
    simpa [hev] using hN.denominators
  obtain ⟨ids, hid⟩ := identitiesOf_honest_s E H F vk τ inst h ch hk hI hN hD
  exact denominatorsOf_spec_of_identitiesOf_s E.delta vk F inst ch
    (Abs.parse vk F (honestMsgs (P := P) h τ)).evals ids hN' hid


theorem slotCommit_fixed (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (col : ℕ) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ)) (.fixed col) = some Q) :
    Q = commit (P := P) τ (C.fixedPoly col) := by
  simp only [Formulas.slotCommitment] at hsc
  have hlt : col < C.cs.numFixedColumns := by
    by_contra hge
    have hnone : vk.fixedCommitments[col]? = none :=
      Array.getElem?_eq_none (by rw [hk.fixedSize]; omega)
    simp [hnone] at hsc
  rw [hk.fixed col hlt] at hsc
  exact (Option.some.inj hsc).symm

theorem slotCommit_sigma (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (i : ℕ) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ)) (.sigma i) = some Q) :
    Q = commit (P := P) τ (C.sigmaPoly i) := by
  simp only [Formulas.slotCommitment] at hsc
  have hlt : i < C.cs.permutation.columns.size := by
    by_contra hge
    have hnone : vk.permutation.commitments[i]? = none :=
      Array.getElem?_eq_none (by
        have hc := hk.shape.trace.counts.2.1
        rw [hk.cs] at hc
        omega)
    simp [hnone] at hsc
  have hs := hk.sigma i hlt
  rw [hsc] at hs
  exact (Option.some.inj hs)

theorem slotCommit_instance (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof col : ℕ) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ)) (.instance_ proof col) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.instance_ proof col) Q)) := by
  simp only [Formulas.slotCommitment, slotPoly] at hsc ⊢
  split_ifs at hsc with hcond
  · have hQ := Option.some.inj hsc
    rw [← hQ]
    simp [commit, gsmul_zero]
    rfl

theorem slotCommit_anon (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (x : ℕ) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ)) (.anon x) = some Q) :
    False := by
  simp only [Formulas.slotCommitment] at hsc
  cases hsc

/-! ### S0: the honest messages have the key's schedule -/

/-- **S0. In words.** Under `KeyOf`, the honest messages have the kinds the key prescribes.
    **Hypotheses.** `KeyOf` (the counts of the key are the circuit's: `cs`, `degree`,
    `CountsAgree`, `PointSetsFixed`), `IdentitiesHold` (limbs: the key's number; evaluations: one
    per read; opening: one `q_i(x3)` per point set). **Does not say** anything about values.
    **Proof sketch.** Part by part: `commitReads` against `comPolys` (`vk.cs = C.cs`,
    `vk.csDegree = circDeg C`, `limbs`); `evalReads` against `evalsAt` (lengths: the committed
    filter, `adviceQueries`, `fixedEvals = openedFixedQueries`, `commitments.size`,
    `Σ_{i<k} (2 + [i+1<k]) = 3k − 1`, `n + 3` per lookup, trash); `openReads` against the
    opening (`honestSets … x` has `pointSetCount` sets: `PointSetsFixed` covers `x = 0`, and for
    `x ≠ 0` the grouping's count does not change when all points are scaled by `x`,
    `pointSetsAt_eq_count`). -/
theorem honestMsgs_schedule (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    (honestMsgs (P := P) h τ).map Msg.slot = schedule vk F := by
  -- Strategy: as in the docstring.  The committed polynomials correspond slot by slot to
  -- `ProtocolPlan.commitments`; the evaluations have the length of `evalReads`; the opening
  -- scalars have the key's point-set count via `PointSetsFixed` and `pointSetsAt_eq_count`.
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  -- Length of the committed polynomials: the commitments of the plan plus the limbs.
  have hcomlen : (comPolys C h).length =
      (ProtocolPlan.ofKey vk F).commitments.length + h.limbs.length := by
    -- Prove the two sides are built from the same four blocks.
    unfold comPolys ProtocolPlan.commitments
    rw [← hk.cs, hperm, hhelp]
    have hlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
    have hzip : ((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => e.2 + 1) = (helperCounts vk).map (fun n => n + 1) := by
      have hm := map_zip_range (xs := helperCounts vk) (f := fun n => n + 1)
      rw [hlen] at hm
      exact hm
    simp only [ProtocolPlan.ofKey, List.length_append, List.length_map, List.length_range,
      List.length_flatten, List.length_cons, List.length_nil, List.map_map,
      Function.comp_def, flatMap_len]
    rw [Midfall.Proofs.Algebra.Stages.lookupComs_length]
    have hsum := sum_map_succ_nat (helperCounts vk)
    rw [← hsum]
    rw [show ((List.range vk.cs.lookups.size).zip (helperCounts vk)).map
        (fun e => e.2 + 1) = (helperCounts vk).map (fun n => n + 1) from hzip]
    omega
  -- The number of evaluations is the schedule's.
  have hevlen : h.evals.length = evalCount vk F := by
    rw [hI.evals]
    exact evalsAt_length F vk C h ch.x hk.shape.trace.counts
  -- The number of opening scalars is the key's point-set count.
  have hqlen : h.qEvals.length = pointSetCount vk F := by
    obtain ⟨S, hS, hq, -⟩ := hI.opening
    obtain ⟨S0, hS0, hSlen⟩ := honestSets_length_of_some F vk ch.x hS
    have hpts : pointSetsAt vk F ch.x = some S0.2.size := by
      unfold pointSetsAt
      rw [hS0]
    have hcount : S.length = pointSetCount vk F := by
      rw [hSlen]
      exact pointSetsAt_eq_count (Or.inr hk.shape.pointSets) hpts
    have hlen : h.qEvals.length = S.length := by
      rw [hq]
      simp [groupedOf]
    rw [hlen, hcount]
  -- The slot list of `honestMsgs` is four blocks of one kind.
  have hmap : (honestMsgs (P := P) h τ).map Msg.slot =
      List.replicate (comPolys C h).length WireSlot.g1 ++
        List.replicate h.evals.length WireSlot.fr ++ [WireSlot.g1] ++
        List.replicate h.qEvals.length WireSlot.fr ++ [WireSlot.g1] := by
    unfold honestMsgs
    simp only [List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil,
      Msg.slot, List.map_const', List.map_replicate]
  have hcommit : (ProtocolPlan.ofKey vk F).commitments.length + quotientLimbs vk F =
      prefixCount vk F := by
    simpa [ProtocolPlan.ofKey] using protocolPlan_commit_length (P := P) (C := C) (N := N) vk F τ hk
  rw [hmap, hcomlen, hevlen, hqlen, hI.limbs, hcommit, schedule_eq]
  simp only [Midfall.Reference.Schedule.points, Midfall.Reference.Schedule.scalars, Midfall.Reference.Schedule.openReads, List.append_assoc]

/-- **S0'. In words.** On messages of the scheduled kinds, acceptance by the message-level
    verifier `verifyMsgs` is acceptance of their wire bytes by `Reference.verify`.
    **Hypotheses.** `EnvOk`, `PointSetsFixed` (from `KeyShape`). **Proof.** The right-to-left
    half of layer A's `verify_iff_scheduled`, with the messages themselves as witness. -/
theorem verify_of_verifyMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hF : PointSetsFixed vk F)
    (hms : ms.map Msg.slot = schedule vk F)
    (hv : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()) :
    verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok () :=
  (Abstract.verify_iff_scheduled E H F params vk hE hF inst (msgsWire E ms)).mpr
    ⟨ms, rfl, hms, hv⟩

/-! ### S1: the three steps and the pairing give `verifyMsgs` -/

/-- **S1. In words.** If the first half, the linearisation and the opening succeed on the
    messages, no byte is left, and the two points of the opening satisfy `τ·L = R`, then the
    message-level verifier accepts. **Hypotheses.** `SrsOf` (for the pairing). **Proof.**
    `prepareMsgs_ok_iff` (main package) assembles the run; `pairing_iff` (layer A, M9e) turns
    `τ·L = R` into the pairing check; then `verifyMsgs` unfolds. -/
theorem verifyMsgs_of_stages (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (hs : SrsOf (G₁ := G₁) τ params)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (qs : Array (VerifierQuery (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁))
    (hlin : linearizeAt E F vk inst tr alg = .ok qs)
    (hopen : openRun E F qs t₁ = .ok (g, t₂)) (hempty : t₂.assertEmpty = .ok ())
    (hpair : gsmul τ g.left.eval = g.right.eval) :
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  -- Strategy: (1) the run on messages returns `g`; (2) the check on `g` is `true`; (3) unfold.
  have hp : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g :=
    (prepareMsgs_ok_iff E H F vk inst ms g).mpr ⟨tr, alg, t₁, qs, t₂, hrun, hlin, hopen, hempty⟩
  have hc : DualMSM.check g params = true := (Abstract.pairing_iff τ params hs g).mpr hpair
  unfold verifyMsgs
  rw [hp]
  simp only [bind, Except.bind, hc, ↓reduceIte, pure, Except.pure]

open Midfall.Proofs.Algebra.Stages in
/-- The Reference's first half follows the typed walk for an arbitrary protocol plan `P` whose
    key facts `TraceKey` hold.  This is the `ProtocolPlan` form of `first_follows`. -/
theorem first_follows_ofKey (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (P : ProtocolPlan) (hp : p ≤ 2 ^ 256) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F P) (hni : inst.size < 2 ^ 31) :
    Midfall.Proofs.Algebra.Stages.Follows E H
      (fun v (b : Midfall.Proofs.Algebra.Stages.FirstReads (Fr p) G₁) =>
        b.pts.length + 2 = P.points.length ∧ b.evals.length = P.evals.length ∧
        b.user.length = P.challengePhases.flatten.length ∧
        ∀ o : Midfall.Proofs.Algebra.Stages.OpenReads (Fr p) G₁,
          v = (Midfall.Proofs.Algebra.Stages.traceOf P vk
              (Midfall.Proofs.Algebra.Stages.Reads.ofParts b o),
            Midfall.Proofs.Algebra.Stages.algebraOf P vk inst
              (Midfall.Proofs.Algebra.Stages.Reads.ofParts b o)))
      (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst))
      (Midfall.Proofs.Algebra.Stages.firstT E.g1 H P vk.transcriptRepr inst) := by
  -- Copy of `first_follows` with the plan replaced by `P` directly.
  unfold prepareUpToAlgebra firstT bodyT
  rw [← bind_assoc]
  refine Follows.bind (parseTrace_follows' hc hk inst) fun tr a ⟨h1, h2, h3⟩ => ?_
  rw [ite_eq_left hk.committed]
  dsimp only
  have h4 : (solCommitted : Array (Array G₁)).isEmpty = false := by simp [solCommitted]
  have h5 : ((solCommitted : Array (Array G₁))[0]?.map fun r => r.size).getD 0 = 1 := by
    simp [solCommitted]
  have h6 : (solInstances inst).size = 1 := by simp [solInstances]
  rw [h4, h5, h6, ite_eq_right Bool.false_ne_true, ← bind_pure (algebraT _ _ _ _)]
  refine Follows.bind (readAlgebra_follows' hp hc hk inst hni tr a h1 h3)
    fun alg b ⟨h7, h8, h9⟩ => Follows.pure ⟨h7, h8, ?_, fun o => ?_⟩
  · have h := (h9 ⟨0, 0, 1, 0, [], 0, 1⟩).1.user
    rw [← h2, ← h]
    rfl
  · obtain ⟨h10, h11⟩ := h9 o
    rw [h11, h3 _ h10]

/-! ### S2, S3, S4a: the three steps on honest messages -/

/-- **S2. In words.** On scheduled messages the first half of the run (the transcript walk up to
    the evaluations) succeeds. **Hypotheses.** `EnvOk`, `KeyOf` (`KeyShape`: the plan, the
    phases, the chunks), kinds = schedule, `inst.size < 2^31` (D9). **Does not say** what it
    read (`challenge_eq`, layer A, and S3). **Proof sketch.** `parseTrace` and `readAlgebra`
    read one message per scheduled slot; the only failures on proof data are decoding failures,
    excluded by `msgsWire` of decoded values and the codec laws (`schedWire_schedule`,
    `parseTrace_follows'`, `readAlgebra_follows'`); the key-data failures are excluded by
    `TraceKey`. -/
theorem firstHalf_ok (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyOf (P := P) C F τ N vk)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31) :
    ∃ tr alg t₁, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) := by
  -- Strategy: split the scheduled kinds into the first-half prefix and the opening suffix.
  -- On the prefix the typed walk `firstT` has a value (`Eats.first`), and `Follows` turns
  -- that into a successful Reference run (`first_follows_ofKey`).
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  have hkP : Midfall.Proofs.Algebra.Stages.TraceKey vk F P0 := hk.shape.trace
  have hks := schedule_prefix_kinds (P := P) (C := C) (N := N) (τ := τ) vk F hk
  let kinds := List.replicate (P0.commitments.length + P0.limbs) WireSlot.g1 ++
    List.replicate P0.evals.length WireSlot.fr
  have hms' : ms.map Msg.slot = kinds ++ openReads (pointSetCount vk F) := by
    rw [hms, Reference.schedule_eq, ← Reference.Schedule.commitReads_eq,
      ← Reference.Schedule.evalReads_eq, ← hks]
  let m1 := ms.take kinds.length
  let m2 := ms.drop kinds.length
  have hsplit : m1 ++ m2 = ms := List.take_append_drop kinds.length ms
  have hm1 : m1.map Msg.slot = kinds := by
    show (ms.take kinds.length).map Msg.slot = kinds
    rw [List.map_take, hms', List.take_left]
  have hfit : P0.advicePhases.length = P0.challengePhases.length := by
    simp [P0, ProtocolPlan.ofKey]
  have hEats := Midfall.Proofs.Algebra.Stages.Eats.first
    (g1 := E.g1) (H := H) (P := P0) hfit vk.transcriptRepr inst
  obtain ⟨a, st1, hrunT⟩ := hEats Bytes.empty m1 m2 hm1
  rw [hsplit] at hrunT
  have hff := first_follows_ofKey E H F vk inst P0 hE.small hE.codec hkP hni
  have hsame : Midfall.Proofs.Algebra.Stages.SameSponge E H
      (Transcript.initWithHash H (msgsWire E ms)) ⟨Bytes.empty, ms⟩ :=
    ⟨rfl, rfl, Bytes.empty, (ByteArray.empty_append (b := msgsWire E ms)).symm, rfl⟩
  obtain ⟨v, t', hrun, -, -⟩ := hff _ _ _ _ hsame hrunT
  exact ⟨v.1, v.2, t', hrun⟩

/-- **S3. In words.** On the honest messages the linearisation succeeds, and its queries are
    the honest claims at the key's points (`QueriesHonest`); the linearisation claim is true by
    the quotient identity at `x`. **Hypotheses.** `EnvOk`, `DeltaOf`, `KeyOf`, `IdentitiesHold`
    (evaluations true at `x`, the quotient identity at `z = x`), `NoFailurePoint` (`x^n ≠ 1`: the
    quotient identity applies at `x`; no zero LogUp denominator: `linearize` does not panic,
    `linearize_panics_iff`), `inst.size < 2^31`. **Proof sketch.** `challenge_eq` (layer A) makes
    the run's challenges `ch`; `linearize_ok`, `linCom_ok` and `linearizeVia_queries` (main
    package) give the queries with the read commitments and evaluations; the commitments read are
    the honest ones (`msgsWire` round-trip), the evaluations are `evalsAt … x`; layer A's
    `identitiesOf` agrees with `partiallyEvaluateIdentities` when no denominator is zero (the
    test of chapter A §8, to be proved); the linearisation value is `Lin(x)` by the quotient
    identity.
    **Status.** False as stated: `KeyOf` does not require queried fixed columns to be below
    `numFixedColumns`, nor every advice column to have a phase; a key with a fixed query at column
    `5` and `vk.fixedCommitments` of size `1` makes `collectQueries` fail at `verifier.rs:640`. -/
theorem linearize_ok (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N)
    (hE : EnvOk E F) (hd : DeltaOf E C) (hk : KeyOf (P := P) C F τ N vk)
    (hI : IdentitiesHold E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hN : NoFailurePoint E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E (honestMsgs (P := P) h τ)) =
      .ok ((tr, alg), t₁)) :
    ∃ qs, linearizeAt E F vk inst tr alg = .ok qs ∧
      QueriesHonest (P := P) F vk h inst (honestCh (P := P) H E F vk inst h τ) τ qs := by
  -- Strategy: as in the docstring.
  sorry

/-- **S4a. In words.** On honest queries the multi-open succeeds, reads the rest of the proof
    (`f_com`, the `q_i(x3)`, `π`) and leaves no byte; its two points are `[π(τ)]₁` and
    `[(Fin + x3·π − v)(τ)]₁` for the honest grouping `Γ` (`groupedOf`), the weights of `x1`, `x4`
    and the read `u_i`, and `x3` is no point of `Γ`. **Hypotheses.** As S3, and `QueriesHonest`.
    **Proof sketch.** The grouping succeeds and is `honestSets … x` (the queries have the key's
    slots and points, so `constructIntermediateSets` takes the same path as on the model queries;
    `IdentitiesHold.opening`); `x3Fresh` excludes the panic at `kzg/mod.rs:479`; then layer E's
    `phases_spec` strengthened as in proposal C10 (`DescribesRun` for the run's grouping, with
    `LabelsCover` true here: the only linear commitment is `Lin`, built with one label per term);
    the transcript after `x` holds exactly `openReads` (S0), so `assertEmpty` passes.
    **Status.** False as stated (concrete counterexamples in the report: `QueriesHonest` does not
    require well-formed linear term arrays, and `honestSets` returns unsorted point sets while
    `buildQ` sorts them by cardinality).  See `opening_stage_corrected`. -/
theorem opening_run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N)
    (hE : EnvOk E F) (hk : KeyOf (P := P) C F τ N vk)
    (hI : IdentitiesHold E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hN : NoFailurePoint E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E (honestMsgs (P := P) h τ)) =
      .ok ((tr, alg), t₁))
    (qs : Array (VerifierQuery (Fr p) G₁))
    (hq : QueriesHonest (P := P) F vk h inst (honestCh (P := P) H E F vk inst h τ) τ qs) :
    let ch := honestCh (P := P) H E F vk inst h τ
    ∃ (S : List (List (Fr p) × List (CommitmentReference (Fr p) Unit)))
      (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂ : Transcript),
      honestSets F vk ch.x = some S ∧
      openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () ∧
      let Γ := groupedOf (slotPoly (Cm := Unit) C h (linPoly F vk C h inst ch)) S
      let w1 := Opening.weight F E.field ch.x1
      let w4 := Opening.weight F E.field ch.x4
      ch.x3 ∉ Γ.allPts ∧
      g.left.eval = commit (P := P) τ h.piPoly ∧
      g.right.eval = commit (P := P) τ (Γ.fin w1 w4 h.fPoly + Polynomial.C ch.x3 * h.piPoly -
        Polynomial.C (Γ.v w1 w4 ch.x2 ch.x3 (fun i => h.qEvals.getD i 0))) := by
  -- Strategy: as in the docstring.
  sorry

/-- **Corrected opening-stage lemma** (proposal C25): with well-formed query commitments and the
    grouping and order of `buildQ` (`Grouped.ofRun`, sorted point sets), a successful run of the
    three phases described by `DescribesRun` has the two expected commitment points and leaves no
    byte.  Unlike `opening_run`, the honest polynomials are not attached to the unsorted raw
    `honestSets` order, and the linear commitment must satisfy `QueryCommitmentWF`. -/
theorem opening_stage_corrected (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (τ : Fr p) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N)
    (hE : EnvOk E F)
    (hI : IdentitiesHold E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hN : NoFailurePoint E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hni : inst.size < 2 ^ 31)
    (qs : Array (VerifierQuery (Fr p) G₁))
    (hq : QueriesHonest (P := P) F vk h inst (honestCh (P := P) H E F vk inst h τ) τ qs)
    (hwf : ∀ q ∈ qs.toList, QueryCommitmentWF (G₁ := G₁) q)
    (t₁ : Transcript) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (tA tB t₂ : Transcript)
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ = .ok (a, tA))
    (hb : (phaseB E.g1 E.field F a).run tA = .ok (b, tB))
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run tB = .ok (c, t₂))
    (hempty : t₂.assertEmpty = .ok ())
    (polys : Fin qs.size → Polynomial (Fr p))
    (Γ : Opening.Grouped p)
    (hΓsort : Γ = Opening.Grouped.ofRun (G₂ := G₂) (Gₜ := Gₜ) qs polys)
    (hdesc : Midfall.Security.Opening.DescribesRun (P := P) E.field F qs a b c τ N polys
      h.fPoly h.piPoly Γ)
    (hbx1 : a.x1 = (honestCh (P := P) H E F vk inst h τ).x1)
    (hbx2 : a.x2 = (honestCh (P := P) H E F vk inst h τ).x2)
    (hbx3 : b.x3 = (honestCh (P := P) H E F vk inst h τ).x3)
    (hbx4 : c.x4 = (honestCh (P := P) H E F vk inst h τ).x4)
    (hu : ∀ i : Fin Γ.m, b.qEvalsOnX3.getD i 0 = h.qEvals.getD i 0) :
    let ch := honestCh (P := P) H E F vk inst h τ
    ∃ (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂' : Transcript),
      openRun E F qs t₁ = .ok (g, t₂') ∧ t₂'.assertEmpty = .ok () ∧
      ch.x3 ∉ Γ.allPts ∧
      g.left.eval = commit (P := P) τ h.piPoly ∧
      g.right.eval = commit (P := P) τ (Γ.fin (Opening.weight F E.field ch.x1)
        (Opening.weight F E.field ch.x4) h.fPoly + Polynomial.C ch.x3 * h.piPoly -
        Polynomial.C (Γ.v (Opening.weight F E.field ch.x1) (Opening.weight F E.field ch.x4)
          ch.x2 ch.x3 (fun i => h.qEvals.getD i 0))) := by
  -- Unfold `openRun` to its three phases; `EnvOk` says the dummy-query pass is off.
  have ha' : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ = .ok (a, tA) := by
    simpa [hE.dummy] using ha
  have hopen : openRun E F qs t₁ = .ok (c.dual, t₂) := by
    unfold openRun Pcs.kzg Midfall.Halo2.multiPrepare
    rw [hE.dummy]
    change (((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs) >>=
        fun a => (phaseB E.g1 E.field F a) >>=
        fun b => (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b) >>=
        fun c => pure c.dual).run t₁) = .ok (c.dual, t₂)
    rw [StateT.run_bind, ha']
    change (((phaseB E.g1 E.field F a) >>=
        fun b => (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b) >>=
        fun c => pure c.dual).run tA) = .ok (c.dual, t₂)
    rw [StateT.run_bind, hb]
    change (((phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b) >>=
        fun c => pure c.dual).run tB) = .ok (c.dual, t₂)
    rw [StateT.run_bind, hc]
    simp only [StateT.run_pure]
    rfl
  obtain ⟨-, -, -, hx3, hL, hR⟩ := hdesc
  refine ⟨c.dual, t₂, hopen, hempty, ?_, ?_, ?_⟩
  · rw [hbx3] at hx3
    exact hx3
  · exact hL
  · -- Rewrite the run's `x3` and its `u` vector to the honest ones.
    have hru : Midfall.Security.Opening.runU b Γ.m =
        fun i : Fin Γ.m => h.qEvals.getD (i : ℕ) 0 := funext hu
    rw [hbx1, hbx2, hbx3, hbx4, hru] at hR
    exact hR

/-! ### S4b: honest opening polynomials make the pairing equation hold -/

/-- A finite set of roots: its vanishing polynomial divides. -/
theorem vanish_dvd_of_roots (s : Finset (Fr p)) (f : Polynomial (Fr p))
    (hf : ∀ z ∈ s, f.eval z = 0) : Opening.Grouped.vanish s ∣ f := by
  -- Strategy: the factors `X − z` are pairwise coprime and each divides `f` (a root).
  unfold Opening.Grouped.vanish
  refine Finset.prod_dvd_of_coprime ?_ fun z hz => Polynomial.dvd_iff_isRoot.mpr (hf z hz)
  exact fun a _ b _ hab => Polynomial.pairwise_coprime_X_sub_C (fun _ _ h => h) hab

/-- Exact division by a vanishing polynomial, evaluated off the set:
    `(f /ₘ Z_s)(z) = f(z) / Z_s(z)` when `Z_s ∣ f` and `z ∉ s`. -/
theorem eval_divByMonic_vanish (s : Finset (Fr p)) (f : Polynomial (Fr p))
    (hd : Opening.Grouped.vanish s ∣ f) {z : Fr p} (hz : z ∉ s) :
    (Polynomial.divByMonic f (Opening.Grouped.vanish s)).eval z =
      f.eval z / (Opening.Grouped.vanish s).eval z := by
  -- Strategy: `f = Z·(f /ₘ Z)` (the remainder is zero), evaluate, divide by `Z(z) ≠ 0`.
  have hm := Opening.Grouped.vanish_monic s
  have hmod : f %ₘ Opening.Grouped.vanish s = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hd
  have hsplit := Polynomial.modByMonic_add_div f (Opening.Grouped.vanish s)
  rw [hmod, zero_add] at hsplit
  have hne := Opening.Grouped.eval_vanish_ne_zero (p := p) hz
  conv_rhs => rw [← hsplit]
  rw [Polynomial.eval_mul, mul_div_cancel_left₀ _ hne]

/-- **S4b. In words.** For any grouping `Γ` whose claims are true, if `x3` is no point of `Γ`
    and the opening data is honest (`u_i = q_i(x3)`, `f = Σ_i x2^i·(q_i − r_i)/Z_{S_i}`,
    `π = (Fin − v)/(X − x3)`), then the two points `L = [π(τ)]₁` and
    `R = [(Fin + x3·π − v)(τ)]₁` satisfy `τ·L = R`.
    **Hypotheses.** True claims (`hval`), `x3 ∉ T` (`hx3`), the three honest equalities.
    **Does not say** that the run's two points are these (S4a).
    **Proof.** (1) `Z_{S_i}` divides `q_i − r_i` (every point of `S_i` is a root: `eval_q`,
    `eval_r_of_mem`); (2) so `f(x3) = fEval(u)` (`eval_divByMonic_vanish`); (3) so
    `Fin(x3) = v`, hence `X − x3` divides `Fin − v` and `Fin − v = (X − x3)·π`; (4) evaluate at
    `τ`: `(Fin + x3·π − v)(τ) = τ·π(τ)`, and `commit_C_mul`, `commit_eq_iff` conclude. -/
theorem opening_algebra (Γ : Opening.Grouped p) (w1 w4 : ℕ → Fr p) (x2 x3 τ : Fr p)
    (u : Fin Γ.m → Fr p) (fp wp : Polynomial (Fr p))
    (hval : ∀ i j z, Γ.val i j z = (Γ.poly i j).eval z) (hx3 : x3 ∉ Γ.allPts)
    (hu : ∀ i, u i = (Γ.q w1 i).eval x3)
    (hf : fp = ∑ i : Fin Γ.m, Polynomial.C (x2 ^ (i : ℕ)) *
      Polynomial.divByMonic (Γ.q w1 i - Γ.r w1 i) (Opening.Grouped.vanish (Γ.pts i)))
    (hw : wp = Polynomial.divByMonic (Γ.fin w1 w4 fp - Polynomial.C (Γ.v w1 w4 x2 x3 u))
      (Polynomial.X - Polynomial.C x3)) :
    gsmul τ (commit (P := P) τ wp) =
      commit (P := P) τ (Γ.fin w1 w4 fp + Polynomial.C x3 * wp -
        Polynomial.C (Γ.v w1 w4 x2 x3 u)) := by
  -- Step 1: every `q_i − r_i` vanishes on `S_i`.
  have hdvd : ∀ i, Opening.Grouped.vanish (Γ.pts i) ∣ Γ.q w1 i - Γ.r w1 i := fun i =>
    vanish_dvd_of_roots _ _ fun z hz => by
      rw [Polynomial.eval_sub, Γ.eval_q, Γ.eval_r_of_mem w1 i hz, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [hval]
  have hxi : ∀ i, x3 ∉ Γ.pts i := fun i hm => hx3 (Γ.pts_subset i hm)
  -- Step 2: `f(x3) = fEval(u)`.
  have hfe : fp.eval x3 = Γ.fEval w1 x2 x3 u := by
    rw [hf, Polynomial.eval_finsetSum]
    unfold Opening.Grouped.fEval
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_divByMonic_vanish _ _ (hdvd i) (hxi i),
      Polynomial.eval_sub, hu i, mul_div_assoc]
  -- Step 3: `Fin(x3) = v`, so `Fin − v = (X − x3)·π`.
  have hroot : (Γ.fin w1 w4 fp - Polynomial.C (Γ.v w1 w4 x2 x3 u)).IsRoot x3 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    unfold Opening.Grouped.fin Opening.Grouped.v
    rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hfe]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, hu i]
  have hmul := (Polynomial.mul_divByMonic_eq_iff_isRoot).mpr hroot
  rw [← hw] at hmul
  -- Step 4: evaluate at `τ`.
  have hτ := congrArg (Polynomial.eval τ) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at hτ
  rw [← Opening.commit_C_mul, Opening.commit_eq_iff]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C]
  linear_combination hτ

/-! ### T2 -/

/-- **T2, verifier-side completeness, in the form of proposal C11.**
    * In words: take honest polynomials for a circuit whose identities hold at the challenges the
      hash chain derives from their messages, and challenges off the verifier's failure points;
      then the Reference verifier accepts the wire bytes of their messages.
    * Hypotheses: those of `Statements.VerifierComplete` (`EnvOk`, `DeltaOf`, `SrsOf`, `KeyOf`,
      the identities, no failure point), with the two predicates also reading `E`, `F`, `vk`
      (and `inst` for the failure points), and `inst.size < 2^31` (D9), as C11 proposes.
    * Does not say: that a satisfying assignment gives such polynomials (the prover); anything
      about the frozen `Statements.VerifierComplete`, which no definition can make true
      (chapter T2 §1).
    * Proof: S0 (schedule), then S2, S3, S4a, S4b give the run and `τ·L = R`, S1 gives
      `verifyMsgs`, S0' gives `verify`. -/
theorem verifierComplete' (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (C : Circuit (Fr p)) (inst : Array (Fr p)) (h : Honest C N) :
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    inst.size < 2 ^ 31 →
    IdentitiesHold E F vk h (Abstract.Abs.challenges H E F vk inst (honestMsgs (P := P) h τ))
      inst →
    NoFailurePoint E F vk h (Abstract.Abs.challenges H E F vk inst (honestMsgs (P := P) h τ))
      inst →
      verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E (honestMsgs (P := P) h τ)) = .ok () := by
  -- Strategy: as in the docstring; the stages are composed in run order.
  intro hE hd hs hk hni hI hN
  have hsched := honestMsgs_schedule E F τ vk inst h _ hk hI hN
  obtain ⟨tr, alg, t₁, hrun⟩ := firstHalf_ok (P := P) E H F τ vk inst _ hE hk hsched hni
  obtain ⟨qs, hlin, hq⟩ := linearize_ok E H F τ vk inst h hE hd hk hI hN hni tr alg t₁ hrun
  obtain ⟨S, g, t₂, hS, hopen, hempty, hx3, hL, hR⟩ :=
    opening_run (G₂ := G₂) (Gₜ := Gₜ) E H F τ vk inst h hE hk hI hN hni tr alg t₁ hrun qs hq
  refine verify_of_verifyMsgs E H F params vk inst _ hE hk.shape.pointSets hsched ?_
  refine verifyMsgs_of_stages E H F params vk τ inst _ hs tr alg t₁ qs g t₂ hrun hlin hopen
    hempty ?_
  -- The pairing step: S4b on the honest grouping, with the honest opening data.
  obtain ⟨S', hS', hqE, hfP, hpP⟩ := hI.opening
  rw [hS] at hS'
  cases hS'
  rw [hL, hR]
  refine opening_algebra _ _ _ _ _ τ _ h.fPoly h.piPoly (fun _ _ _ => rfl) hx3 ?_ hfP ?_
  · intro i
    simp only [hqE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  · exact hpP

end Midfall.Security.Completeness
