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
    in the key's order and with the key's slots (C35), each commitment is `[f(τ)]₁` of the honest
    polynomial `f` of its slot (`slotPoly`, with the linearisation polynomial for the linear
    commitment), and each value is `f` at the query's point.  Also requires every commitment to
    be well formed (C26). -/
def QueriesHonest (F : Features) (vk : VerifyingKey (Fr p) G₁) (h : Honest C N)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) : Prop :=
  qs.toList.map (·.point) = (queryShape vk F).map (fun s => vk.domain.rotateOmega ch.x s.2) ∧
  qs.toList.map (fun q => slotOf q.commitment) =
    (queryShape vk F).map (fun s => s.1) ∧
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


open Polynomial
open Midfall.Security.Opening

theorem claimsOf_getElem_all {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (h : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    {i : ℕ} {s : QueryShape}
    (hs : (queryShape vk F)[i]? = some s) :
    ∃ c, claims[i]? = some c ∧ c.1 = vk.domain.rotateOmega x s.2 ∧
      (match s.1 with
       | none => (s.2 == Rotation.cur) = true ∧
           c = (vk.domain.rotateOmega x s.2, linCom, linEval)
       | some slot => Formulas.slotCommitment vk F pr slot = some c.2.1 ∧
                      Formulas.slotEval vk F pr.evals slot s.2 = some c.2.2) := by
  unfold Formulas.claimsOf at h
  have hm := Midfall.Security.Assembly.mapM_option_get? (queryShape vk F) h
  obtain ⟨hi, hsi⟩ := List.getElem?_eq_some_iff.mp hs
  have hget := hm.2 i hi
  rw [hsi] at hget
  have hic : i < claims.length := by rw [← hm.1]; exact hi
  let c : Fr p × G₁ × Fr p := claims[i]'hic
  have hc : claims[i]? = some c := List.getElem?_eq_getElem hic
  rw [hc] at hget
  cases hss : s.1 with
  | none =>
      simp only [hss] at hget
      by_cases hrot : (s.2 == Rotation.cur) = true
      · simp only [hrot, ite_true, Option.some.injEq] at hget
        have hce : c = (vk.domain.rotateOmega x s.2, linCom, linEval) := hget.symm
        refine ⟨c, hc, ?_, ?_⟩
        · rw [hce]
        · exact ⟨hrot, hce⟩
      · simp [hrot] at hget
  | some slot =>
      simp only [hss] at hget
      cases hcom : Formulas.slotCommitment vk F pr slot with
      | none => rw [hcom] at hget; simp at hget
      | some q =>
          rw [hcom] at hget
          cases hev : Formulas.slotEval vk F pr.evals slot s.2 with
          | none => rw [hev] at hget; simp at hget
          | some e =>
              rw [hev] at hget
              simp only [bind, Option.bind, pure, Option.some.injEq] at hget
              have hce : c = (vk.domain.rotateOmega x s.2, q, e) := hget.symm
              simp only [hss]
              refine ⟨c, hc, ?_, ?_⟩
              · rw [hce]
              · rw [hce]
                exact ⟨hcom, hev⟩




/-- `adviceCommitOrder` and the verifier's `adviceReadOrder` are the same order. -/
theorem adviceCommitOrder_eq_readOrder (cs : ConstraintSystem (Fr p)) :
    adviceCommitOrder cs = adviceReadOrder cs := rfl


/-- The element of a list found by `findIdx?`, together with its image under a map. -/
theorem getElem?_map_of_findIdx? {α β : Type} (l : List α) (p : α → Bool) (f : α → β) {i : Nat}
    (h : l.findIdx? p = some i) :
    ∃ x, l[i]? = some x ∧ p x = true ∧ (l.map f)[i]? = some (f x) := by
  obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨l[i], List.getElem?_eq_getElem hi, hp, ?_⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- Mapping a flatMap is flatMapping the composed map. -/
theorem flatMap_map_eq_map_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → γ) :
    xs.flatMap (fun x => (f x).map g) = (xs.flatMap f).map g := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp only [List.flatMap_cons, List.map_append, ih]

/-- Accessing a block of a `flatMap` at its offset. -/
theorem flatMap_getElem?_take {α β : Type} (L : List α) (B : α → List β) :
    ∀ (i : ℕ) (hi : i < L.length) (j : ℕ) (hj : j < (B (L[i]'hi)).length),
      (L.flatMap B)[((L.take i).map fun a => (B a).length).sum + j]? =
        (B (L[i]'hi))[j]? := by
  intro i
  induction L generalizing i with
  | nil => intro hi; simp at hi
  | cons a t ih =>
    intro hi j hj
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
        List.flatMap_cons]
      change (B a ++ List.flatMap B t)[j]? = (B a)[j]?
      rw [List.getElem?_append_left (by simpa using hj)]
    | succ i' =>
      have hi' : i' < t.length := by simpa using hi
      have hrec := ih i' hi' j hj
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatMap_cons]
      have hlen : (B a).length ≤ (B a).length + ((t.take i').map fun a => (B a).length).sum + j := by omega
      rw [List.getElem?_append_right hlen]
      have hsub : (B a).length + ((t.take i').map fun a => (B a).length).sum + j -
          (B a).length = ((t.take i').map fun a => (B a).length).sum + j := by omega
      rw [hsub]
      exact hrec

theorem comPolys_prod_getElem? (h : Honest C N) {i : ℕ} (hi : i < permSetsOf C) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + i]? =
      some (h.prod i) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right
    (l₁ := (adviceCommitOrder C.cs).map h.advice) (by simp [List.length_map]; omega)]
  have hidx1 : (adviceCommitOrder C.cs).length + C.cs.lookups.size + i -
      ((adviceCommitOrder C.cs).map h.advice).length =
      C.cs.lookups.size + i := by simp [List.length_map]; omega
  rw [hidx1]
  rw [List.getElem?_append_right
    (l₁ := List.map h.mult (List.range C.cs.lookups.size)) (by simp [List.length_map])]
  have hidx2 : C.cs.lookups.size + i -
      (List.map h.mult (List.range C.cs.lookups.size)).length = i := by simp [List.length_map]
  rw [hidx2]
  rw [List.getElem?_append_left (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simpa using hi)]
  simp [List.getElem?_map, List.getElem?_range hi]

theorem zip_range_flatMap_succ_length (ns : List ℕ)
    (F : ℕ → ℕ → (Fr p)[X]) (G : ℕ → (Fr p)[X]) :
    ((((List.range ns.length).zip ns).flatMap fun e =>
        (List.range e.2).map (F e.1) ++ [G e.1])).length = (ns.map (· + 1)).sum := by
  rw [List.length_flatMap]
  have hmap : (((List.range ns.length).zip ns).map fun e =>
      ((List.range e.2).map (F e.1) ++ [G e.1]).length) = ns.map (· + 1) := by
    have h := map_zip_range (xs := ns) (f := fun n => n + 1)
    rw [← h]
    apply List.map_congr_left
    intro e _
    simp [List.length_append, List.length_map, List.length_range]
  rw [hmap]

theorem zip_range_block_take_sum (ns : List ℕ)
    (F : ℕ → ℕ → (Fr p)[X]) (G : ℕ → (Fr p)[X]) :
    ∀ (l : ℕ), l ≤ ns.length →
      ((((List.range ns.length).zip ns).take l).map fun e =>
          ((List.range e.2).map (F e.1) ++ [G e.1]).length).sum =
        ((ns.take l).map (· + 1)).sum := by
  intro l
  induction l generalizing ns with
  | zero => intro _; simp
  | succ l ih =>
    intro hl
    cases ns with
    | nil => simp at hl
    | cons a t =>
      have hl' : l ≤ t.length := by simpa using hl
      have hzip : (List.range (a :: t).length).zip (a :: t) =
          (0, a) :: (((List.range t.length).zip t).map (Prod.map Nat.succ id)) := by
        simp only [List.length_cons, List.range_succ_eq_map, List.zip_cons_cons]
        rw [List.zip_map_left]
      rw [hzip]
      have htake : ((0, a) :: (((List.range t.length).zip t).map
          (Prod.map Nat.succ id))).take (l + 1) =
          (0, a) :: ((((List.range t.length).zip t).map
            (Prod.map Nat.succ id)).take l) := by
        simp
      rw [htake]
      rw [List.map_cons, List.sum_cons]
      have hhead : ((List.range a).map (F 0) ++ [G 0]).length = a + 1 := by
        simp [List.length_append, List.length_map, List.length_range]
      rw [hhead]
      have htail : ((((List.range t.length).zip t).map
          (Prod.map Nat.succ id)).take l).map (fun e =>
            ((List.range e.2).map (F e.1) ++ [G e.1]).length) =
          (((List.range t.length).zip t).take l).map (fun e =>
            ((List.range e.2).map (F e.1) ++ [G e.1]).length) := by
        rw [← List.map_take, List.map_map]
        apply List.map_congr_left
        intro e _
        simp [Function.comp_def, Prod.map, List.length_append, List.length_map,
          List.length_range]
      rw [htail, ih t hl']
      simp [List.take_succ_cons, List.map_cons, List.sum_cons]

theorem comPolys_helper_getElem? (h : Honest C N) {l j : ℕ}
    (hl : l < C.cs.lookups.size)
    (hj : j < (helperCountsOf C).getD l 0) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + j]? = some (h.helper l j) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  have hhcLen : (helperCountsOf C).length = C.cs.lookups.size := by simp [helperCountsOf]
  have hl' : l < (helperCountsOf C).length := by omega
  have hgd : (helperCountsOf C).getD l 0 = (helperCountsOf C)[l]'hl' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; rfl
  have hjget : j < (helperCountsOf C)[l]'hl' := by rwa [← hgd]
  have hjlt : j < ((helperCountsOf C)[l]'hl').succ := by omega
  let L := (List.range C.cs.lookups.size).zip (helperCountsOf C)
  have hLlen : l < L.length := by
    simp [L, List.length_zip, hhcLen]
    exact hl
  have hLget : L[l]'hLlen = (l, (helperCountsOf C)[l]'hl') := by
    simp [L, List.getElem_zip]
  let B : ℕ × ℕ → List (Polynomial (Fr p)) := fun e =>
    (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]
  have hblockLen : (B (L[l]'hLlen)).length = ((helperCountsOf C)[l]'hl') + 1 := by
    rw [hLget]
    simp [B, List.length_append, List.length_map, List.length_range]
  have hjblk : j < (B (L[l]'hLlen)).length := by rw [hblockLen]; exact hjlt
  have hflat := flatMap_getElem?_take L B l hLlen j hjblk
  have hflat' : (L.flatMap B)[((L.take l).map fun a => (B a).length).sum + j]? =
      some (h.helper l j) := by
    rw [hflat, hLget]
    simp only [B]
    rw [List.getElem?_append_left (by simp [List.length_map, List.length_range]; exact hjget)]
    simp [List.getElem?_map, List.getElem?_range, hjget]
  have hsumTake : (((L.take l).map fun a => (B a).length).sum) =
      ((helperCountsOf C).take l |>.map (· + 1)).sum := by
    have h := zip_range_block_take_sum (helperCountsOf C) (fun l j => h.helper l j) h.acc l
      (by omega)
    simpa [L, B, hhcLen] using h
  rw [List.getElem?_append_right (l₁ := List.map h.advice (adviceCommitOrder C.cs))
    (by simp [List.length_map]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simp [List.length_map, List.length_range]; omega)]
  have hidx : (adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + j -
          (List.map h.advice (adviceCommitOrder C.cs)).length -
        (List.map h.mult (List.range C.cs.lookups.size)).length -
      (List.map h.prod (List.range (permSetsOf C))).length =
      ((L.take l).map fun a => (B a).length).sum + j := by
    rw [hsumTake]
    simp only [List.length_map, List.length_range]
    omega
  obtain ⟨hgetBound, -⟩ := List.getElem?_eq_some_iff.mp hflat'
  rw [hidx]
  rw [List.getElem?_append_left hgetBound]
  exact hflat'

theorem comPolys_acc_getElem? (h : Honest C N) {l : ℕ}
    (hl : l < C.cs.lookups.size) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + (helperCountsOf C).getD l 0]? =
      some (h.acc l) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  have hhcLen : (helperCountsOf C).length = C.cs.lookups.size := by simp [helperCountsOf]
  have hl' : l < (helperCountsOf C).length := by omega
  have hgd : (helperCountsOf C).getD l 0 = (helperCountsOf C)[l]'hl' := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']; rfl
  rw [hgd]
  let n := (helperCountsOf C)[l]'hl'
  let L := (List.range C.cs.lookups.size).zip (helperCountsOf C)
  have hLlen : l < L.length := by
    simp [L, List.length_zip, hhcLen]
    exact hl
  have hLget : L[l]'hLlen = (l, n) := by
    simp [L, List.getElem_zip, n]
  let B : ℕ × ℕ → List (Polynomial (Fr p)) := fun e =>
    (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]
  have hblockLen : (B (L[l]'hLlen)).length = n + 1 := by
    rw [hLget]
    simp [B, List.length_append, List.length_map, List.length_range, n]
  have hjblk : n < (B (L[l]'hLlen)).length := by rw [hblockLen]; omega
  have hflat := flatMap_getElem?_take L B l hLlen n hjblk
  have hflat' : (L.flatMap B)[((L.take l).map fun a => (B a).length).sum + n]? =
      some (h.acc l) := by
    rw [hflat, hLget]
    simp only [B]
    have hleft : (List.map (h.helper l) (List.range n)).length = n := by
      simp [List.length_map, List.length_range]
    rw [List.getElem?_append_right (by omega)]
    have hsub : n - (List.map (h.helper l) (List.range n)).length = 0 := by omega
    rw [hsub]
    simp
  have hsumTake : (((L.take l).map fun a => (B a).length).sum) =
      ((helperCountsOf C).take l |>.map (· + 1)).sum := by
    have h := zip_range_block_take_sum (helperCountsOf C) (fun l j => h.helper l j) h.acc l
      (by omega)
    simpa [L, B, hhcLen] using h
  rw [List.getElem?_append_right (l₁ := List.map h.advice (adviceCommitOrder C.cs))
    (by simp [List.length_map]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simp [List.length_map, List.length_range]; omega)]
  have hidx : (adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).take l |>.map (· + 1)).sum + n -
          (List.map h.advice (adviceCommitOrder C.cs)).length -
        (List.map h.mult (List.range C.cs.lookups.size)).length -
      (List.map h.prod (List.range (permSetsOf C))).length =
      ((L.take l).map fun a => (B a).length).sum + n := by
    rw [hsumTake]
    simp only [List.length_map, List.length_range]
    omega
  obtain ⟨hgetBound, -⟩ := List.getElem?_eq_some_iff.mp hflat'
  rw [hidx]
  rw [List.getElem?_append_left hgetBound]
  exact hflat'

theorem comPolys_trash_getElem? (h : Honest C N) {i : ℕ} (hi : i < C.cs.trashcans.size) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).map (· + 1)).sum + i]? = some (h.trash i) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  have hhcLen : (helperCountsOf C).length = C.cs.lookups.size := by simp [helperCountsOf]
  have hlenH : (((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap fun e =>
      (List.range e.2).map (fun j => h.helper e.1 j) ++ [h.acc e.1]).length =
      ((helperCountsOf C).map (· + 1)).sum := by
    have := zip_range_flatMap_succ_length (helperCountsOf C) (fun l j => h.helper l j) h.acc
    rw [hhcLen] at this
    exact this
  have hlenH' : ((helperCountsOf C).map (· + 1)).sum =
      (helperCountsOf C).sum + (helperCountsOf C).length := sum_map_succ_nat _
  rw [List.getElem?_append_right (l₁ := List.map h.advice (adviceCommitOrder C.cs))
    (by simp; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right (l₁ := List.map h.prod (List.range (permSetsOf C)))
    (by simp [List.length_map, List.length_range]; omega)]
  rw [List.getElem?_append_right
    (l₁ := ((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap fun e =>
      (List.range e.2).map (fun j => h.helper e.1 j) ++ [h.acc e.1])
    (by simp [List.length_map, List.length_range, hlenH]; omega)]
  have hidx : (adviceCommitOrder C.cs).length + C.cs.lookups.size + permSetsOf C +
        ((helperCountsOf C).map (· + 1)).sum + i -
          (List.map h.advice (adviceCommitOrder C.cs)).length -
        (List.map h.mult (List.range C.cs.lookups.size)).length -
      (List.map h.prod (List.range (permSetsOf C))).length -
    (((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap fun e =>
      (List.range e.2).map (fun j => h.helper e.1 j) ++ [h.acc e.1]).length = i := by
    rw [hlenH]
    simp only [List.length_map, List.length_range]
    omega
  rw [hidx]
  rw [List.getElem?_append_left (l₁ := List.map h.trash (List.range C.cs.trashcans.size))
    (by simpa using hi)]
  simp [List.getElem?_map, List.getElem?_range hi]

theorem slotCommit_trash (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof i : ℕ) (hi : i < C.cs.trashcans.size) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.trash proof i) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.trash proof i) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [← sum_map_succ_nat (helperCounts vk)] at hget
  rw [hlen, hlen2, ← hperm, ← hhelp] at hget
  have hcom := comPolys_trash_getElem? h hi
  rw [hcom] at hget
  have hfeq : a = h.trash i := (Option.some.inj hget).symm
  rw [hfeq] at hQ
  exact hQ.symm

theorem slotCommit_lookupHelper (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof l j : ℕ) (hl : l < C.cs.lookups.size)
    (hj : j < (helperCountsOf C).getD l 0) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.lookupHelper proof l j) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.lookupHelper proof l j) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [hlen, hlen2, ← hperm, ← hhelp, ← List.map_take] at hget
  have hcom := comPolys_helper_getElem? h hl hj
  rw [hcom] at hget
  have hfeq : a = h.helper l j := (Option.some.inj hget).symm
  rw [hfeq] at hQ
  exact hQ.symm

theorem slotCommit_lookupAcc (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof l : ℕ) (hl : l < C.cs.lookups.size) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.lookupAcc proof l) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.lookupAcc proof l) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [hlen, hlen2, ← hperm, ← hhelp, ← List.map_take, ← List.getD_eq_getElem?_getD] at hget
  have hcom := comPolys_acc_getElem? h hl
  rw [hcom] at hget
  have hfeq : a = h.acc l := (Option.some.inj hget).symm
  rw [hfeq] at hQ
  exact hQ.symm

theorem slotCommit_permProduct (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof i : ℕ) (hi : i < permSetsOf C) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.permProduct proof i) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.permProduct proof i) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  have hlen2 : vk.cs.lookups.size = C.cs.lookups.size := by rw [hk.cs]
  rw [hlen, hlen2] at hget
  have hcom := comPolys_prod_getElem? h hi
  rw [hcom] at hget
  have ha : a = h.prod i := (Option.some.inj hget).symm
  rw [← hQ, ha]

/-- At an advice position, `comPolys` reads the honest advice polynomial. -/
theorem comPolys_advice_getElem? (h : Honest C N) {a : ℕ}
    (ha : a < (adviceCommitOrder C.cs).length) :
    (comPolys C h)[a]? = some (h.advice ((adviceCommitOrder C.cs)[a])) := by
  unfold comPolys
  have hpref : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hpref]
  simp only [List.append_assoc]
  rw [List.getElem?_append_left (l₁ := (adviceCommitOrder C.cs).map h.advice)
    (by simpa using ha)]
  simp [List.getElem?_map, List.getElem?_eq_getElem ha]

/-- Direct index formula for the advice block of `comPolys`. -/
theorem comPolys_advice_getElem?_map (h : Honest C N) {a : ℕ}
    (ha : a < (adviceCommitOrder C.cs).length) :
    (comPolys C h)[a]? = some (h.advice ((adviceCommitOrder C.cs)[a])) :=
  comPolys_advice_getElem? h ha

theorem comPolys_mult_getElem? (h : Honest C N) {l : ℕ} (hl : l < C.cs.lookups.size) :
    (comPolys C h)[(adviceCommitOrder C.cs).length + l]? = some (h.mult l) := by
  unfold comPolys
  have hadv : (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) =
      (adviceCommitOrder C.cs).map h.advice := by
    rw [adviceCommitOrder]
    exact flatMap_map_eq_map_flatMap _ _ _
  rw [hadv]
  simp only [List.append_assoc]
  rw [List.getElem?_append_right
    (l₁ := (adviceCommitOrder C.cs).map h.advice) (by simp)]
  have hidx : (adviceCommitOrder C.cs).length + l -
      ((adviceCommitOrder C.cs).map h.advice).length = l := by simp
  rw [hidx]
  rw [List.getElem?_append_left (l₁ := List.map h.mult (List.range C.cs.lookups.size))
    (by simpa using hl)]
  simp [List.getElem?_map, List.getElem?_range hl]

theorem slotCommit_lookupM (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof l : ℕ) (hl : l < C.cs.lookups.size) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.lookupM proof l) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.lookupM proof l) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, a, hget, hQ⟩ := hsc
  have hlen : (adviceReadOrder vk.cs).length = (adviceCommitOrder C.cs).length := by
    rw [hk.cs, ← adviceCommitOrder_eq_readOrder C.cs]
  rw [hlen] at hget
  have hcom := comPolys_mult_getElem? h hl
  rw [hcom] at hget
  have ha : a = h.mult l := (Option.some.inj hget).symm
  rw [← hQ, ha]

theorem slotCommit_advice (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (proof col : ℕ) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F (Abs.parse vk F (honestMsgs (P := P) h τ))
      (.advice proof col) = some Q) :
    Q = commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) (.onePiece (.advice proof col) Q)) := by
  rw [parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN] at hsc
  simp [Formulas.slotCommitment, slotPoly] at hsc ⊢
  obtain ⟨hproof, hbind⟩ := hsc
  cases hpos : Formulas.adviceCommitPos vk.cs col with
  | none => simp [hpos] at hbind
  | some a =>
    simp only [hpos, Option.bind_some] at hbind
    cases hget : (comPolys C h)[a]? with
    | none => simp [hget] at hbind
    | some f =>
      simp only [hget, Option.map_some, Option.some.injEq] at hbind
      have hpos' : (adviceCommitOrder C.cs).findIdx? (fun i => i == col) = some a := by
        have hpos0 : (adviceReadOrder C.cs).findIdx? (fun i => i == col) = some a := by
          rw [hk.cs] at hpos
          simpa [Formulas.adviceCommitPos] using hpos
        rwa [adviceCommitOrder_eq_readOrder]
      obtain ⟨x, hxget, hpx, -⟩ := getElem?_map_of_findIdx? (adviceCommitOrder C.cs)
        (fun i => i == col) h.advice hpos'
      have hxlt : a < (adviceCommitOrder C.cs).length :=
        (List.findIdx?_eq_some_iff_getElem.mp hpos').1
      have hxcol : x = col := by simpa using hpx
      have hcom := comPolys_advice_getElem? h hxlt
      rw [List.getElem?_eq_getElem hxlt] at hxget
      have hxeq : (adviceCommitOrder C.cs)[a] = x := Option.some.inj hxget
      rw [hxeq, hxcol] at hcom
      rw [hget] at hcom
      have hf : f = h.advice col := Option.some.inj hcom
      rw [← hbind, hf]

theorem rotateOmega_value_int (d : EvaluationDomain (Fr p)) (x : Fr p) (r : Rotation) :
    d.rotateOmega x (.value r.int) = d.rotateOmega x r := by
  rfl

theorem mapIdx_flatten_eq_zip {α : Type} (g : ℕ → ℕ → List α) :
    ∀ (ns : List ℕ) (k : ℕ),
      ((ns.mapIdx fun i n => g (k + i) n).flatten =
        ((List.range' k ns.length).zip ns).flatMap fun e => g e.1 e.2) := by
  intro ns
  induction ns with
  | nil => intro k; simp
  | cons a t ih =>
    intro k
    rw [List.mapIdx_cons, List.flatten_cons, List.length_cons, List.range'_succ]
    rw [List.zip_cons_cons, List.flatMap_cons]
    simp only [Nat.add_zero]
    congr 1
    have h2 : (t.mapIdx fun i n => g (k + (i + 1)) n) =
        (t.mapIdx fun i n => g ((k + 1) + i) n) := by
      apply List.mapIdx_eq_mapIdx_iff.mpr
      intro i hi
      have hidx : k + (i + 1) = (k + 1) + i := by omega
      rw [hidx]
    rw [h2, ih (k+1)]

theorem rotateOmega_value_zero (d : EvaluationDomain (Fr p)) (x : Fr p) :
    d.rotateOmega x (.value 0) = x := by
  have h := rotateOmega_value_int d x Rotation.cur
  simpa [Rotation.int, rotateOmega_cur] using h

theorem evalsAt_eq_plan_eval (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk) :
    ((ProtocolPlan.ofKey vk F).evals.map (fun e : CommitSlot × Int =>
      (slotPoly C h (linPoly F vk C h inst ch) (.onePiece e.1 (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x (.value e.2)))) = evalsAt F vk C h ch.x := by
  let val : CommitSlot × Int → Fr p := fun e =>
    (slotPoly C h (linPoly F vk C h inst ch) (.onePiece e.1 (1 : G₁))).eval
      (vk.domain.rotateOmega ch.x (.value e.2))
  let P : ProtocolPlan := ProtocolPlan.ofKey vk F
  change P.evals.map val = evalsAt F vk C h ch.x
  unfold evalsAt
  rw [ProtocolPlan.evals]
  simp only [List.map_append, List.map_map]
  have hinst :
      List.map (val ∘ fun q : ℕ × Int => (CommitSlot.instance_ 0 q.1, q.2))
          P.instanceQueries =
        List.map (fun x => 0)
          (List.filter (fun q => decide (q.1.index < committedColumns F))
            vk.cs.instanceQueries.toList) := by
    simp [P, ProtocolPlan.ofKey, Gen.queryKeys, List.filter_map, List.map_map,
      Function.comp_def, val, slotPoly]
  have hadv :
      List.map (val ∘ fun q : ℕ × Int => (CommitSlot.advice 0 q.1, q.2))
          P.adviceQueries =
        List.map (fun q => eval (vk.domain.rotateOmega ch.x q.2) (h.advice q.1.index))
          vk.cs.adviceQueries.toList := by
    simp [P, ProtocolPlan.ofKey, Gen.queryKeys, List.map_map, Function.comp_def, val,
      slotPoly, rotateOmega_value_int]
  have hfix :
      List.map (val ∘ fun q : ℕ × Int => (CommitSlot.fixed q.1, q.2)) P.fixedQueries =
        List.map (fun q => eval (vk.domain.rotateOmega ch.x q.2) (C.fixedPoly q.1.index))
          (List.filter (fun q => !vk.cs.hasSimpleSelectorCol q.1.index)
            vk.cs.fixedQueries.toList) := by
    simp [P, ProtocolPlan.ofKey, Gen.queryKeys, List.filter_map, List.map_map,
      Function.comp_def, val, slotPoly, rotateOmega_value_int]
  have hcols : vk.permutation.commitments.size = vk.cs.permutation.columns.size := by
    simpa [hk.cs] using hk.shape.trace.counts.2.1
  have hsig :
      List.map (val ∘ fun i => (CommitSlot.sigma i, 0)) (List.range P.permColumns) =
        List.map (fun j => eval ch.x (C.sigmaPoly j))
          (List.range vk.permutation.commitments.size) := by
    simp only [P, ProtocolPlan.ofKey, List.map_map, Function.comp_def]
    rw [← hcols]
    simp [val, slotPoly, rotateOmega_value_zero]
  have rot_next : vk.domain.rotateOmega ch.x (.value 1) =
      vk.domain.rotateOmega ch.x Rotation.next := by
    have h := rotateOmega_value_int vk.domain ch.x Rotation.next
    simpa [Rotation.int] using h
  have hlast_row : Permutation.negI32 (Permutation.asI32 (blinding vk + 1)) =
      -((blinding vk + 1 : ℕ) : Int) :=
    Midfall.Proofs.Algebra.Stages.lastRow_int (Midfall.Proofs.blinding_le vk)
  have hperm :
      List.map val (P.permEvals 0 P.permSets) =
        List.flatMap
          (fun i =>
            [eval ch.x (h.prod i), eval (vk.domain.rotateOmega ch.x Rotation.next) (h.prod i)] ++
              if i + 1 < permSets vk then
                [eval
                    (vk.domain.rotateOmega ch.x
                      (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))))
                    (h.prod i)]
              else [])
          (List.range (permSets vk)) := by
    have hPset : P.permSets = permSets vk := rfl
    have hPlast : P.rotationLast = blinding vk + 1 := rfl
    rw [hPset, Midfall.Proofs.Algebra.Stages.permEvals_eq P (permSets vk) 0]
    simp only [Nat.zero_add, List.map_flatten]
    rw [← List.flatMap_def, List.flatMap_map]
    apply List.flatMap_congr
    intro i hi
    by_cases hlast : i + 1 < permSets vk
    · simp [val, slotPoly, Midfall.Proofs.Algebra.Stages.permNames, hPlast, rotateOmega_value_zero,
        rot_next, hlast_row, hlast]
    · simp [val, slotPoly, Midfall.Proofs.Algebra.Stages.permNames, hPlast, rotateOmega_value_zero,
        rot_next, hlast_row, hlast]
  have htrash :
      List.map (val ∘ fun i => (CommitSlot.trash 0 i, 0)) (List.range P.trash) =
        List.map (fun i => eval ch.x (h.trash i)) (List.range vk.cs.trashcans.size) := by
    simp [P, ProtocolPlan.ofKey, List.map_map, Function.comp_def, val, slotPoly, rotateOmega_value_zero]
  have hlook :
      List.map val (ProtocolPlan.lookupEvals 0 P.helpers) =
        List.flatMap
          (fun e : ℕ × ℕ =>
            [eval ch.x (h.mult e.1)] ++
              (List.range e.2).map (fun j => eval ch.x (h.helper e.1 j)) ++
              [eval ch.x (h.acc e.1),
                eval (vk.domain.rotateOmega ch.x Rotation.next) (h.acc e.1)])
          ((List.range vk.cs.lookups.size).zip (helperCounts vk)) := by
    have hPh : P.helpers = helperCounts vk := rfl
    rw [hPh, Midfall.Proofs.Algebra.Stages.lookupEvals_eq]
    simp only [Nat.zero_add]
    rw [List.map_flatten]
    have hmapidx : (List.map (List.map val)
        ((helperCounts vk).mapIdx fun i n =>
          Midfall.Proofs.Algebra.Stages.lookupEvalNames i n)) =
        ((helperCounts vk).mapIdx fun i n =>
          List.map val (Midfall.Proofs.Algebra.Stages.lookupEvalNames i n)) := by
      apply List.ext_getElem
      · simp
      · intro k h1 h2
        simp
    rw [hmapidx]
    have hzip := mapIdx_flatten_eq_zip (fun i n =>
      List.map val (Midfall.Proofs.Algebra.Stages.lookupEvalNames i n))
      (helperCounts vk) 0
    simp only [Nat.zero_add] at hzip
    rw [hzip]
    have hlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
    rw [hlen, ← List.range_eq_range']
    apply List.flatMap_congr
    intro e he
    simp [val, slotPoly, Midfall.Proofs.Algebra.Stages.lookupEvalNames, rotateOmega_value_zero,
      rot_next, List.map_map, Function.comp_def]
  rw [hinst, hadv, hfix, hsig, hperm, hlook, htrash]


theorem evalNamed_eq_val_of_map (P : ProtocolPlan) (rd : Midfall.Proofs.Algebra.Stages.Reads (Fr p) G₁)
    (val : CommitSlot × Int → Fr p) (x : CommitSlot × Int)
    (hmap : P.evals.map val = rd.evals) (hx : x ∈ P.evals) :
    rd.evalNamed P x.1 x.2 = val x := by
  unfold Midfall.Proofs.Algebra.Stages.Reads.evalNamed
  rw [← hmap]
  have hidx : P.evals.idxOf x < P.evals.length := List.idxOf_lt_length_of_mem hx
  have hlen : P.evals.idxOf x < (P.evals.map val).length := by simpa using hidx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.getElem_map]
  simp only [Option.getD_some]
  rw [List.getElem_idxOf hidx]

theorem slotEval_honest (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F (evalsAt F vk C h ch.x) slot rot =
      some ((slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x rot)) := by
  let val : CommitSlot × Int → Fr p := fun e =>
    (slotPoly C h (linPoly F vk C h inst ch) (.onePiece e.1 (1 : G₁))).eval
      (vk.domain.rotateOmega ch.x (.value e.2))
  let P : ProtocolPlan := ProtocolPlan.ofKey vk F
  let rd : Midfall.Proofs.Algebra.Stages.Reads (Fr p) G₁ :=
    { pts := [], evals := evalsAt F vk C h ch.x, qEvals := [], user := [],
      theta := 0, beta := 0, gamma := 0, trash := 0, y := 0, x := 0,
      x1 := 0, x2 := 0, x3 := 0, x4 := 0 }
  have hmap : P.evals.map val = rd.evals := by
    simpa [P, val, rd] using evalsAt_eq_plan_eval F vk h inst ch τ hk
  have hlen : rd.evals.length = P.evals.length := by
    rw [← hmap, List.length_map]
  have hEV := rowLin_slotEval_of_mem vk F hk.shape rd hlen slot rot hs
  rw [hEV]
  have hmem : (slot, rot.int) ∈ P.evals := by
    have hcols : vk.permutation.commitments.size = vk.cs.permutation.columns.size := by
      simpa [hk.cs] using hk.shape.trace.counts.2.1
    have hperm := Midfall.Proofs.Algebra.Stages.evals_perm vk F hcols
      (Midfall.Proofs.blinding_le vk)
    have hq_mem : (some slot, rot.int) ∈
        ((queryShape vk F).map fun q : QueryShape => (q.1, q.2.int)) := by
      apply List.mem_map.mpr
      exact ⟨(some slot, rot), hs, rfl⟩
    have hmem_perm := (hperm.mem_iff).mpr hq_mem
    rw [List.mem_append] at hmem_perm
    rcases hmem_perm with hm | hs0
    · rw [List.mem_map] at hm
      obtain ⟨e, he, hpair⟩ := hm
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpair
      have he1 : e.1 = slot := Option.some.inj h1
      rw [← he1, ← h2]
      exact he
    · simp at hs0
  have hval := evalNamed_eq_val_of_map P rd val (slot, rot.int) hmap hmem
  rw [hval]
  simp [val, rotateOmega_value_int]


/-- The slot evaluation of the parsed honest proof is the honest slot polynomial at the
    rotated challenge. -/
theorem slotEval_parse_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F (Abs.parse vk F (honestMsgs (P := P) h τ)).evals slot rot =
      some ((slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x rot)) := by
  have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = evalsAt F vk C h ch.x := by
    rw [hparse, hI.evals]
  rw [hev]
  exact slotEval_honest F vk h inst ch τ hk slot rot hs

/-- The same, with the key's `τ` and obligations available while only the key shape is needed. -/
theorem slotEval_honest_evalsAt (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (hk : KeyOf (P := P) C F τ N vk)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F (evalsAt F vk C h ch.x) slot rot =
      some ((slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
        (vk.domain.rotateOmega ch.x rot)) :=
  slotEval_honest F vk h inst ch τ hk slot rot hs


theorem parse_limbs_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    (Abs.parse vk F (honestMsgs (P := P) h τ)).limbs =
      h.limbs.map (fun f => commit (P := P) τ f) := by
  have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
  rw [hparse]
  change ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
      (fun f => commit (P := P) τ f) = h.limbs.map (fun f => commit (P := P) τ f)
  congr 1
  let pre : List (Polynomial (Fr p)) :=
    (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) ++
    (List.range C.cs.lookups.size).map h.mult ++
    (List.range (permSetsOf C)).map h.prod ++
    ((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap
      (fun e => (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]) ++
    (List.range C.cs.trashcans.size).map h.trash
  have hcom : comPolys C h = pre ++ h.limbs := by simp [comPolys, pre, List.append_assoc]
  rw [hcom, List.length_append, ← hI.limbs, Nat.add_sub_cancel, List.drop_left]

theorem linWeightFixed_toArray (y : Fr p) (ids : List (Option ℕ × Fr p)) (c : ℕ) :
    linWeightFixed y ids.toArray c =
      ((List.range ids.length).map fun j =>
        match ids[j]? with
        | some (some c', e) => if c' = c then y ^ (ids.length - 1 - j) * e else 0
        | _ => 0).sum := by
  unfold linWeightFixed
  congr 1
  apply List.ext_getElem
  · simp
  · intro j h1 h2
    simp
    rfl

theorem linPoly_commit_eq_linComOf (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids) :
    commit (P := P) τ (linPoly F vk C h inst ch) =
      Abs.linComOf vk ch.x ch.y (h.limbs.map (fun f => commit (P := P) τ f)) ids.toArray := by
  set wL : ℕ → Fr p := fun i => (1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i
  set wF : ℕ → Fr p := fun c =>
    ((List.range ids.length).map fun j =>
      match ids[j]? with
      | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
      | _ => 0).sum
  have hsumL : commit (P := P) τ
      (((List.range h.limbs.length).map fun i =>
        Polynomial.C (wL i) * h.limbs.getD i 0).sum) =
      ((List.range h.limbs.length).map fun i =>
        gsmul (wL i) (commit (P := P) τ (h.limbs.getD i 0))).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply, commit_C_mul]
  have hsumF : commit (P := P) τ
      (((List.range vk.fixedCommitments.size).map fun c =>
        Polynomial.C (wF c) * C.fixedPoly c).sum) =
      ((List.range vk.fixedCommitments.size).map fun c =>
        gsmul (wF c) (vk.fixedCommitments.getD c 1)).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply, commit_C_mul]
    have hc' : c < vk.fixedCommitments.size := List.mem_range.mp hc
    have hcC : c < C.cs.numFixedColumns := by
      have hs := hk.fixedSize
      omega
    have hcf := hk.fixed c hcC
    have hget : vk.fixedCommitments.getD c 1 =
        commit (P := P) τ (C.fixedPoly c) := by
      rw [Array.getD_eq_getD_getElem?, hcf]
      rfl
    rw [hget]
  have hlimbProd : ((List.range (h.limbs.map (fun f => commit (P := P) τ f)).length).map
      fun i => gsmul (wL i) ((h.limbs.map (fun f => commit (P := P) τ f)).getD i 1)) =
      ((List.range h.limbs.length).map fun i =>
        gsmul (wL i) (commit (P := P) τ (h.limbs.getD i 0))) := by
    rw [List.length_map]
    apply List.map_congr_left
    intro i hi
    have hi' : i < h.limbs.length := List.mem_range.mp hi
    have hget : (h.limbs.map (fun f => commit (P := P) τ f)).getD i 1 =
        commit (P := P) τ (h.limbs.getD i 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hi'),
        List.getElem_map]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']
    rw [hget]
  unfold linPoly
  simp only [hids, Option.getD_some]
  change commit (P := P) τ
      (((List.map (fun i => Polynomial.C (wL i) * h.limbs.getD i 0)
          (List.range h.limbs.length)).sum) +
        ((List.map (fun c => Polynomial.C (wF c) * C.fixedPoly c)
          (List.range vk.fixedCommitments.size)).sum)) =
    Abs.linComOf vk ch.x ch.y (h.limbs.map (fun f => commit (P := P) τ f)) ids.toArray
  rw [commit_add, hsumL, hsumF, ← hlimbProd]
  rw [linComOf_eq (vk := vk) (x := ch.x) (y := ch.y)
    (limbs := h.limbs.map (fun f => commit (P := P) τ f)) (ids := ids.toArray)]
  have hwF_eq : wF = fun c => linWeightFixed ch.y ids.toArray c := by
    funext c
    exact (linWeightFixed_toArray ch.y ids c).symm
  rw [hwF_eq]
  rw [← msm_range_list (w := wL) (qs := h.limbs.map (fun f => commit (P := P) τ f))]
  rw [← msm_range_array (w := fun c => linWeightFixed ch.y ids.toArray c)
    (arr := vk.fixedCommitments)]
  rw [Array.length_toList]
  congr 1


noncomputable def rawUntagged (y : Fr p) (ids : List (Option ℕ × Fr p)) : List (Fr p) :=
  (List.range ids.length).map fun j =>
    match ids[j]? with
    | some (none, e) => y ^ (ids.length - 1 - j) * e
    | _ => 0

noncomputable def rawTagged (C : Circuit (Fr p)) (x y : Fr p)
    (ids : List (Option ℕ × Fr p)) : List (Fr p) :=
  (List.range ids.length).map fun j =>
    match ids[j]? with
    | some (some c, e) => (C.fixedPoly c).eval x * (y ^ (ids.length - 1 - j) * e)
    | _ => 0

noncomputable def rawWeightList (y : Fr p) (ids : List (Option ℕ × Fr p)) (c : ℕ) : Fr p :=
  ((List.range ids.length).map fun j =>
    match ids[j]? with
    | some (some c', e) => if c' = c then y ^ (ids.length - 1 - j) * e else 0
    | _ => 0).sum

theorem linEvalOf_toArray_eq (y : Fr p) (ids : List (Option ℕ × Fr p)) :
    Abs.linEvalOf y ids.toArray = -(rawUntagged y ids).sum := by
  unfold Abs.linEvalOf rawUntagged
  simp
  rfl

theorem list_sum_range_eq_local (n : ℕ) (f : ℕ → Fr p) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

theorem list_sum_map_add_local {α : Type} (l : List α) (f g : α → Fr p) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, List.sum_cons]; ring

theorem list_sum_map_mul_left_local {α : Type} (l : List α) (a : Fr p) (f : α → Fr p) :
    (l.map fun x => a * f x).sum = a * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih, List.sum_cons, mul_add]

theorem linPoly_eval_eq_linEvalOf (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids)
    (htag : ∀ t ∈ ids, ∀ c, t.1 = some c → c < vk.fixedCommitments.size)
    (hquot : combined C ch.y ch.x ids = (ch.x ^ vk.n - 1) * quotEval vk.n h.limbs ch.x) :
    (linPoly F vk C h inst ch).eval ch.x = Abs.linEvalOf ch.y ids.toArray := by
  rw [linEvalOf_toArray_eq]
  unfold linPoly
  simp only [hids, Option.getD_some]
  have hcomb_split : combined C ch.y ch.x ids =
      (rawUntagged ch.y ids).sum + (rawTagged C ch.x ch.y ids).sum := by
    unfold combined rawUntagged rawTagged
    have hterm : ∀ j, (ch.y ^ (ids.length - 1 - j) *
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x * e
         | some (none, e) => e
         | none => 0)) =
        (match ids[j]? with
         | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
         | _ => 0) +
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x *
             (ch.y ^ (ids.length - 1 - j) * e)
         | _ => 0) := by
      intro j
      cases hj' : ids[j]? with
      | none => simp [hj']
      | some p =>
        obtain ⟨tag, e⟩ := p
        cases tag with
        | none => simp [hj']
        | some c =>
          simp [hj']
          ring
    have hmm : (List.map (fun j => ch.y ^ (ids.length - 1 - j) *
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x * e
         | some (none, e) => e
         | none => 0)) (List.range ids.length)) =
        (List.map (fun j =>
          (match ids[j]? with
           | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
           | _ => 0) +
          (match ids[j]? with
           | some (some c, e) => (C.fixedPoly c).eval ch.x *
               (ch.y ^ (ids.length - 1 - j) * e)
           | _ => 0)) (List.range ids.length)) := by
      apply List.map_congr_left
      intro j hj
      exact hterm j
    calc (List.map (fun j => ch.y ^ (ids.length - 1 - j) *
        (match ids[j]? with
         | some (some c, e) => (C.fixedPoly c).eval ch.x * e
         | some (none, e) => e
         | none => 0)) (List.range ids.length)).sum
        = (List.map (fun j =>
          (match ids[j]? with
           | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
           | _ => 0) +
          (match ids[j]? with
           | some (some c, e) => (C.fixedPoly c).eval ch.x *
               (ch.y ^ (ids.length - 1 - j) * e)
           | _ => 0)) (List.range ids.length)).sum := congrArg List.sum hmm
      _ = _ := list_sum_map_add_local (List.range ids.length) _ _
  have hfixed_decomp : (rawTagged C ch.x ch.y ids).sum =
      ((List.range vk.fixedCommitments.size).map fun c =>
        (C.fixedPoly c).eval ch.x * rawWeightList ch.y ids c).sum := by
    have hrow : ∀ j, (match ids[j]? with
        | some (some c, e) => (C.fixedPoly c).eval ch.x *
            (ch.y ^ (ids.length - 1 - j) * e)
        | _ => 0) =
        ∑ c ∈ Finset.range vk.fixedCommitments.size,
          (C.fixedPoly c).eval ch.x *
            (match ids[j]? with
             | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
             | _ => 0) := by
      intro j
      cases hj : ids[j]? with
      | none => simp [hj]
      | some p =>
        obtain ⟨tag, e⟩ := p
        cases tag with
        | none => simp [hj]
        | some c =>
          obtain ⟨hjlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
          have hmem : (some c, e) ∈ ids := by
            rw [← hget]
            exact List.getElem_mem hjlt
          have hc : c < vk.fixedCommitments.size := htag (some c, e) hmem c rfl
          rw [Finset.sum_eq_single c]
          · simp [hj]
          · intro b hb hbc
            simp [Ne.symm hbc]
          · intro hcnot
            exact absurd (Finset.mem_range.mpr hc) hcnot
    have hraw : ∀ c : ℕ, rawWeightList ch.y ids c =
        ∑ j ∈ Finset.range ids.length,
          (match ids[j]? with
           | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
           | _ => 0) := by
      intro c
      unfold rawWeightList
      exact list_sum_range_eq_local ids.length _
    have htagged_eq : (rawTagged C ch.x ch.y ids).sum =
        ∑ j ∈ Finset.range ids.length,
          ∑ c ∈ Finset.range vk.fixedCommitments.size,
            (C.fixedPoly c).eval ch.x *
              (match ids[j]? with
               | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
               | _ => 0) := by
      unfold rawTagged
      rw [list_sum_range_eq_local]
      apply Finset.sum_congr rfl
      intro j hj
      exact hrow j
    rw [htagged_eq, Finset.sum_comm]
    rw [list_sum_range_eq_local]
    apply Finset.sum_congr rfl
    intro c hc
    rw [hraw c, Finset.mul_sum]
  have eval_list_sum : ∀ L : List (Polynomial (Fr p)),
      (L.sum).eval ch.x = (L.map fun p => p.eval ch.x).sum := by
    intro L
    induction L with
    | nil => simp
    | cons a t ih => simp [ih, Polynomial.eval_add]
  have hLHS :
      eval ch.x
        ((List.map (fun i => Polynomial.C ((1 - ch.x ^ vk.n) *
            (ch.x ^ (vk.n - 1)) ^ i) * h.limbs.getD i 0)
            (List.range h.limbs.length)).sum +
          (List.map (fun c =>
            Polynomial.C (((List.range ids.length).map fun j =>
              match ids[j]? with
              | some (some c', e) =>
                  if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
              | _ => 0).sum) * C.fixedPoly c)
            (List.range vk.fixedCommitments.size)).sum) =
        ((List.range h.limbs.length).map fun i =>
          ((1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i) *
            (h.limbs.getD i 0).eval ch.x).sum +
        ((List.range vk.fixedCommitments.size).map fun c =>
          (C.fixedPoly c).eval ch.x * rawWeightList ch.y ids c).sum := by
    rw [Polynomial.eval_add, eval_list_sum, eval_list_sum]
    congr 1
    · congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro i hi
      simp [Polynomial.eval_mul]
    · congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro c hc
      simp only [Function.comp_def, Polynomial.eval_mul, Polynomial.eval_C]
      unfold rawWeightList
      rw [mul_comm]
  have hlimb :
      ((List.range h.limbs.length).map fun i =>
        ((1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i) *
          (h.limbs.getD i 0).eval ch.x).sum =
      (1 - ch.x ^ vk.n) * quotEval vk.n h.limbs ch.x := by
    unfold quotEval
    rw [← list_sum_map_mul_left_local (List.range h.limbs.length)
      (1 - ch.x ^ vk.n)
      (fun i => (ch.x ^ (vk.n - 1)) ^ i * (h.limbs.getD i 0).eval ch.x)]
    congr 1
    apply List.map_congr_left
    intro i hi
    ring
  have hcombined : (ch.x ^ vk.n - 1) * quotEval vk.n h.limbs ch.x =
      (rawUntagged ch.y ids).sum + (rawTagged C ch.x ch.y ids).sum := by
    rw [← hquot, hcomb_split]
  refine Eq.trans hLHS ?_
  rw [hlimb, ← hfixed_decomp]
  have hqneg : (1 - ch.x ^ vk.n) * quotEval vk.n h.limbs ch.x =
      -(rawUntagged ch.y ids).sum - (rawTagged C ch.x ch.y ids).sum := by
    rw [show (1 : Fr p) - ch.x ^ vk.n = -(ch.x ^ vk.n - 1) by ring]
    rw [neg_mul, hcombined]
    ring
  rw [hqneg]
  ring



/-- The linearisation commitment of the parsed honest proof. -/
theorem linPoly_commit_eq_linComOf_parse (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids) :
    commit (P := P) τ (linPoly F vk C h inst ch) =
      Abs.linComOf vk ch.x ch.y (Abs.parse vk F (honestMsgs (P := P) h τ)).limbs
        ids.toArray := by
  rw [parse_limbs_honest E H F vk τ inst h ch hk hI hN]
  exact linPoly_commit_eq_linComOf E H F vk τ inst h ch hk hI hids

/-- The linearisation value of the honest polynomial, from the quotient identity at `x`. -/
theorem linPoly_eval_eq_linEvalOf_of_honest (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    {ids : List (Option ℕ × Fr p)}
    (hids : idsAt F vk C h inst ch ch.x = some ids)
    (htag : ∀ t ∈ ids, ∀ c, t.1 = some c → c < vk.fixedCommitments.size) :
    (linPoly F vk C h inst ch).eval ch.x = Abs.linEvalOf ch.y ids.toArray := by
  obtain ⟨ids', hids', hquot'⟩ := hI.quotient ch.x hN.xOff
  have heq : ids' = ids := Option.some.inj (hids'.symm.trans hids)
  subst heq
  exact linPoly_eval_eq_linEvalOf F vk inst h ch hids htag hquot'

theorem perm_bounds (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {proof i : ℕ} {rot : Rotation}
    (hs : (some (.permProduct proof i), rot) ∈ queryShape vk F) :
    proof = 0 ∧ i < permSets vk := by
  unfold queryShape permShape lookupShape at hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, Option.some.injEq, Prod.mk.injEq] at hs
  simp_all
  rcases hs with ⟨a, ha, ⟨⟨hp, hi⟩, -⟩ | ⟨⟨hp, hi⟩, -⟩⟩ | ⟨hidx, hp, -⟩
  · exact ⟨hp, hi ▸ ha⟩
  · exact ⟨hp, hi ▸ ha⟩
  · refine ⟨hp.symm, ?_⟩
    have hm : i ∈ List.range (permSets vk) := List.dropLast_subset _ hidx
    simpa using hm

theorem lookupM_bounds (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {proof l : ℕ} {rot : Rotation}
    (hs : (some (.lookupM proof l), rot) ∈ queryShape vk F) :
    proof = 0 ∧ l < vk.cs.lookups.size := by
  unfold queryShape permShape lookupShape at hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, Option.some.injEq, Prod.mk.injEq] at hs
  simp_all
  rcases hs with ⟨⟨x, hmem⟩, hp, -⟩
  have hl : l ∈ List.range vk.cs.lookups.size := (List.of_mem_zip hmem).1
  simpa using hl

theorem lookupHelper_bounds (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {proof l j : ℕ} {rot : Rotation}
    (hs : (some (.lookupHelper proof l j), rot) ∈ queryShape vk F) :
    proof = 0 ∧ l < vk.cs.lookups.size ∧ j < (helperCounts vk).getD l 0 := by
  unfold queryShape permShape lookupShape at hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, Option.some.injEq, Prod.mk.injEq] at hs
  simp_all
  rcases hs with ⟨b, hmem, hj, hp, -⟩
  obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
  rw [List.getElem_zip] at hget
  obtain ⟨hlk, hbk⟩ := Prod.mk.inj hget
  have hlc : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
  have hklt : k < vk.cs.lookups.size := by
    have hklen : k < ((List.range vk.cs.lookups.size).zip (helperCounts vk)).length := hk
    rw [List.length_zip] at hklen
    rw [hlc, List.length_range] at hklen
    simpa using hklen
  have hlk' : k = l := by simpa using hlk
  refine ⟨hp.symm, ?_, ?_⟩
  · rw [← hlk']; exact hklt
  · rw [← List.getD_eq_getElem?_getD]
    have hgd : (helperCounts vk).getD l 0 = b := by
      rw [List.getD_eq_getElem?_getD, ← hlk']
      have hltH : k < (helperCounts vk).length := by rw [hlc]; exact hklt
      rw [List.getElem?_eq_getElem hltH]
      simp [hbk]
    rwa [hgd]

theorem lookupAcc_bounds (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {proof l : ℕ} {rot : Rotation}
    (hs : (some (.lookupAcc proof l), rot) ∈ queryShape vk F) :
    proof = 0 ∧ l < vk.cs.lookups.size := by
  unfold queryShape permShape lookupShape at hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, Option.some.injEq, Prod.mk.injEq] at hs
  simp_all
  rcases hs with ⟨a, ⟨x, hmem⟩, branch⟩
  have hmem' : a ∈ List.range vk.cs.lookups.size := by
    have := (List.of_mem_zip hmem).1
    simpa using this
  have ha : a < vk.cs.lookups.size := by simpa using hmem'
  rcases branch with ⟨⟨hp, hl⟩, -⟩ | ⟨⟨hp, hl⟩, -⟩
  · exact ⟨hp, by rw [hl]; exact ha⟩
  · exact ⟨hp, by rw [hl]; exact ha⟩

theorem trash_bounds (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {proof i : ℕ} {rot : Rotation}
    (hs : (some (.trash proof i), rot) ∈ queryShape vk F) :
    proof = 0 ∧ i < vk.cs.trashcans.size := by
  unfold queryShape permShape lookupShape at hs
  simp only [List.mem_append, List.mem_map, List.mem_flatMap, List.mem_range,
    List.mem_cons, Option.some.injEq, Prod.mk.injEq] at hs
  simp_all


/-- The honest slot commitment fact for a slot that occurs in the key's query shape. -/
theorem slotCommit_honest_of_mem (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) (Q : G₁)
    (hsc : Formulas.slotCommitment vk F
      (Abs.parse vk F (honestMsgs (P := P) h τ)) slot = some Q) :
    Q = commit (P := P) τ
      (slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot Q)) := by
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  cases slot with
  | advice proof col =>
      exact slotCommit_advice E H F vk τ inst h ch hk hI hN proof col Q hsc
  | instance_ proof col =>
      exact slotCommit_instance E H F vk τ inst h ch hk hI hN proof col Q hsc
  | permProduct proof i =>
      have hb := perm_bounds F vk hs
      have hi : i < permSetsOf C := by
        rw [hperm]
        exact hb.2
      exact slotCommit_permProduct E H F vk τ inst h ch hk hI hN proof i hi Q hsc
  | lookupM proof l =>
      have hb := lookupM_bounds F vk hs
      have hl : l < C.cs.lookups.size := by
        simpa [hk.cs] using hb.2
      exact slotCommit_lookupM E H F vk τ inst h ch hk hI hN proof l hl Q hsc
  | lookupHelper proof l j =>
      have hb := lookupHelper_bounds F vk hs
      have hl : l < C.cs.lookups.size := by
        simpa [hk.cs] using hb.2.1
      have hj : j < (helperCountsOf C).getD l 0 := by
        rw [hhelp]
        exact hb.2.2
      exact slotCommit_lookupHelper E H F vk τ inst h ch hk hI hN proof l j hl hj Q hsc
  | lookupAcc proof l =>
      have hb := lookupAcc_bounds F vk hs
      have hl : l < C.cs.lookups.size := by
        simpa [hk.cs] using hb.2
      exact slotCommit_lookupAcc E H F vk τ inst h ch hk hI hN proof l hl Q hsc
  | trash proof i =>
      have hb := trash_bounds F vk hs
      have hi : i < C.cs.trashcans.size := by
        simpa [hk.cs] using hb.2
      exact slotCommit_trash E H F vk τ inst h ch hk hI hN proof i hi Q hsc
  | fixed col =>
      exact slotCommit_fixed E H F vk τ inst h ch hk hI hN col Q hsc
  | sigma i =>
      exact slotCommit_sigma E H F vk τ inst h ch hk hI hN i Q hsc
  | anon x =>
      exact (slotCommit_anon E H F vk τ inst h ch x Q hsc).elim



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
  classical
  let ms := honestMsgs (P := P) h τ
  let ch := honestCh (P := P) H E F vk inst h τ
  let pr := Abs.parse vk F ms
  have hmsched : ms.map Msg.slot = schedule vk F :=
    honestMsgs_schedule E F τ vk inst h ch hk hI hN
  obtain ⟨rd, htr, halg, hptslen, hevlen, hrev, hlLimbs, hcomPre⟩ :=
    run_reads_strong E H F vk inst ms hE hk.shape hmsched hni tr alg t₁ hrun
  obtain ⟨huserList, htheta, hbeta, hgamma, htrashCh, hyTr, hxAlg⟩ :=
    challenge_eq E H F vk inst ms hE hk.shape hmsched hni tr alg t₁ hrun
  have hxR : rd.x = ch.x := by
    simpa [halg, Midfall.Proofs.Algebra.Stages.algebraOf] using hxAlg
  have hx : ch.x = rd.x := hxR.symm
  have hy : rd.y = ch.y := by simpa [htr, Midfall.Proofs.Algebra.Stages.traceOf] using hyTr
  have hβ : rd.beta = ch.β := by simpa [htr, Midfall.Proofs.Algebra.Stages.traceOf] using hbeta
  have hγ : rd.gamma = ch.γ := by simpa [htr, Midfall.Proofs.Algebra.Stages.traceOf] using hgamma
  have hθ : rd.theta = ch.θ := by simpa [htr, Midfall.Proofs.Algebra.Stages.traceOf] using htheta
  have htrash : rd.trash = ch.trash := by simpa [htr, Midfall.Proofs.Algebra.Stages.traceOf] using htrashCh
  have huser : (Midfall.Proofs.Algebra.Stages.traceOf (ProtocolPlan.ofKey vk F) vk rd).challenges = ch.user := by
    have hlist : (Midfall.Proofs.Algebra.Stages.traceOf (ProtocolPlan.ofKey vk F) vk rd).challenges.toList = ch.user.toList := by
      simpa [htr] using huserList
    exact Array.toList_inj.mp hlist
  obtain ⟨idsList, hidsAt, hquot⟩ := hI.quotient ch.x hN.xOff
  obtain ⟨ds, hdens, hdsnz⟩ := denominatorsOf_honest_s E H F vk τ inst h ch hk hI hN hd
  let idsArr := idsList.toArray
  let V : Abs.Values (Fr p) G₁ :=
    { tri := { lLast := 0, lBlind := 0, l0 := 0 }
      ids := idsArr
      linCom := Abs.linComOf vk ch.x ch.y pr.limbs idsArr
      linEval := Abs.linEvalOf ch.y idsArr
      queries := []
      sets := []
      fEval := 0
      finalCom := (1 : G₁)
      v := 0 }
  have hident : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some V.ids.toList := by
    have hparse := parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN
    have hev : pr.evals = h.evals := by
      change (Abs.parse vk F ms).evals = h.evals
      rw [hparse]
    rw [hev, hI.evals, hd]
    have hch : ({ ch with x := ch.x } : Challenges (Fr p)) = ch := by cases ch; rfl
    simpa [V, idsArr, idsAt, hch] using hidsAt
  have hden : ∃ ds, Formulas.denominatorsOf vk F inst ch pr.evals = some ds ∧ ∀ d ∈ ds, d ≠ 0 := by
    exact ⟨ds, by simpa [pr] using hdens, hdsnz⟩
  have hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns := by
    intro e he
    exact hk.adviceQueriesBound e (by simpa using he)
  have hfix' : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size := by
    intro e he hsimple
    have h1 := hk.fixedQueriesBound e (by simpa using he)
    have h2 : vk.fixedCommitments.size = vk.cs.numFixedColumns := by
      simpa [hk.cs] using hk.fixedSize
    omega
  obtain ⟨qs, hlin, hclaims, hseenPair, hslots, hpoints, hbeq, hcom, hlab, htot⟩ :=
    Midfall.Security.Assembly.T2Rows.linearizeAt_ok_of_rows
      E F C N τ vk inst rd ch pr V hE hk hident hden hadv hfix' rfl rfl hrev hevlen
      hx hy hβ hγ hθ htrash huser (by simpa [halg] using hlLimbs) hcomPre
  have hlin' : linearizeAt E F vk inst tr alg = .ok qs := by
    simpa [htr, halg] using hlin
  have htag : ∀ t ∈ idsList, ∀ c, t.1 = some c → c < vk.fixedCommitments.size := by
    have h := Midfall.Security.Assembly.T2Rows.identitiesOf_tags_lt E.delta hk hident
    simpa [V, idsArr] using h
  have hdeg : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hk.cs, hk.degree]
  have hperm : permSetsOf C = permSets vk := by
    unfold permSetsOf Reference.Schedule.permSets
    rw [hdeg, ← hk.cs]
  have hhelp : helperCountsOf C = helperCounts vk := by
    unfold helperCountsOf helperCounts
    rw [hdeg, ← hk.cs]
  have hlinComEq : V.linCom =
      commit (P := P) τ (linPoly F vk C h inst ch) := by
    have h := linPoly_commit_eq_linComOf_parse E H F vk τ inst h ch hk hI hN hidsAt
    simpa [V, idsArr, pr] using h.symm
  have hlinEvalEq : V.linEval = (linPoly F vk C h inst ch).eval ch.x := by
    have h := linPoly_eval_eq_linEvalOf_of_honest E F vk τ inst h ch hk hI hN hidsAt htag
    simpa [V, idsArr] using h.symm
  have hshape_len : qs.toList.length = (queryShape vk F).length := by
    have := congrArg List.length hseenPair
    simpa using this
  refine ⟨qs, hlin', ?_, ?_, ?_, ?_⟩
  · rw [hx]
    exact hpoints
  · exact hslots
  · intro q hq
    obtain ⟨k, hkq, rfl⟩ := List.getElem_of_mem hq
    have hks : k < (queryShape vk F).length := by
      rw [← hshape_len]
      exact hkq
    let s : QueryShape := (queryShape vk F)[k]'hks
    have hs_get : (queryShape vk F)[k]? = some s := List.getElem?_eq_getElem hks
    have hs_mem : s ∈ queryShape vk F := by
      simpa [s] using List.getElem_mem hks
    have hseen_k : (slotOf (qs.toList[k]).commitment, (qs.toList[k]).point) =
        (s.1, vk.domain.rotateOmega rd.x s.2) := by
      have h := congrArg (fun l => l[k]?) hseenPair
      simp only [List.getElem?_map, List.getElem?_eq_getElem hkq,
        List.getElem?_eq_getElem hks, Option.map_some, Option.some.injEq] at h
      exact h
    have hclaims_len : (queryShape vk F).length = (Abs.claimsOf qs).length :=
      (Midfall.Security.Assembly.mapM_option_get? (queryShape vk F) hclaims).1
    have hclaims_k : (Abs.claimsOf qs)[k]? = some ((qs.toList[k]).point,
        Abs.comValue (qs.toList[k]).commitment, (qs.toList[k]).eval) := by
      simp only [Abs.claimsOf, List.getElem?_map, List.getElem?_eq_getElem hkq]
      rfl
    obtain ⟨c, hc_get, hc_pt, hc_props⟩ := claimsOf_getElem_all hclaims hs_get
    have hc_eq : c = ((qs.toList[k]).point,
        Abs.comValue (qs.toList[k]).commitment, (qs.toList[k]).eval) := by
      exact Option.some.inj (hc_get.symm.trans hclaims_k)
    have hpt_eq : (qs.toList[k]).point = vk.domain.rotateOmega ch.x s.2 := by
      have h := (Prod.mk.inj hseen_k).2
      rw [hxR] at h
      exact h
    cases hcq : (qs.toList[k]).commitment with
    | onePiece slot Q =>
        rw [hcq] at hseen_k hc_eq
        have hs1 : s.1 = some slot := (Prod.mk.inj hseen_k).1.symm
        have hc_props' := hc_props
        simp only [hs1] at hc_props'
        have hcom_slot : Formulas.slotCommitment vk F pr slot = some Q := by
          have h1 := hc_props'.1
          rw [hc_eq] at h1
          simpa [Abs.comValue] using h1
        have hev_slot : Formulas.slotEval vk F pr.evals slot s.2 = some (qs.toList[k]).eval := by
          have h1 := hc_props'.2
          rw [hc_eq] at h1
          exact h1
        have hcom_slot_s : Formulas.slotCommitment vk F
            (Abs.parse vk F (honestMsgs (P := P) h τ)) slot = some Q := by
          simpa [pr] using hcom_slot
        have hev_slot_s : Formulas.slotEval vk F
            (Abs.parse vk F (honestMsgs (P := P) h τ)).evals slot s.2 =
            some (qs.toList[k]).eval := by
          simpa [pr] using hev_slot
        have hs_mem' : (some slot, s.2) ∈ queryShape vk F := by
          have hm : s ∈ queryShape vk F := List.getElem_mem hks
          have hs_eq : s = (some slot, s.2) := Prod.ext hs1 rfl
          rwa [hs_eq] at hm
        constructor
        · change Q = commit (P := P) τ
            (slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot Q))
          exact slotCommit_honest_of_mem E H F vk τ inst h ch hk hI hN slot s.2 hs_mem' Q hcom_slot_s
        · have hval := slotEval_parse_honest E H F vk τ inst h ch hk hI hN
              slot s.2 hs_mem'
          have hvalEq : (slotPoly C h (linPoly F vk C h inst ch) (.onePiece slot (1 : G₁))).eval
              (vk.domain.rotateOmega ch.x s.2) = (qs.toList[k]).eval := by
            exact Option.some.inj (hval.symm.trans hev_slot_s)
          rw [hpt_eq]
          exact hvalEq.symm
    | linear pts scs labs =>
        rw [hcq] at hseen_k hc_eq
        have hs1 : s.1 = none := by
          have h1 := (Prod.mk.inj hseen_k).1
          simpa [slotOf] using h1.symm
        have hc_props' := hc_props
        simp only [hs1] at hc_props'
        obtain ⟨hrot, hceq⟩ := hc_props'
        have hrot' : (s.2 == Rotation.cur) = true := hrot
        have hpoint_cur : vk.domain.rotateOmega ch.x s.2 = ch.x := by
          have hint : s.2.int = 0 := by
            have h := hrot'
            change (s.2.int == Rotation.cur.int) = true at h
            simpa [Rotation.int] using (beq_iff_eq.mp h)
          have h := rotateOmega_value_zero vk.domain ch.x
          have h' := rotateOmega_value_int vk.domain ch.x s.2
          rw [hint] at h'
          exact h'.symm.trans h
        have hq_abscom : Abs.comValue (.linear pts scs labs) = V.linCom := by
          have h := hceq
          rw [hc_eq] at h
          exact congrArg (fun t => t.2.1) h
        have hq_eval : (qs.toList[k]).eval = V.linEval := by
          have h := hceq
          rw [hc_eq] at h
          exact congrArg (fun t => t.2.2) h
        constructor
        · change Opening.comValue (.linear pts scs labs) = commit (P := P) τ
            (slotPoly C h (linPoly F vk C h inst ch) (.linear pts scs labs))
          have hcom_eq : Opening.comValue (.linear pts scs labs) =
              Abs.comValue (.linear pts scs labs) := by
            change msmSpecific scs pts = Midfall.Security.Abstract.msm scs.toList pts.toList
            rw [msmSpecific_eq_prod]
            rfl
          rw [hcom_eq, hq_abscom, hlinComEq]
          simp [slotPoly]
        · rw [hq_eval, hlinEvalEq, hpt_eq, hpoint_cur]
          simp [slotPoly, ch]
  · intro q hq
    unfold QueryCommitmentWF
    cases hcq : q.commitment with
    | onePiece s c => trivial
    | linear pts scs labs =>
        constructor
        · by_contra hne
          obtain ⟨terms, ht⟩ := htot q hq
          have hbn : (pts.size != scs.size) = true := by
            simpa [bne_iff_ne] using hne
          simp [hcq, CommitmentReference.asTerms, hbn] at ht
        · have hl := hlab q hq
          simpa [hcq, Opening.LabelsCover] using hl




/-- The part of the key's query shape before the final linearisation query. -/
private def queryShapeFront (vk : VerifyingKey (Fr p) G₁) (F : Features) : List QueryShape :=
  vk.cs.adviceQueries.toList.map (fun q => (some (.advice 0 q.1.index), q.2)) ++
  (vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < committedColumns F)).map
    (fun q => (some (.instance_ 0 q.1.index), q.2)) ++
  permShape (permSets vk) (blinding vk) ++
  ((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap
    (fun e => lookupShape e.1 e.2) ++
  (List.range vk.cs.trashcans.size).map (fun i => (some (.trash 0 i), .cur)) ++
  (vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map
    (fun q => (some (.fixed q.1.index), q.2)) ++
  (List.range vk.permutation.commitments.size).map (fun i => (some (.sigma i), .cur))

private theorem queryShape_eq_front_append (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    queryShape vk F = queryShapeFront vk F ++ [(none, .cur)] := rfl

private theorem queryShapeFront_slot_ne_none (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {s : QueryShape} (hs : s ∈ queryShapeFront vk F) : s.1 ≠ none := by
  simp [queryShapeFront, permShape, lookupShape] at hs
  rcases hs with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8
  · rcases h1 with ⟨a, b, _, rfl⟩; simp
  · rcases h2 with ⟨a, b, _, rfl⟩; simp
  · rcases h3 with ⟨a, _, h⟩; rcases h with rfl | rfl <;> simp
  · have hm := List.mem_of_mem_dropLast h4
    rcases List.mem_map.mp hm with ⟨i, _, rfl⟩; simp
  · rcases h5 with ⟨a, b, _, h⟩
    rcases h with rfl | h | rfl | rfl
    · simp
    · rcases h with ⟨j, _, rfl⟩; simp
    · simp
    · simp
  · rcases h6 with ⟨a, _, rfl⟩; simp
  · rcases h7 with ⟨a, b, _, rfl⟩; simp
  · rcases h8 with ⟨a, _, rfl⟩; simp

private theorem queryShape_slot_none_eq_last (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {i : ℕ} (hi : i < (queryShape vk F).length)
    (hn : ((queryShape vk F)[i]'hi).1 = none) :
    i = (queryShape vk F).length - 1 := by
  have hshape := queryShape_eq_front_append (p := p) vk F
  have hflen : (queryShape vk F).length = (queryShapeFront vk F).length + 1 := by
    rw [hshape]; simp
  by_cases hlt : i < (queryShapeFront vk F).length
  · have hget : ((queryShape vk F)[i]'hi) = (queryShapeFront vk F)[i]'hlt := by
      simp [hshape, List.getElem_append, hlt]
    exfalso
    apply queryShapeFront_slot_ne_none (p := p) vk F (List.getElem_mem hlt)
    rw [← hget]; exact hn
  · have hi' : i = (queryShapeFront vk F).length := by omega
    rw [hi', hflen]; omega

private theorem queryShape_slot_none_unique (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {s t : QueryShape} (hs : s ∈ queryShape vk F) (ht : t ∈ queryShape vk F)
    (hsn : s.1 = none) (htn : t.1 = none) : s = t := by
  have hshape := queryShape_eq_front_append (p := p) vk F
  have hmem_last : ∀ u ∈ queryShape vk F, u.1 = none → u = (none, Rotation.cur) := by
    intro u hu hun
    rw [hshape] at hu
    simp only [List.mem_append, List.mem_singleton] at hu
    rcases hu with hu | rfl
    · exact absurd hun (queryShapeFront_slot_ne_none (p := p) vk F hu)
    · rfl
  rw [hmem_last s hs hsn, hmem_last t ht htn]

open Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Grouping
open Midfall.Security.Opening
open Midfall.Security.Abstract.Formulas
open Midfall.Gen (ProtocolPlan ProofPoint)

set_option maxHeartbeats 2000000 in
theorem openSteps_and_x3cut_s
    (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    let ch := Midfall.Security.Abstract.Abs.challenges H E F vk inst ms
    ∃ (rd : Reads (Fr p) G₁)
      (S : OpenSteps E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd t₁),
      (if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3) = ch.x3 ∧
      rd.qEvals = (Abs.parse vk F ms).qEvals ∧
      rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) .fCom = (Abs.parse vk F ms).fCom ∧
      rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) .pi = (Abs.parse vk F ms).pi ∧
      rd.x1 = ch.x1 ∧ rd.x2 = ch.x2 ∧ rd.x4 = ch.x4 := by
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, evalMsgs, openMsgs,
    rdT, s, hmsEq, hfirstRun, hrest⟩ :=
    firstT_run E H F vk inst P0 rfl hk.trace ms hms
  dsimp only at hrest
  obtain ⟨hPtsT, hUserT, hThetaT, hBetaT, hGammaT, hTrashT, hYT, hXT, hEvalsT, hStateT,
    hRestT, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen, hevalLen, hopenSlots,
    hTraceG1, hLimbG1, hEvalFr⟩ := hrest
  obtain ⟨htr, halg, hSame, hptsLenT, hevalsLenT, huserLenT⟩ :=
    firstT_mirror E H F vk inst hE hk hni ms rdT s hfirstRun tr alg t₁ hrun
  obtain ⟨fCom0, qEvals0, pi0, hopenMsg, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) openMsgs hopenSlots
  have hevalLen' : evalMsgs.length = (evalReads vk F).length := by
    rw [hevalLen, evals_length_ofKey vk F hk.trace.counts]
  have hdropPrefix := drop_prefixCount_eq vk F phaseChunks multMsgs permMsgs trashMsgs
    limbMsgs evalMsgs openMsgs ms hmsEq hphaseLen hmultLen hpermLen htrashLen hlimbLen
  have hdropSum : ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum =
      evalMsgs ++ openMsgs := by
    rw [prefix_sum_eq_prefixCount, hdropPrefix]
  let stOpen := chainEnd H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let blocksOpen := blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)
  have hfieldsOpen : chainFields (p := p) H stOpen blocksOpen =
      chainFields (p := p) H stOpen
        (blocks.go E (openingRounds vk F)
          (evalMsgs ++ (Msg.g1 fCom0 :: (qEvals0.map Msg.fr ++ [Msg.g1 pi0])))) := by
    simp only [blocksOpen, hopenMsg]
  have hEndOpen : chainEnd H stOpen blocksOpen =
      chainEnd H stOpen
        (blocks.go E (openingRounds vk F)
          (evalMsgs ++ (Msg.g1 fCom0 :: (qEvals0.map Msg.fr ++ [Msg.g1 pi0])))) := by
    simp only [blocksOpen, hopenMsg]
  have hsShape : s = ⟨stOpen ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ := by
    cases s with
    | mk st rest =>
        simp only [Sponge.mk.injEq]
        exact ⟨hStateT, hRestT⟩
  let bOpen : OpenReads (Fr p) G₁ :=
    { x1 := (chainFields (p := p) H stOpen blocksOpen).getD 0 0
      x2 := (chainFields (p := p) H stOpen blocksOpen).getD 1 0
      fCom := fCom0
      x3 := cutX3 false ((chainFields (p := p) H stOpen blocksOpen).getD 2 0)
      qEvals := qEvals0
      x4 := (chainFields (p := p) H stOpen blocksOpen).getD 3 0
      pi := pi0 }
  have hrunOpenT : (openT (q := p) E.g1 H false (pointSetCount vk F)).run s =
      some (bOpen, ⟨chainEnd H stOpen blocksOpen, []⟩) := by
    rw [hsShape]
    have h := openT_run_of_slots E H false vk F stOpen evalMsgs fCom0 qEvals0 pi0
      hevalLen' hqLen
    dsimp only at h
    rw [← hfieldsOpen, ← hEndOpen] at h
    simpa [bOpen, blocksOpen, hopenMsg] using h
  let rd : Reads (Fr p) G₁ := Reads.ofParts rdT bOpen
  have hopen : rd.opening P0 = bOpen :=
    opening_ofParts_gen P0 rdT bOpen hptsLenT
  have hptsLen : rd.pts.length = P0.points.length := by
    change (rdT.pts ++ [bOpen.fCom, bOpen.pi]).length = P0.points.length
    simpa using hptsLenT
  obtain ⟨S⟩ := openSteps_of_openT E H F vk P0 rd t₁ s
    ⟨chainEnd H stOpen blocksOpen, []⟩ bOpen hE.codec hE.small hSame hrunOpenT rfl hopen hptsLen
  -- parse matches the opening split
  have hdropPref : ms.drop (prefixCount vk F) = evalMsgs ++ openMsgs := by
    have h := hdropSum
    rw [prefix_sum_eq_prefixCount vk F] at h
    exact h
  have hparseRest : ms.drop ((commitReads vk F).length + (evalReads vk F).length) =
      openMsgs := by
    have hlen : (commitReads vk F).length + (evalReads vk F).length =
        prefixCount vk F + (evalReads vk F).length := by
      rw [commitReads_length_prefixCount vk F]
    rw [hlen, ← List.drop_drop, hdropPref, ← hevalLen', List.drop_left]
  have hscalars_fr : ∀ (xs : List (Fr p)),
      Abstract.scalarsOf (xs.map (fun x => (Msg.fr x : Msg (Fr p) G₁))) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change x :: Abstract.scalarsOf (xs.map (fun x => (Msg.fr x : Msg (Fr p) G₁))) = x :: xs
        rw [ih]
  have hpoints_g1 : ∀ (Q : G₁) (xs : List (Msg (Fr p) G₁)),
      Abstract.points (Msg.g1 Q :: xs) = Q :: Abstract.points xs := by
    intro Q xs
    change List.filterMap (fun m => match m with | .g1 Q => some Q | .fr _ => none)
      (Msg.g1 Q :: xs) = Q :: List.filterMap (fun m => match m with
        | .g1 Q => some Q | .fr _ => none) xs
    simp
  have hparseFCom : (Midfall.Security.Abstract.Abs.parse vk F ms).fCom = fCom0 := by
    unfold Midfall.Security.Abstract.Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    simp only [List.take_succ_cons, List.take_zero, List.drop_zero, List.cons_append,
      List.nil_append, List.append_assoc]
    change (Abstract.points [Msg.g1 fCom0]).headD 1 = fCom0
    rw [hpoints_g1 fCom0 []]
    rfl
  have hparseQ : (Midfall.Security.Abstract.Abs.parse vk F ms).qEvals = qEvals0 := by
    unfold Midfall.Security.Abstract.Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    have hdrop1 : (Msg.g1 fCom0 :: (qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++
        [Msg.g1 pi0])).drop 1 =
        qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++ [Msg.g1 pi0] := rfl
    rw [hdrop1]
    have htake : (qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++ [Msg.g1 pi0]).take
        (pointSetCount vk F) = qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) := by
      rw [List.take_append, List.length_map, ← hqLen]
      simp
    rw [htake, hscalars_fr]
  have hparsePi : (Midfall.Security.Abstract.Abs.parse vk F ms).pi = pi0 := by
    unfold Midfall.Security.Abstract.Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    have hdrop : (Msg.g1 fCom0 :: (qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++
        [Msg.g1 pi0])).drop (1 + pointSetCount vk F) = [Msg.g1 pi0] := by
      rw [← hqLen, Nat.add_comm 1 qEvals0.length, List.drop_succ_cons,
        ← List.length_map (f := fun x => (Msg.fr x : Msg (Fr p) G₁)), List.drop_left]
    rw [hdrop]
    change (Abstract.points [Msg.g1 pi0]).headD 1 = pi0
    rw [hpoints_g1 pi0 []]
    rfl
  -- the opening challenge x3 is the cut of the stored field
  let ps := (P0.advicePhases.map List.length).zip (P0.challengePhases.map List.length)
  let nU := (ps.map Prod.snd).sum
  let fieldsPrefix := chainFields (p := p) H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let openingFields := chainFields (p := p) H stOpen blocksOpen
  have hfieldsPrefixLen : fieldsPrefix.length = nU + 6 := by
    dsimp only [fieldsPrefix]
    rw [chainFields_length, blocks_go_map_snd, traceRounds_eq_ofKey vk F hk.trace]
    simp [algebraRounds, ps, nU, P0, List.sum_append, List.map_append, List.append_assoc]
  have hps_snd : ps.map Prod.snd = P0.challengePhases.map List.length := by
    dsimp only [ps, P0]
    exact List.map_snd_zip (by simp [Midfall.Gen.ProtocolPlan.ofKey])
  have hchLen : P0.challengePhases.map List.length =
      vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph) := by
    simp only [P0, Midfall.Gen.ProtocolPlan.ofKey, List.map_map]
    congr 1
    funext ph
    exact (phaseChallenges_eq_gen_length vk.cs hk.trace.challengeSize ph).symm
  have hnUeq : nU = (vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph)).sum := by
    dsimp only [nU]
    rw [hps_snd, hchLen]
  let csFull : List (Fr p) :=
    (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest
  let fieldsAll : List (Fr p) :=
    chainFields (p := p) H (head E vk inst) (blocks.go E (rounds vk F) ms)
  have hcsFull : csFull = fieldsAll := by
    dsimp only [csFull, fieldsAll]
    rw [← chainFields_eq_map_chainDigests, chainFields_blocks]
  have hfieldsAll : fieldsAll = fieldsPrefix ++ openingFields := by
    have h1 : fieldsAll = chainFields (p := p) H (ByteArray.empty : Bytes)
        (blocks E vk F inst ms) := (chainFields_blocks E H vk F inst ms).symm
    rw [h1]
    have hsplit := chainFields_blocks_split E H F vk inst ms
    have hblockEq : blocks.go E (openingRounds vk F)
        (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum) = blocksOpen := by
      rw [hdropSum]
    rw [hsplit, hblockEq]
  have hAllActual : (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest =
      fieldsPrefix ++ openingFields := by
    simpa only [csFull] using hcsFull.trans hfieldsAll
  have hget2 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 8 0 =
      openingFields.getD 2 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 8 = (fieldsPrefix.drop nU).length + 2 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 2
  have hget0 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 6 0 =
      openingFields.getD 0 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    rw [← hlen]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 0
  have hget1 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 7 0 =
      openingFields.getD 1 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 7 = (fieldsPrefix.drop nU).length + 1 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 1
  have hget3 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 9 0 =
      openingFields.getD 3 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 9 = (fieldsPrefix.drop nU).length + 3 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 3
  have hAbsX3 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x3 =
      if F.truncatedChallenges then truncate E.field.numBits (openingFields.getD 2 0)
      else openingFields.getD 2 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    show (if F.truncatedChallenges then truncate E.field.numBits
      (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)
      else (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)) = _
    rw [hget2]
  have hAbsX1 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x1 =
      openingFields.getD 0 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    exact hget0
  have hAbsX2 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x2 =
      openingFields.getD 1 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    exact hget1
  have hAbsX4 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x4 =
      openingFields.getD 3 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    exact hget3
  have hrdx1 : rd.x1 = openingFields.getD 0 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields]
  have hrdx2 : rd.x2 = openingFields.getD 1 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields]
  have hrdx3 : rd.x3 = openingFields.getD 2 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields, cutX3]
  have hrdx4 : rd.x4 = openingFields.getD 3 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields]
  have hrdF : rd.ptNamed P0 .fCom = fCom0 := by
    have h := congrArg (fun o : OpenReads (Fr p) G₁ => o.fCom) hopen
    simpa [Reads.opening, bOpen] using h
  have hrdPi : rd.ptNamed P0 .pi = pi0 := by
    have h := congrArg (fun o : OpenReads (Fr p) G₁ => o.pi) hopen
    simpa [Reads.opening, bOpen] using h
  have hrdQ : rd.qEvals = qEvals0 := by
    have h := congrArg (fun o : OpenReads (Fr p) G₁ => o.qEvals) hopen
    simpa [Reads.opening, bOpen] using h
  refine ⟨rd, S, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hrdx3, ← hAbsX3]
  · rw [hrdQ, ← hparseQ]
  · rw [hrdF, ← hparseFCom]
  · rw [hrdPi, ← hparsePi]
  · rw [hrdx1, ← hAbsX1]
  · rw [hrdx2, ← hAbsX2]
  · rw [hrdx4, ← hAbsX4]


/-- `slotPoly` depends only on the key slot of a commitment (C35). -/
theorem slotPoly_eq_of_slotOf_eq {Cm₁ Cm₂ : Type} (C : Circuit (Fr p)) (h : Honest C N)
    (lin : Polynomial (Fr p)) {a : CommitmentReference (Fr p) Cm₁}
    {b : CommitmentReference (Fr p) Cm₂} (hab : slotOf a = slotOf b) :
    slotPoly C h lin a = slotPoly C h lin b := by
  cases a <;> cases b <;> simp [slotOf] at hab ⊢
  all_goals try subst_vars; rfl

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

set_option maxHeartbeats 2000000 in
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
  classical
  let ms := honestMsgs (P := P) h τ
  let ch := honestCh (P := P) H E F vk inst h τ
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  let lin := linPoly F vk C h inst ch
  let poly := slotPoly (Cm := Unit) C h lin
  let polys : Fin qs.size → Polynomial (Fr p) :=
    fun k => slotPoly C h lin qs[k].commitment
  have hmsched : ms.map Msg.slot = schedule vk F :=
    honestMsgs_schedule E F τ vk inst h ch hk hI hN
  obtain ⟨rd, Sst, hx3cut, hrdQ, hrdF, hrdPi, hrdx1, hrdx2, hrdx4⟩ :=
    openSteps_and_x3cut_s E H F vk inst ms tr alg t₁ hE hk.shape hmsched hni hrun
  obtain ⟨S, hS, hqE, hfP, hpP⟩ := hI.opening
  have hqkeep : QueriesHonest (P := P) F vk h inst (honestCh (P := P) H E F vk inst h τ) τ qs := hq
  obtain ⟨hpoints, hslots, hvals, hwf⟩ := hq
  -- the key's query shape has a single linear query: the last one
  have hshapeLen : qs.toList.length = (queryShape vk F).length := by
    have := congrArg List.length hslots
    simpa using this
  have hslotsAt : ∀ (k : ℕ) (hkq : k < qs.toList.length),
      slotOf qs.toList[k].commitment =
        ((queryShape vk F)[k]'(by rw [← hshapeLen]; exact hkq)).1 := by
    intro k hkq
    have hks : k < (queryShape vk F).length := by rw [← hshapeLen]; exact hkq
    have h := congrArg (fun l => l[k]?) hslots
    simp only [List.getElem?_map, List.getElem?_eq_getElem hkq,
      List.getElem?_eq_getElem hks, Option.map_some, Option.some.injEq] at h
    exact h
  have hlin_unique : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = none → slotOf q2.commitment = none → q1 = q2 := by
    intro q1 hq1 q2 hq2 h1 h2
    obtain ⟨k1, hk1, rfl⟩ := List.getElem_of_mem hq1
    obtain ⟨k2, hk2, rfl⟩ := List.getElem_of_mem hq2
    have hks1 : k1 < (queryShape vk F).length := by rw [← hshapeLen]; exact hk1
    have hks2 : k2 < (queryShape vk F).length := by rw [← hshapeLen]; exact hk2
    have hn1 : ((queryShape vk F)[k1]'hks1).1 = none := by
      rw [← hslotsAt k1 hk1]; exact h1
    have hn2 : ((queryShape vk F)[k2]'hks2).1 = none := by
      rw [← hslotsAt k2 hk2]; exact h2
    have hlast1 := queryShape_slot_none_eq_last vk F hks1 hn1
    have hlast2 := queryShape_slot_none_eq_last vk F hks2 hn2
    have hk : k1 = k2 := by omega
    subst hk
    rfl
  -- the grouping comparison is slot equality
  have hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (slotOf q1.commitment = slotOf q2.commitment) := by
    intro q1 hq1 q2 hq2
    cases hc1 : q1.commitment with
    | onePiece s1 Q1 =>
      cases hc2 : q2.commitment with
      | onePiece s2 Q2 =>
        simp only [kzgCommitBeq, slotOf]
        rw [Bool.eq_iff_iff, beq_iff_eq]
        simp
      | linear pts ss ls =>
        simp [kzgCommitBeq, slotOf]
    | linear pts1 ss1 ls1 =>
      cases hc2 : q2.commitment with
      | onePiece s2 Q2 =>
        simp [kzgCommitBeq, slotOf]
      | linear pts2 ss2 ls2 =>
        have hqeq : q1 = q2 := by
          apply hlin_unique q1 hq1 q2 hq2
          · simp [hc1, slotOf]
          · simp [hc2, slotOf]
        have hcomEq : (CommitmentReference.linear pts1 ss1 ls1 : CommitmentReference (Fr p) G₁) =
            CommitmentReference.linear pts2 ss2 ls2 := by
          simpa [hc1, hc2] using congrArg VerifierQuery.commitment hqeq
        cases hcomEq
        rw [kzgCommitBeq_eq_decide]
        simp
  have hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment := by
    intro q1 hq1 q2 hq2 hsame
    obtain ⟨hc1v, hc1e⟩ := hvals q1 hq1
    obtain ⟨hc2v, hc2e⟩ := hvals q2 hq2
    have hpol : slotPoly C h lin q1.commitment =
        slotPoly C h lin q2.commitment :=
      slotPoly_eq_of_slotOf_eq C h lin hsame
    rw [← comValue_eq_refVal, ← comValue_eq_refVal, hc1v, hc2v, hpol]
  have hlab : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment := by
    intro q hq
    have hwfq := hwf q hq
    cases hc : q.commitment with
    | onePiece => trivial
    | linear pts scs labs =>
      unfold QueryCommitmentWF at hwfq
      rw [hc] at hwfq
      exact hwfq.2
  have htot : ∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms := by
    intro q hq
    have hwfq := hwf q hq
    cases hc : q.commitment with
    | onePiece slot Q =>
      exact ⟨#[(1, Q)], by simp [hc, CommitmentReference.asTerms]⟩
    | linear pts scs labs =>
      unfold QueryCommitmentWF at hwfq
      rw [hc] at hwfq
      refine ⟨((List.zip pts.toList scs.toList).map (fun p => (p.2, p.1))).toArray, ?_⟩
      have hbn : (pts.size != scs.size) = false := by
        simpa [bne_iff_ne] using hwfq.1
      simp [hc, CommitmentReference.asTerms, hbn]
  -- Model grouping from `honestSets`: its names are distinct and it is an `IsGrouping`.
  obtain ⟨S0, hS0ok, hSlen⟩ := honestSets_length_of_some F vk ch.x hS
  have hmodel_nodup : (rename (Midfall.Proofs.rotPoint vk ch.x)
      (shapeNames (queryShape vk F))).Nodup := by
    by_contra hn
    obtain ⟨e, he⟩ := (grouping_model vk (queryShape vk F) ch.x).2 hn
    rw [hS0ok] at he
    cases he
  obtain ⟨cmM, psM, hMrun, hMG⟩ :=
    (grouping_model vk (queryShape vk F) ch.x).1 hmodel_nodup
  have hS0eq : S0 = (cmM, psM) := by
    rw [hS0ok] at hMrun
    exact Except.ok.inj hMrun
  -- names of the actual queries are the key's names at `x`
  have hnamesActual : Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList =
      (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega ch.x s.2)) := by
    unfold Midfall.Proofs.Grouping.names
    apply List.ext_getElem
    · simp [hshapeLen]
    · intro i h1 h2
      have hkq : i < qs.toList.length := by simpa using h1
      have hks : i < (queryShape vk F).length := by rw [← hshapeLen]; exact hkq
      simp only [List.getElem_map]
      apply Prod.ext
      · exact hslotsAt i hkq
      · have h := congrArg (fun l => l[i]?) hpoints
        simp only [List.getElem?_map, List.getElem?_eq_getElem hkq,
          List.getElem?_eq_getElem hks, Option.map_some, Option.some.injEq] at h
        exact h
  have hnamesModel : Midfall.Proofs.Grouping.names Midfall.Gen.slotOf
      (modelQueries vk (queryShape vk F) ch.x).toList =
      (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega ch.x s.2)) := by
    rw [names_model]
    unfold rename shapeNames Midfall.Proofs.rotPoint
    rw [List.map_map]
    apply List.map_congr_left
    intro s _
    obtain ⟨slot, rot⟩ := s
    apply Prod.ext
    · rfl
    · cases rot <;> rfl
  have hnamesEq : Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList =
      Midfall.Proofs.Grouping.names Midfall.Gen.slotOf
        (modelQueries vk (queryShape vk F) ch.x).toList := by
    rw [hnamesActual, hnamesModel]
  have hmodelNodup : (Midfall.Proofs.Grouping.names Midfall.Gen.slotOf
      (modelQueries vk (queryShape vk F) ch.x).toList).Nodup := by
    rw [names_model]
    exact hmodel_nodup
  have hnd : (Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList).Nodup := by
    rw [hnamesEq]; exact hmodelNodup
  obtain ⟨cm, ps, hgrp, hG⟩ :=
    Midfall.Proofs.Grouping.grouping_ok (key := Schedule.slotOf) hbeq hnd
  have hps_eq : ps = psM := by
    rw [hG.points, hMG.points, hnamesEq]
  -- the honest grouping list `S` in terms of the model grouping
  have hSdef : S = (MultiPrepare.sortById (fun i => (((psM.getD i #[]).size, i)))
      (List.range psM.size)).map (fun i =>
      ((psM.getD i #[]).toList,
        (cmM.toList.filter (fun cd => cd.setIndex == i)).map (fun cd => cd.commitment))) := by
    unfold honestSets at hS
    rw [hS0ok] at hS
    rw [hS0eq] at hS
    simp only [Except.toOption, Option.some.injEq] at hS
    exact hS.symm
  let orderS := MultiPrepare.sortById (fun i => (((psM.getD i #[]).size, i)))
      (List.range psM.size)
  have hSdef' : S = orderS.map (fun i =>
      ((psM.getD i #[]).toList,
        (cmM.toList.filter (fun cd => cd.setIndex == i)).map (fun cd => cd.commitment))) := hSdef
  have horder : Midfall.Security.Opening.setOrder ps = orderS := by
    unfold Midfall.Security.Opening.setOrder orderS
    rw [hps_eq]
  have horderLen : orderS.length = psM.size := by
    unfold orderS
    rw [(Midfall.Proofs.sortById_perm
      (fun i => (((psM.getD i #[]).size, i))) (List.range psM.size)).length_eq,
      List.length_range]
  have hSlength : S.length = ps.size := by
    rw [hSdef']
    simp [horderLen, hps_eq]
  -- the entries of `S` at position `j`, in terms of the model grouping
  have hSget : ∀ (j : ℕ) (hj : j < S.length),
      S.getD j ([], []) =
        ((ps.getD (orderS.getD j 0) #[]).toList,
          (cmM.toList.filter (fun cd => cd.setIndex == orderS.getD j 0)).map
            (fun cd => cd.commitment)) := by
    intro j hj
    have hjord : j < orderS.length := by rw [horderLen, ← hps_eq]; rw [hSlength] at hj; exact hj
    rw [hSdef']
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hjord, Option.map_some, Option.getD_some]
    rw [← hps_eq]
  -- `Gen.slotOf` and `Schedule.slotOf` agree on model commitments
  have hgenSlot : ∀ c : CommitmentReference (Fr p) Unit,
      Midfall.Gen.slotOf c = Schedule.slotOf c := by
    intro c; cases c <;> rfl
  have hmodelQueriesList : (modelQueries vk (queryShape vk F) ch.x).toList =
      (queryShape vk F).map (modelQuery vk ch.x) := by
    simp [modelQueries]
  -- a model commitment is determined by its slot
  have hmodelCommit : ∀ cd ∈ cmM.toList,
      cd.commitment = Schedule.modelCom (Schedule.slotOf cd.commitment) := by
    intro cd hcd
    obtain ⟨q, hq, hqeq⟩ := hMG.src cd hcd
    rw [hmodelQueriesList] at hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    rw [hqeq]
    change Schedule.modelCom s.1 =
      Schedule.modelCom (Schedule.slotOf (Schedule.modelCom s.1))
    cases s.1 <;> rfl
  -- members of each model set and of the actual grouping have the same slot list
  have hmemberSlots : ∀ s : ℕ,
      (((cmM.toList.filter (fun cd => cd.setIndex == s)).map
          (fun cd => cd.commitment)).map (fun c => Schedule.slotOf c)) =
        (cm.toList.filter (fun cd => cd.setIndex == s)).map
          (fun cd => Schedule.slotOf cd.commitment) := by
    intro s
    have hmodelMap :
        ((cmM.toList.filter (fun cd => cd.setIndex == s)).map
          (fun cd => cd.commitment)).map (fun c => Schedule.slotOf c) =
        (cmM.toList.filter (fun cd => cd.setIndex == s)).map
          (fun cd => Midfall.Gen.slotOf cd.commitment) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro cd _
      exact (hgenSlot cd.commitment).symm
    rw [hmodelMap, hMG.keys_eq s]
    have hnamesEq' : Midfall.Proofs.Grouping.names Midfall.Gen.slotOf
        (modelQueries vk (queryShape vk F) ch.x).toList =
        Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList := hnamesEq.symm
    rw [hnamesEq']
    exact (hG.keys_eq s).symm
  -- `polyOf` of an actual member is `slotPoly` of its commitment
  have hpolyOf : ∀ cd ∈ cm.toList,
      polyOf qs polys cd.commitment = slotPoly C h lin cd.commitment := by
    intro cd hcd
    obtain ⟨q, hq, hqeq⟩ := hG.src cd hcd
    obtain ⟨k, hk⟩ := exists_index hq
    have hex : ∃ k : Fin qs.size, qs[k].commitment = cd.commitment :=
      ⟨k, by rw [hk, hqeq]⟩
    obtain ⟨k', hk'com, hk'poly⟩ := polyOf_spec (queries := qs) (polys := polys) hex
    rw [hk'poly]
    change slotPoly C h lin qs[k'].commitment = slotPoly C h lin cd.commitment
    rw [hk'com]
  let Γa : Opening.Grouped p := Opening.Grouped.ofArrays qs polys cm ps
  let Γ0 : Opening.Grouped p := groupedOf (slotPoly (Cm := Unit) C h lin) S
  have horderM : Midfall.Security.Opening.setOrder psM = orderS := by
    rw [← hps_eq]
    exact horder
  have hpts_cast : ∀ i : Fin ps.size,
      Γa.pts i = Γ0.pts (finCongr hSlength.symm i) := by
    intro i
    have hlt : i.1 < S.length := by rw [hSlength]; exact i.2
    simp only [Γa, Γ0, Opening.Grouped.ofArrays, groupedOf, horder, horderM,
      hSget i.1 hlt, finCongr_apply_coe]
  have hn_cast : ∀ i : Fin ps.size,
      Γa.n i = Γ0.n (finCongr hSlength.symm i) := by
    intro i
    have hlt : i.1 < S.length := by rw [hSlength]; exact i.2
    simp only [Γa, Γ0, Opening.Grouped.ofArrays, groupedOf, horder, horderM,
      hSget i.1 hlt, finCongr_apply_coe, members, List.length_map]
    have hmap := congrArg List.length (hmemberSlots (orderS.getD i.1 0))
    simp only [List.length_map, members] at hmap
    exact hmap.symm
  have hpoly_cast : ∀ (i : Fin ps.size) (j : Fin (Γa.n i)),
      Γa.poly i j = Γ0.poly (finCongr hSlength.symm i)
        ⟨j.1, by rw [← hn_cast i]; exact j.2⟩ := by
    intro i j
    have hlt : i.1 < S.length := by rw [hSlength]; exact i.2
    have hjlenModel : j.1 < ((cmM.toList.filter
        (fun cd => cd.setIndex == orderS.getD i.1 0)).map (fun cd => cd.commitment)).length := by
      have hn := hn_cast i
      have h := j.2
      simp only [Γa, Γ0, Opening.Grouped.ofArrays, groupedOf, horder, horderM,
        hSget i.1 hlt, finCongr_apply_coe, members, List.length_map] at hn h ⊢
      omega
    have hjlenActual : j.1 < (cm.toList.filter
        (fun cd => cd.setIndex == orderS.getD i.1 0)).length := by
      have h := j.2
      simp only [Γa, Opening.Grouped.ofArrays, horder, members] at h
      exact h
    have hmap := hmemberSlots (orderS.getD i.1 0)
    have hslotEq : Schedule.slotOf
        (((cmM.toList.filter (fun cd => cd.setIndex == orderS.getD i.1 0)).map
          (fun cd => cd.commitment))[j.1]'hjlenModel) =
        Schedule.slotOf ((cm.toList.filter
          (fun cd => cd.setIndex == orderS.getD i.1 0))[j.1]'hjlenActual).commitment := by
      have hAt := congrArg (fun l : List (Option CommitSlot) => l[j.1]?) hmap
      simp only [List.getElem?_map, List.getElem?_eq_getElem hjlenModel,
        List.getElem?_eq_getElem hjlenActual, Option.map_some, Option.some.injEq] at hAt
      exact hAt
    have hpoly0 : Γa.poly i j =
        polyOf qs polys (((cm.toList.filter
          (fun cd => cd.setIndex == orderS.getD i.1 0))[j.1]'hjlenActual).commitment) := by
      simp only [Γa, Opening.Grouped.ofArrays, horder, members]
    have hpoly1 : Γ0.poly (finCongr hSlength.symm i)
        ⟨j.1, by rw [← hn_cast i]; exact j.2⟩ =
        slotPoly (Cm := Unit) C h lin
          (((cmM.toList.filter (fun cd => cd.setIndex == orderS.getD i.1 0)).map
            (fun cd => cd.commitment))[j.1]'hjlenModel) := by
      change slotPoly (Cm := Unit) C h lin
        ((S.getD i.1 ([], [])).2.getD j.1 (Schedule.modelCom none)) = _
      rw [hSget i.1 hlt]
      rw [List.getD_eq_getElem _ _ hjlenModel]
    rw [hpoly0, hpoly1]
    rw [hpolyOf _ (List.mem_filter.mp (List.getElem_mem hjlenActual)).1]
    exact slotPoly_eq_of_slotOf_eq C h lin hslotEq.symm
  -- The number of point sets is the key's, hence so is the size of the grouping outputs.
  have hpsSize : ps.size = pointSetCount vk F := by
    have hpts : pointSetsAt vk F ch.x = some S0.2.size := by
      unfold pointSetsAt
      rw [hS0ok]
    have hSlenCount : S.length = pointSetCount vk F := by
      rw [hSlen]
      exact pointSetsAt_eq_count (Or.inr hk.shape.pointSets) hpts
    omega
  -- Build the batch data `qc, qe, pts` of phase A.
  obtain ⟨qc, qe, pts, hbuild, hqeSize, hptsSize, hsize_pts⟩ :=
    Midfall.Security.Assembly.T2Rows.buildQ_ok_of_grouping_pub
      (P := P) F E.field rd.x1 qs cm ps hG htot
  have hlab_cm : ∀ cd ∈ cm.toList, Opening.LabelsCover cd.commitment := by
    intro cd hcd
    obtain ⟨q, hq, hqc⟩ := hG.src cd hcd
    rw [hqc]
    exact hlab q hq
  obtain ⟨hqcSize, hqeSizeB, hptsSizeB, hbi⟩ :=
    Opening.buildQ_sound F E.field rd.x1 cm ps qc qe pts hbuild hlab_cm
  have hqcWf : ∀ m ∈ qc.toList, m.Wf := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hk' : k < ps.size := by simpa [hqcSize] using hk
    have hkq : k < qc.size := by simpa [hqcSize] using hk
    have hkList : k < qc.toList.length := by simpa using hkq
    have hget : qc.getD k MSMKZG.init = qc.toList[k] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkq]
      rw [Array.getElem_toList (h := hkList)]
      simp
    have hwf := (hbi k hk').2.1
    simpa [hget] using hwf
  -- Point sets of the grouping have distinct points.
  let Lg := Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList
  have hps_nodup : ∀ s < ps.size, (ps.getD s #[]).toList.Nodup := by
    intro s hs
    have hs_ord : s ∈ Midfall.Proofs.Grouping.order Lg := by
      rw [Midfall.Proofs.Grouping.mem_order]
      rw [← hG.size_eq]
      exact hs
    obtain ⟨e, heL, hk, -⟩ := Midfall.Proofs.Grouping.group_nonempty (L := Lg) hs_ord
    have hgp : (Midfall.Proofs.Grouping.groupPoints Lg s).Nodup :=
      (Midfall.Proofs.Grouping.groupPoints_of_key hnd hk).1
    have hgd := hG.getD s
    change (ps.getD s #[]).toList.Nodup
    rw [hgd]
    simpa using hgp
  have hpts_nd : ∀ i < pts.size, (pts.getD i #[]).toList.Nodup := by
    intro i hi
    have hi_ps : i < ps.size := by rwa [hptsSize] at hi
    have hrel := hbi i hi_ps
    rw [hrel.1]
    exact hps_nodup (setOrder ps |>.getD i 0)
      (Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi_ps)
  -- `x3` is not an evaluation point of the grouping.
  let x3 : Fr p := if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3
  have hx3eq : x3 = ch.x3 := hx3cut
  have hpts_fresh : ∀ i < pts.size, x3 ∉ (pts.getD i #[]).toList := by
    intro i hi hmem
    have hi_ps : i < ps.size := by rwa [hptsSize] at hi
    have hrel := hbi i hi_ps
    rw [hrel.1] at hmem
    set s := (setOrder ps).getD i 0
    have hslt : s < ps.size :=
      Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi_ps
    have hmemgp : x3 ∈ Midfall.Proofs.Grouping.groupPoints Lg s := by
      have hgd := hG.getD s
      rw [hgd] at hmem
      simpa using hmem
    have hmemPoints : x3 ∈ Midfall.Proofs.Grouping.points Lg := by
      unfold Midfall.Proofs.Grouping.groupPoints at hmemgp
      obtain ⟨n, hn, hget⟩ := List.mem_filterMap.mp hmemgp
      have hlt : n < (Midfall.Proofs.Grouping.points Lg).length := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        cases hget
      rw [List.getElem?_eq_getElem hlt] at hget
      have heq := Option.some.inj hget
      rw [← heq]
      exact List.getElem_mem hlt
    have hmemMap : x3 ∈ Lg.map Prod.snd := by
      unfold Midfall.Proofs.Grouping.points at hmemPoints
      exact Midfall.Proofs.Grouping.mem_firsts.mp hmemPoints
    obtain ⟨e, heL', he2⟩ := List.mem_map.mp hmemMap
    obtain ⟨q, hq, hqpair⟩ := by
      simpa [Lg, Midfall.Proofs.Grouping.names] using heL'
    have hqpt0 : q.point = e.2 := (Prod.mk.inj hqpair).2
    have hmemLg : (Schedule.slotOf q.commitment, q.point) ∈ Lg := by
      rw [hqpair]
      exact heL'
    have hmemShape : (Schedule.slotOf q.commitment, q.point) ∈
        (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega ch.x s.2)) := by
      rw [← hnamesActual]
      exact hmemLg
    obtain ⟨sq, hsq, hsqe⟩ := List.mem_map.mp hmemShape
    have hqpt : q.point = vk.domain.rotateOmega ch.x sq.2 := (Prod.mk.inj hsqe).2.symm
    have hx3ne := hN.x3Fresh sq hsq
    apply hx3ne
    rw [← hx3eq]
    rw [← he2, ← hqpt0, ← hqpt]
  -- Phase A.
  let mkA : (Array (MSMKZG (Fr p) G₁) × Array (Array (Fr p)) × Array (Array (Fr p))) →
      MultiPrepare.PhaseA (Fr p) G₁ := fun r2 =>
    { x1 := rd.x1, x2 := rd.x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 }
  let a : MultiPrepare.PhaseA (Fr p) G₁ := mkA (qc, qe, pts)
  have hAsize : a.qEvalSets.size = pointSetCount vk F := by
    change qe.size = pointSetCount vk F
    rw [hqeSize, hpsSize]
  have hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      .ok (a, Sst.a2) := by
    rw [Midfall.Security.Abstract.phaseA_run_steps E F vk P0 rd t₁ Sst qs]
    rw [Midfall.Security.Abstract.lift_bind_run]
    rw [hgrp]
    dsimp only
    change (((StateT.lift (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field rd.x1 cm ps) >>=
      fun r2 => pure (mkA r2)).run Sst.a2) = .ok (a, Sst.a2))
    rw [Midfall.Security.Abstract.lift_bind_run]
    rw [hbuild]
    dsimp only
    rw [Midfall.Security.Abstract.stateT_pure_run]
  -- Phase B.
  have hqEvalsLen : rd.qEvals.length = pointSetCount vk F := by
    have h := Midfall.Security.Abstract.tm_mapM_length
      (f := fun _ => tmRead (hashableFr (p := p))) Sst.qEvals
    simpa using h
  have hrdQeq : rd.qEvals = h.qEvals := by
    rw [hrdQ, parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN]
  have huLen : rd.qEvals.length = pts.size := by
    rw [hqEvalsLen, ← hpsSize, ← hptsSize]
  have hsize_pts' : ∀ i < pts.size, (pts.getD i #[]).size = (qe.getD i #[]).size := by
    intro i hi
    exact hsize_pts i (by rwa [hptsSize] at hi)
  obtain ⟨fe, hfe⟩ := Midfall.Security.Assembly.T2Rows.fEval_ok_of_arrays_pub
    pts qe rd.qEvals rd.x2 x3 (by rw [hqeSize, hptsSize]) huLen hpts_nd hsize_pts' hpts_fresh
  let mkB : Fr p → MultiPrepare.PhaseB (Fr p) G₁ := fun fEval =>
    { fCom := rd.ptNamed P0 .fCom, x3raw := rd.x3, x3 := x3,
      qEvalsOnX3 := rd.qEvals, fEval := fEval }
  let b : MultiPrepare.PhaseB (Fr p) G₁ := mkB fe
  have hB : (phaseB E.g1 E.field F a).run Sst.a2 = .ok (b, Sst.a5) := by
    rw [Midfall.Security.Abstract.phaseB_run_eq_lift E F vk P0 rd t₁ a Sst hAsize]
    change (((StateT.lift (MultiPrepare.fEval pts qe rd.qEvals rd.x2 x3) >>=
      fun fEval => pure (mkB fEval)).run Sst.a5) = .ok (b, Sst.a5))
    rw [Midfall.Security.Abstract.lift_bind_run]
    rw [hfe]
    dsimp only
    change (pure (mkB fe) : TranscriptM (MultiPrepare.PhaseB (Fr p) G₁)).run Sst.a5 =
      .ok (b, Sst.a5)
    rw [Midfall.Security.Abstract.stateT_pure_run]
  -- Phase C.
  obtain ⟨Cfin, hfin, hfinWf⟩ :=
    Midfall.Security.Assembly.T2Rows.finalCom_ok_pub F E.field rd.x4 qc (rd.ptNamed P0 .fCom) hqcWf
  obtain ⟨v, hv⟩ :=
    Midfall.Security.Assembly.T2Rows.vCalc_ok_pub F E.field rd.qEvals fe rd.x4
  let piVal : G₁ := rd.ptNamed P0 .pi
  let mkC : G₁ → MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ := fun pi =>
    let piMsm : MSMKZG (Fr p) G₁ := MSMKZG.appendTerm MSMKZG.init 1 pi (.custom "π")
    let scaledPi : MSMKZG (Fr p) G₁ :=
      { scalars := #[b.x3, v], bases := #[pi, P.g₁⁻¹],
        labels := #[.custom "π", .custom "-G"] }
    { x4 := rd.x4, finalCom := Cfin, v := v, pi := pi,
      dual := { left := piMsm, right := Cfin.addMsm scaledPi } }
  let c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ := mkC piVal
  have hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run Sst.a5 =
      .ok (c, Sst.a7) := by
    unfold phaseC
    rw [Midfall.Security.Abstract.tm_run_ok Sst.x4]
    have hfin' : MultiPrepare.finalCom F E.field a.qComs b.fCom rd.x4 = .ok Cfin := by
      simpa [a, b, mkA, mkB] using hfin
    have hv' : MultiPrepare.vCalc F E.field b.qEvalsOnX3 b.fEval rd.x4 = .ok v := by
      simpa [b, mkB] using hv
    rw [Midfall.Security.Abstract.lift_bind_run]
    rw [hfin']
    dsimp only
    rw [Midfall.Security.Abstract.lift_bind_run]
    rw [hv']
    dsimp only
    rw [Midfall.Security.Abstract.tm_run_ok Sst.pi]
    change (pure (mkC piVal) : TranscriptM (MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)).run Sst.a7 =
      .ok (c, Sst.a7)
    rw [Midfall.Security.Abstract.stateT_pure_run]
  have hA' : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ =
      .ok (a, Sst.a2) := by
    simpa [hE.dummy] using hA
  -- The three phases describe the run of `Grouped.ofRun` for the query polynomials.
  have hExpl : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N qs polys := by
    refine ⟨?_, ?_, ?_⟩
    · intro k
      -- Every query polynomial has degree `< N`.
      unfold polys
      have hNpos : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hk.fits
      have hlinDeg : (linPoly F vk C h inst ch).natDegree < N := by
        unfold linPoly
        refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
        · refine natDegree_list_sum_lt hNpos _ fun f hf => ?_
          rw [List.mem_map] at hf
          obtain ⟨i, hi, rfl⟩ := hf
          have hi' : i < h.limbs.length := List.mem_range.mp hi
          rw [List.getD_eq_getElem _ _ hi']
          exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (h.limbs_deg _ (List.getElem_mem hi'))
        · refine natDegree_list_sum_lt hNpos _ fun f hf => ?_
          rw [List.mem_map] at hf
          obtain ⟨cc, -, rfl⟩ := hf
          exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (natDegree_fixedPoly_lt (P := P) hk cc)
      cases hcom : qs[k].commitment with
      | onePiece slot Q =>
          cases slot with
          | advice proof col =>
              simpa [slotPoly, hcom] using h.advice_deg col
          | instance_ proof col =>
              simpa [slotPoly, hcom] using hNpos
          | permProduct proof i =>
              simpa [slotPoly, hcom] using h.prod_deg i
          | lookupM proof l =>
              simpa [slotPoly, hcom] using h.mult_deg l
          | lookupHelper proof l j =>
              simpa [slotPoly, hcom] using h.helper_deg l j
          | lookupAcc proof l =>
              simpa [slotPoly, hcom] using h.acc_deg l
          | trash proof i =>
              simpa [slotPoly, hcom] using h.trash_deg i
          | fixed cc =>
              simpa [slotPoly, hcom] using natDegree_fixedPoly_lt (P := P) hk cc
          | sigma i =>
              simpa [slotPoly, hcom] using natDegree_sigmaPoly_lt (P := P) hk i
          | anon i =>
              simpa [slotPoly, hcom] using hNpos
      | linear pts scs labs =>
          simpa [slotPoly, hcom, lin] using hlinDeg
    · intro k
      have hqk : qs[k] ∈ qs.toList := Array.getElem_mem_toList k.2
      have hval := (hvals qs[k] hqk).1
      simpa [polys, hval]
    · intro k k' hkk'
      have hq1 : qs[k] ∈ qs.toList := Array.getElem_mem_toList k.2
      have hq2 : qs[k'] ∈ qs.toList := Array.getElem_mem_toList k'.2
      have hslot : Schedule.slotOf qs[k].commitment = Schedule.slotOf qs[k'].commitment := by
        have h := hbeq qs[k] hq1 qs[k'] hq2
        rw [h] at hkk'
        exact of_decide_eq_true hkk'
      exact slotPoly_eq_of_slotOf_eq C h lin hslot
  have hlabFin : ∀ k : Fin qs.size, Opening.LabelsCover qs[k].commitment := fun k =>
    hlab qs[k] (Array.getElem_mem_toList k.2)
  have hfCom : b.fCom = commit (P := P) τ h.fPoly := by
    change rd.ptNamed P0 .fCom = _
    rw [hrdF, parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN]
  have hwPi : c.pi = commit (P := P) τ h.piPoly := by
    change piVal = _
    change rd.ptNamed P0 .pi = _
    rw [hrdPi, parse_honestMsgs_of_s E H F vk τ inst h ch hk hI hN]
  have hΓsort : Γa = Opening.Grouped.ofRun (G₂ := G₂) (Gₜ := Gₜ) qs polys := by
    exact (Opening.Grouped.ofRun_eq (polys := polys) hgrp).symm
  have hdesc : DescribesRun (P := P) E.field F qs a b c τ N polys h.fPoly h.piPoly Γa := by
    rw [hΓsort]
    exact Opening.phases_spec E.g1 E.field F qs t₁ Sst.a2 Sst.a5 Sst.a7 a b c
      hA hB hC τ N polys hExpl hlabFin h.fPoly h.piPoly hfCom hwPi
  have hbx1 : a.x1 = ch.x1 := (show a.x1 = rd.x1 from rfl).trans hrdx1
  have hbx2 : a.x2 = ch.x2 := (show a.x2 = rd.x2 from rfl).trans hrdx2
  have hbx3 : b.x3 = ch.x3 := (show b.x3 = x3 from rfl).trans hx3eq
  have hbx4 : c.x4 = ch.x4 := (show c.x4 = rd.x4 from rfl).trans hrdx4
  have hu : ∀ i : Fin Γa.m, b.qEvalsOnX3.getD i 0 = h.qEvals.getD i 0 := by
    intro i
    rw [show b.qEvalsOnX3 = rd.qEvals from rfl, hrdQeq]
  obtain ⟨g, t₂, hopen, hempty, hx3a, hL, hR⟩ :=
    opening_stage_corrected E H F τ vk inst h hE hI hN hni qs hqkeep hwf t₁ a b c
      Sst.a2 Sst.a5 Sst.a7 hA' hB hC Sst.empty polys Γa hΓsort hdesc hbx1 hbx2 hbx3 hbx4 hu
  -- The true values in the `ofArrays` grouping on its points.
  have hval_points : ∀ (i : Fin ps.size) (j : Fin (Γa.n i)) (z : Fr p),
      z ∈ Γa.pts i → Γa.val i j z = (Γa.poly i j).eval z := by
    intro i j z hz
    set s := (setOrder ps).getD i.1 0 with hsdef
    have hjlen : j.1 < (members cm s).length := by
      simpa [s, Γa, Opening.Grouped.ofArrays] using j.2
    let cd := (members cm s)[j.1]'hjlen
    have hzlist : z ∈ (ps.getD s #[]).toList := by
      simpa [s, Γa, Opening.Grouped.ofArrays] using List.mem_toFinset.mp hz
    change cd.evals.getD ((ps.getD s #[]).toList.idxOf z) 0 =
      (polyOf qs polys cd.commitment).eval z
    have hcd_filt : cd ∈ members cm s := by
      simpa [cd] using List.getElem_mem hjlen
    have hcd_mem : cd ∈ cm.toList := (List.mem_filter.mp hcd_filt).1
    have hcd_set : cd.setIndex = s := by
      have h := (List.mem_filter.mp hcd_filt).2
      simpa using h
    have hkeymem : Schedule.slotOf cd.commitment ∈
        Midfall.Proofs.Grouping.groupKeys Lg s := by
      rw [← hG.keys_eq s]
      exact List.mem_map_of_mem (f := fun cd : CD (Fr p) G₁ =>
        Schedule.slotOf cd.commitment) hcd_filt
    have hzgp : z ∈ Midfall.Proofs.Grouping.groupPoints Lg s := by
      have hgd := hG.getD s
      rw [hgd] at hzlist
      simpa using hzlist
    have hpair : (Schedule.slotOf cd.commitment, z) ∈ Lg :=
      ((Midfall.Proofs.Grouping.groupPoints_of_key hnd hkeymem).2 z).mp hzgp
    obtain ⟨q, hqmem, hqslot, hqpt⟩ := by
      simpa [Lg, Midfall.Proofs.Grouping.names] using hpair
    have hqmemList : q ∈ qs.toList := by simpa using hqmem
    have hqkeymem : Schedule.slotOf q.commitment ∈
        Midfall.Proofs.Grouping.groupKeys Lg s := by
      rw [hqslot]; exact hkeymem
    have hpairq : (Schedule.slotOf q.commitment, q.point) ∈ Lg :=
      List.mem_map.mpr ⟨q, hqmemList, rfl⟩
    have hgpIdx : (Midfall.Proofs.Grouping.groupPoints Lg s).idxOf q.point =
        (Midfall.Proofs.Grouping.numbers Lg (Schedule.slotOf q.commitment)).idxOf
          ((Midfall.Proofs.Grouping.points Lg).idxOf q.point) := by
      obtain ⟨-, -, h2⟩ := Midfall.Proofs.Grouping.mem_groupKeys hqkeymem
      unfold Midfall.Proofs.Grouping.groupPoints
      rw [h2, Midfall.Proofs.Grouping.filterMap_getElem? _ q.point
        fun m hm => Midfall.Proofs.Grouping.lt_points hm]
      have hp0 := Midfall.Proofs.Grouping.getD_idxOf (d := q.point)
        (Midfall.Proofs.Grouping.mem_points hpairq)
      have hmap := Midfall.Proofs.Grouping.idxOf_map
        (f := fun n => (Midfall.Proofs.Grouping.points Lg).getD n q.point)
        (Midfall.Proofs.Grouping.mem_numbers.mpr
          (Midfall.Proofs.Grouping.idxOf_mem_rowOf.mpr hpairq))
        (fun x hx y hy e => by
          have hx' := Midfall.Proofs.Grouping.lt_points hx
          have hy' := Midfall.Proofs.Grouping.lt_points hy
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx',
            List.getElem?_eq_getElem hy', Option.getD_some] at e
          exact (Midfall.Proofs.Grouping.firsts_nodup _).getElem_inj_iff.mp e)
      rwa [hp0] at hmap
    have hidx : ((ps.getD s #[]).toList.idxOf z) =
        (Midfall.Proofs.Grouping.numbers Lg (Schedule.slotOf q.commitment)).idxOf
          ((Midfall.Proofs.Grouping.points Lg).idxOf q.point) := by
      have hlist : (ps.getD s #[]).toList = Midfall.Proofs.Grouping.groupPoints Lg s := by
        rw [hG.getD s]
      rw [hlist, ← hqpt, hgpIdx]
    rw [hidx, Array.getD_eq_getD_getElem?, hG.evals cd hcd_mem q hqmemList hqslot]
    rw [hpolyOf cd hcd_mem, ← hqpt]
    rw [← slotPoly_eq_of_slotOf_eq C h lin hqslot]
    exact (hvals q hqmemList).2
  -- Align the `fin`, `r` and `v` formulas between `Γa` and `Γ0`.
  have hΓ0m : Γ0.m = ps.size := by
    change S.length = ps.size
    exact hSlength
  let e : Fin ps.size ≃ Fin Γ0.m := finCongr hSlength.symm
  have he_i : ∀ i : Fin ps.size, e i = finCongr hSlength.symm i := fun i => rfl
  have hq_cast : ∀ (w : ℕ → Fr p) (i : Fin ps.size), Γa.q w i = Γ0.q w (e i) := by
    intro w i
    unfold Opening.Grouped.q
    refine Fintype.sum_equiv (finCongr (hn_cast i))
      (fun j : Fin (Γa.n i) => Polynomial.C (w j) * Γa.poly i j)
      (fun j' : Fin (Γ0.n (e i)) => Polynomial.C (w j') * Γ0.poly (e i) j')
      (fun j => ?_)
    have hpolyEq : Γa.poly i j = Γ0.poly (e i) (finCongr (hn_cast i) j) := by
      refine (hpoly_cast i j).trans ?_
      congr 1
    rw [hpolyEq]
    simp only [finCongr_apply_coe]
  have hr_cast : ∀ (w : ℕ → Fr p) (i : Fin ps.size), Γa.r w i = Γ0.r w (e i) := by
    intro w i
    let zfun : Fr p → Fr p := fun z =>
      ∑ j : Fin (Γa.n i), w j * Γa.val i j z
    have hf : Γ0.r w (e i) = Lagrange.interpolate (Γa.pts i) id zfun := by
      apply Lagrange.eq_interpolate_of_eval_eq (s := Γa.pts i) (v := id) (r := zfun)
      · exact Set.injOn_id _
      · rw [hpts_cast i]
        unfold Opening.Grouped.r
        exact Lagrange.degree_interpolate_lt _ (Set.injOn_id _)
      · intro z hz
        have hz0 : z ∈ Γ0.pts (e i) := by
          rw [he_i i, ← hpts_cast i]
          exact hz
        change (Γ0.r w (e i)).eval z = zfun z
        rw [(Γ0).eval_r_of_mem w (e i) hz0]
        have hsum := Fintype.sum_equiv (finCongr (hn_cast i))
          (fun j : Fin (Γa.n i) => w j * Γa.val i j z)
          (fun j' : Fin (Γ0.n (e i)) => w j' * Γ0.val (e i) j' z)
          (fun j => ?_)
        · exact hsum.symm
        have hpolyEq : Γa.poly i j = Γ0.poly (e i) (finCongr (hn_cast i) j) := by
          refine (hpoly_cast i j).trans ?_
          congr 1
        calc w j * Γa.val i j z
            = w j * (Γa.poly i j).eval z := by rw [hval_points i j z hz]
          _ = w (finCongr (hn_cast i) j) *
                (Γ0.poly (e i) (finCongr (hn_cast i) j)).eval z := by
              rw [hpolyEq]
              simp only [finCongr_apply_coe]
          _ = w (finCongr (hn_cast i) j) *
                Γ0.val (e i) (finCongr (hn_cast i) j) z := rfl
    rw [hf]
    rfl
  have hfin_eq : Γa.fin (Opening.weight F E.field ch.x1) (Opening.weight F E.field ch.x4) h.fPoly =
      Γ0.fin (Opening.weight F E.field ch.x1) (Opening.weight F E.field ch.x4) h.fPoly := by
    unfold Opening.Grouped.fin
    change (∑ i : Fin ps.size,
        Polynomial.C (Opening.weight F E.field ch.x4 i) *
          Γa.q (Opening.weight F E.field ch.x1) i) +
        Polynomial.C (Opening.weight F E.field ch.x4 ps.size) * h.fPoly =
      (∑ j : Fin Γ0.m,
        Polynomial.C (Opening.weight F E.field ch.x4 j) *
          Γ0.q (Opening.weight F E.field ch.x1) j) +
        Polynomial.C (Opening.weight F E.field ch.x4 Γ0.m) * h.fPoly
    have hsum : (∑ i : Fin ps.size,
        Polynomial.C (Opening.weight F E.field ch.x4 i) *
          Γa.q (Opening.weight F E.field ch.x1) i) =
      (∑ j : Fin Γ0.m,
        Polynomial.C (Opening.weight F E.field ch.x4 j) *
          Γ0.q (Opening.weight F E.field ch.x1) j) := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have hval : (e i : ℕ) = (i : ℕ) := rfl
      rw [hval, hq_cast (Opening.weight F E.field ch.x1) i]
    rw [hsum]
    exact congrArg (fun a => (∑ j : Fin Γ0.m,
        Polynomial.C (Opening.weight F E.field ch.x4 j) *
          Γ0.q (Opening.weight F E.field ch.x1) j) +
        Polynomial.C (Opening.weight F E.field ch.x4 a) * h.fPoly)
      hΓ0m.symm
  have hfE_cast : Γa.fEval (Opening.weight F E.field ch.x1) ch.x2 ch.x3
        (fun i => h.qEvals.getD i 0) =
      Γ0.fEval (Opening.weight F E.field ch.x1) ch.x2 ch.x3
        (fun i => h.qEvals.getD i 0) := by
    unfold Opening.Grouped.fEval
    refine Fintype.sum_equiv e _ _ fun i => ?_
    have hval : (e i : ℕ) = (i : ℕ) := rfl
    have hpt := hpts_cast i
    have hpt' : Γa.pts i = Γ0.pts (e i) := by rw [he_i i]; exact hpt
    have hr := congrArg (Polynomial.eval ch.x3)
      (hr_cast (Opening.weight F E.field ch.x1) i)
    dsimp only
    rw [hval, hpt', hr]
  have hv_cast : Γa.v (Opening.weight F E.field ch.x1) (Opening.weight F E.field ch.x4)
        ch.x2 ch.x3 (fun i => h.qEvals.getD i 0) =
      Γ0.v (Opening.weight F E.field ch.x1) (Opening.weight F E.field ch.x4)
        ch.x2 ch.x3 (fun i => h.qEvals.getD i 0) := by
    unfold Opening.Grouped.v
    change (∑ i : Fin ps.size,
        Opening.weight F E.field ch.x4 i * h.qEvals.getD i 0) +
        Opening.weight F E.field ch.x4 ps.size *
          Γa.fEval (Opening.weight F E.field ch.x1) ch.x2 ch.x3
            (fun i => h.qEvals.getD i 0) =
      (∑ j : Fin Γ0.m,
        Opening.weight F E.field ch.x4 j * h.qEvals.getD j 0) +
        Opening.weight F E.field ch.x4 Γ0.m *
          Γ0.fEval (Opening.weight F E.field ch.x1) ch.x2 ch.x3
            (fun i => h.qEvals.getD i 0)
    have hsum : (∑ i : Fin ps.size,
        Opening.weight F E.field ch.x4 i * h.qEvals.getD i 0) =
      (∑ j : Fin Γ0.m,
        Opening.weight F E.field ch.x4 j * h.qEvals.getD j 0) := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      have hval : (e i : ℕ) = (i : ℕ) := rfl
      rw [hval]
    rw [hsum, hfE_cast]
    exact congrArg (fun a => (∑ j : Fin Γ0.m,
        Opening.weight F E.field ch.x4 j * h.qEvals.getD j 0) +
        Opening.weight F E.field ch.x4 a *
          Γ0.fEval (Opening.weight F E.field ch.x1) ch.x2 ch.x3
            (fun i => h.qEvals.getD i 0))
      hΓ0m.symm
  have hallPts : Γa.allPts = Γ0.allPts := by
    ext z
    simp only [Opening.Grouped.allPts, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨e i, ?_⟩
      rw [he_i i, ← hpts_cast i]
      exact hi
    · rintro ⟨j, hj⟩
      refine ⟨e.symm j, ?_⟩
      have h := hpts_cast (e.symm j)
      have h2 : finCongr hSlength.symm (e.symm j) = j :=
        (he_i (e.symm j)).symm.trans (e.apply_symm_apply j)
      have hej : Γ0.pts (finCongr hSlength.symm (e.symm j)) = Γ0.pts j :=
        congrArg Γ0.pts h2
      rw [h, hej]
      exact hj
  refine ⟨S, g, t₂, hS, hopen, hempty, ?_⟩
  refine ⟨?_, hL, ?_⟩
  · rw [← hallPts]
    exact hx3a
  · rw [hfin_eq, hv_cast] at hR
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
