import Midfall.Proofs.Algebra.Stages.TranscriptVEvals
import Midfall.Proofs.Algebra.Stages.TranscriptVPoints

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVAlgebra: `readAlgebra` follows the typed walk

## Purpose
The Reference's `readAlgebra` reads the quotient's limbs, squeezes `x`, reads all evaluations and
computes the powers of `x` and the evaluation of the public inputs. This file proves that it follows
`algebraT` and that its record is `algebraOf`. Layer: algebra (SPEC §10), part 2, group V1 of
docs/STAGES.md.

## Main definitions
* `recordOf`: the record from the limbs, `x`, the commitments and a naming of the evaluations.
* `instNames`: the names that an instance query reads.

## Main statements
* `readAlgebra_named`: `readAlgebra` with its arguments made explicit.
* `recordOf_named`: the record by name is `algebraOf`.
* `readAlgebra_follows'`: **`readAlgebra` follows the typed walk**, for every prime `q ≤ 2^256`.

## Proof strategy
The evaluations of the plan are cut into the blocks that the arguments read (`evals_blocks`), and
the rules of TranscriptVNames.lean compose the blocks. The trace is given for all reads that start
with the first ones, so one such reads can be chosen to make its commitments explicit.

## Assumptions
Fewer than `2^31` public inputs: else the count is cast to a negative `i32` and the window of
Lagrange values is wrong.

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
Rust `proofs/src/plonk/verifier.rs:283-439`; `Reference/Exec/Verifier.lean` (`readAlgebra`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-! ### The public column -/

/-- The bounds of the window of rotations when every query is in the current row. -/
theorem rotBounds_zero : ∀ l : List (Column × Rotation), (∀ e ∈ l, e.2.int = 0) →
    l.foldl (init := ((0 : Int), (0 : Int))) (fun st e => if e.2.int < st.1 then (e.2.int, st.2)
      else if e.2.int > st.2 then (st.1, e.2.int) else st) = (0, 0)
  | [], _ => rfl
  | e :: l, h => by
    rw [List.foldl_cons, h e List.mem_cons_self]
    exact rotBounds_zero l fun e he => h e (List.mem_cons_of_mem _ he)

/-- **The window of rotations**: for `n` public inputs the rows `0, …, n - 1`, if `n` fits in 31
    bits. With more, the port's cast to `i32` gives a negative end and the window is empty. -/
theorem window_eq {n : ℕ} (h : n < 2 ^ 31) :
    (if Permutation.wrapI32 (Permutation.asI32 n + 0) > Permutation.negI32 0 then
      List.map (fun i => Permutation.negI32 0 + i) (do
        let a ← List.range (Permutation.wrapI32 (Permutation.asI32 n + 0) -
          Permutation.negI32 0).toNat
        pure (a : Int))
      else []) = (List.range n).map fun i => (i : Int) := by
  have h0 : Permutation.negI32 0 = 0 := by decide
  have h1 : Permutation.wrapI32 (Permutation.asI32 n + 0) = n := by
    unfold Permutation.asI32 Permutation.wrapI32
    simp only [Int.ofNat_eq_natCast]
    split <;> split <;> omega
  rw [h0, h1]
  split
  · simp [← List.map_eq_flatMap]
  · have : n = 0 := by omega
    subst this; rfl

/-- One Lagrange value for each rotation. -/
theorem lIRange_size {F : Type} [Field F] [DecidableEq F] (d : EvaluationDomain F) (x xn : F)
    (l : List Int) : (d.lIRange x xn l).size = l.length := by
  simp [EvaluationDomain.lIRange, batchInvert_eq]

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

omit [Fact (Nat.Prime q)] in
/-- One proof, one public column. -/
theorem solInstances_eq (inst : Array (Fr q)) : solInstances inst = #[#[inst]] := by
  simp [solInstances]

/-- The inner product of the public inputs with their Lagrange values. -/
theorem publicEval_run (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q)) (x : Fr q) :
    computeInnerProduct inst (((instLagrange vk x inst.size).toList.drop 0).take
      inst.size).toArray = .ok (publicEvalOf vk inst x) := by
  have hl : (instLagrange vk x inst.size).size = inst.size := by simp [instLagrange, lIRange_size]
  unfold computeInnerProduct publicEvalOf
  rw [List.drop_zero, List.take_of_length_le (by simp [hl])]
  simp [hl]
  rfl

/-- The evaluation of one query of an instance column: the committed column's is in the proof, the
    public column's is computed. -/
def instNames (e : Column × Rotation) : List (CommitSlot × Int) :=
  if e.1.index < 1 then [(.instance_ 0 e.1.index, e.2.int)] else []

/-- **The names of the evaluations, block by block**, as the Reference reads them. `ls` and `ts` are
    the commitments of the lookups and of the trash arguments: only their numbers count. -/
theorem evals_blocks {F : Features} {vk : VerifyingKey (Fr q) G} {P : ProtocolPlan}
    (hk : TraceKey vk F P) (ls : List (Logup.Committed G)) (ts : List (Trash.Committed G))
    (hls : P.helpers = ls.map fun c => c.helperPolys.size) (hts : ts.length = P.trash) :
    P.evals = (vk.cs.instanceQueries.toList.mapIdx fun _ e => instNames e).flatten ++
      ((vk.cs.adviceQueries.toList.map fun e => (.advice 0 e.1.index, e.2.int)) ++
      (((openedQueries vk.cs.hasSimpleSelectorCol vk.cs.fixedQueries.toList).map
        fun e => (.fixed e.1, e.2)) ++
      (((List.range P.permColumns).map fun i => (.sigma i, 0)) ++
      (P.permEvals 0 P.permSets ++
      ((ls.mapIdx fun l c => lookupEvalNames l c.helperPolys.size).flatten ++
      (ts.mapIdx fun i _ => [(.trash 0 i, 0)]).flatten))))) := by
  have h1 : P.instanceQueries.map (fun e => ((.instance_ 0 e.1, e.2) : CommitSlot × Int)) =
      (vk.cs.instanceQueries.toList.mapIdx fun _ e => instNames e).flatten := by
    rw [hk.plan]
    simp only [ProtocolPlan.ofKey, Midfall.Gen.queryKeys, Schedule.committedColumns, hk.committed,
      ite_true]
    generalize vk.cs.instanceQueries.toList = l
    induction l with
    | nil => rfl
    | cons e l ih =>
      simp only [instNames] at ih ⊢
      by_cases h : e.1.index < 1 <;> simp_all
  have h2 : P.adviceQueries = vk.cs.adviceQueries.toList.map fun e => (e.1.index, e.2.int) := by
    rw [hk.plan]; rfl
  have h3 : P.fixedQueries =
      openedQueries vk.cs.hasSimpleSelectorCol vk.cs.fixedQueries.toList := by
    rw [hk.plan]; rfl
  have h4 : ProtocolPlan.lookupEvals 0 P.helpers =
      (ls.mapIdx fun l c => lookupEvalNames l c.helperPolys.size).flatten := by
    rw [lookupEvals_eq, hls]
    exact congrArg List.flatten (List.ext_getElem (by simp) fun i _ _ => by simp)
  have h5 : (List.range P.trash).map (fun i => ((.trash 0 i, 0) : CommitSlot × Int)) =
      (ts.mapIdx fun i _ => [(.trash 0 i, 0)]).flatten := by
    rw [flatten_mapIdx, hts]
  rw [ProtocolPlan.evals, h1, h2, h3, h4, h5]
  simp only [List.append_assoc, List.map_map]
  rfl

/-- **The record of `readAlgebra`, for the evaluations `f` by name**, and the values that were
    known before: the limbs, `x`, and the commitments `pc`, `ls`, `ts` of the permutation products,
    the lookups and the trash arguments. -/
def recordOf (P : ProtocolPlan) (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q))
    (limbs : Array G) (x : Fr q) (pc : Permutation.Committed G) (ls : List (Logup.Committed G))
    (ts : List (Trash.Committed G)) (f : CommitSlot × Int → Fr q) :
    Verifier.AlgebraRead (Fr q) G :=
  { nbCommitted := 1
    quotientLimbComs := limbs
    x := x
    splittingFactor := x ^ (vk.n - 1)
    xn := x ^ vk.n
    minRot := 0
    maxRot := 0
    maxInstanceLen := inst.size
    rotations := (List.range inst.size).map fun i => (i : Int)
    lIS := instLagrange vk x inst.size
    instanceEvals := #[(vk.cs.instanceQueries.toList.map fun e =>
      if e.1.index < 1 then f (.instance_ 0 e.1.index, e.2.int)
      else publicEvalOf vk inst x).toArray]
    adviceEvals := #[(vk.cs.adviceQueries.toList.map fun e =>
      f (.advice 0 e.1.index, e.2.int)).toArray]
    fixedEvals := (vk.cs.fixedQueries.toList.map fun e =>
      if vk.cs.hasSimpleSelectorCol e.1.index then 1
      else f (.fixed e.1.index, e.2.int)).toArray
    permutationsCommon := ⟨((List.range P.permColumns).map fun i => f (.sigma i, 0)).toArray⟩
    permutationsEvaluated := #[⟨pc, ((List.range P.permSets).map fun i =>
      permSetOf P P.permSets i f).toArray⟩]
    lookupsEvaluated := #[(ls.mapIdx fun l c => ⟨c, lookupSetOf l c.helperPolys.size f⟩).toArray]
    trashcansEvaluated := #[(ts.mapIdx fun i c => ⟨c, ⟨f (.trash 0 i, 0)⟩⟩).toArray] }

/-- **The record by name is `algebraOf`**: for reads `rd` with all evaluations, whose limbs are
    `limbs`. -/
theorem recordOf_named [One G] {P : ProtocolPlan} (vk : VerifyingKey (Fr q) G) (inst : Array (Fr q))
    (rd : Reads (Fr q) G) {limbs : List G}
    (hl : (List.range P.limbs).map (fun i => rd.ptNamed P (.limb i)) = limbs) :
    recordOf P vk inst limbs.toArray rd.x (permComsOf P rd) (P.helpers.mapIdx (lookupComsOf P rd))
      ((List.range P.trash).map fun i => ⟨rd.ptNamed P (.com (.trash 0 i))⟩)
      (fun e => rd.evalNamed P e.1 e.2) = algebraOf P vk inst rd := by
  subst hl
  have h1 : (P.helpers.mapIdx (lookupComsOf P rd)).mapIdx (fun l c =>
      (⟨c, lookupSetOf l c.helperPolys.size fun e => rd.evalNamed P e.1 e.2⟩ :
        Logup.Evaluated (Fr q) G)) =
      P.helpers.mapIdx fun l n => ⟨lookupComsOf P rd l n, lookupEvalsOf P rd l n⟩ :=
    List.ext_getElem (by simp) fun i _ _ => by simp [lookupSetOf, lookupEvalsOf, lookupComsOf]
  have h2 : ((List.range P.trash).map fun i =>
      (⟨rd.ptNamed P (.com (.trash 0 i))⟩ : Trash.Committed G)).mapIdx (fun i c =>
        (⟨c, ⟨rd.evalNamed P (.trash 0 i) 0⟩⟩ : Trash.Evaluated (Fr q) G)) =
      (List.range P.trash).map fun i =>
        ⟨⟨rd.ptNamed P (.com (.trash 0 i))⟩, ⟨rd.evalNamed P (.trash 0 i) 0⟩⟩ :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  unfold recordOf algebraOf
  rw [h1, h2]
  rfl

end

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash} {K : (CommitSlot × Int → Fr q) → Prop}

/-- **`readAlgebra`, with the evaluations by name.** -/
theorem readAlgebra_named (hq : q ≤ 2 ^ 256) (hc : G1CodecLaws E.g1) {F : Features}
    {vk : VerifyingKey (Fr q) G₁} {P : ProtocolPlan} (hk : TraceKey vk F P) (inst : Array (Fr q))
    (hni : inst.size < 2 ^ 31) (pc : Permutation.Committed G₁) (ls : List (Logup.Committed G₁))
    (ts : List (Trash.Committed G₁)) (hpc : pc.permutationProductCommitments.size = P.permSets)
    (hls : P.helpers = ls.map fun c => c.helperPolys.size) (hts : ts.length = P.trash) :
    Follows E H (fun alg (b : List G₁ × Fr q × List (Fr q)) => b.1.length = P.limbs ∧
        b.2.2.length = P.evals.length ∧ ∀ f, P.evals.map f = b.2.2 →
          alg = recordOf P vk inst b.1.toArray b.2.1 pc ls ts f)
      (Verifier.readAlgebra (p := q) E.g1 F vk #[pc] #[ls.toArray] #[ts.toArray] 1 1
        (solInstances inst))
      (do let limbs ← timesT (pointT E.g1) P.limbs
          let x ← squeezeT H
          let evals ← timesT scalarT P.evals.length
          return (limbs, x, evals)) := by
  have hlimbs : (if F.outerSingleHCommitment = true then 1 else vk.domain.getQuotientPolyDegree) =
      P.limbs := by rw [hk.plan]; rfl
  have hn : 1 ≤ vk.n := by rw [hk.rows]; exact Nat.one_le_two_pow
  unfold Verifier.readAlgebra
  rw [solInstances_eq]
  dsimp only
  rw [rotBounds_zero _ hk.rotations, hlimbs]
  refine Follows.bind ((Follows.point hc).timesLen _) fun _ limbs hl => ?_
  obtain ⟨rfl, hl⟩ := hl
  refine Follows.bind Follows.squeeze fun x _ hx => ?_
  subst hx
  refine Follows.lift (a := 0) rfl ?_
  have hx : x ^ (vk.n - 1) * x = x ^ vk.n := by rw [← pow_succ]; congr 1; omega
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Nat.zero_max, window_eq hni, powVartime_eq x (vk.n - 1), hx]
  -- the evaluations, in one block by name
  rw [← bind_pure (Bind.bind _ _ : TranscriptM _)]
  refine Follows.bind (R := Named (fun _ => True) P.evals (recordOf P vk inst limbs.toArray x pc ls
    ts)) ?_ fun alg bs h => Follows.pure ⟨hl, h.1, fun f hf => h.2 f trivial hf⟩
  show EvalsN E H (fun _ => True) P.evals _ _
  rw [evals_blocks hk ls ts hls hts]
  refine ReadsN.bind (Φ₁ := fun f => [vk.cs.instanceQueries.toList.map fun e =>
      if e.1.index < 1 then f (.instance_ 0 e.1.index, e.2.int) else publicEvalOf vk inst x]) ?_
    fun a₁ => ReadsN.bind (Φ₁ := fun f => [(vk.cs.adviceQueries.toList.map fun e =>
      f (.advice 0 e.1.index, e.2.int)).toArray]) ?_
    fun a₂ => ReadsN.bind (Φ₁ := fun f => (vk.cs.fixedQueries.toList.map fun e =>
      if vk.cs.hasSimpleSelectorCol e.1.index then 1
      else f (.fixed e.1.index, e.2.int)).toArray) ?_
    fun a₃ => ReadsN.bind (Φ₁ := fun f =>
      ⟨((List.range P.permColumns).map fun i => f (.sigma i, 0)).toArray⟩) ?_
    fun a₄ => ReadsN.bind (Φ₁ := fun f => [⟨pc, ((List.range P.permSets).map fun i =>
      permSetOf P P.permSets i f).toArray⟩]) ?_
    fun a₅ => ReadsN.bind (Φ₁ := fun f =>
      [ls.mapIdx fun l c => ⟨c, lookupSetOf l c.helperPolys.size f⟩]) ?_
    fun a₆ => ReadsN.bindEnd (Φ₁ := fun f =>
      [ts.mapIdx fun i c => ⟨c, ⟨f (.trash 0 i, 0)⟩⟩]) ?_
    fun a₇ => .pure fun f hf => ?_
  · refine ReadsN.single ((ReadsN.mapM _ (φ := fun _ e f => if e.1.index < 1 then
      f (.instance_ 0 e.1.index, e.2.int) else publicEvalOf vk inst x) fun i e he => ?_).imp rfl
        fun f _ => mapIdx_const _ _)
    have he := List.mem_of_getElem? he
    unfold instNames
    by_cases h : e.1.index < 1
    · simp only [h, ite_true]
      exact evalsN_one hq _
    · have h1 : e.1.index = 1 := by have := hk.instances e he; omega
      have hs : (((instLagrange vk x inst.size).toList.drop 0).take inst.size).length =
          inst.size := by simp [instLagrange, lIRange_size]
      simp only [h1, hk.rotations e he]
      rw [ite_eq_right (by decide), ite_eq_right (by decide)]
      show ReadsN E H scalarT _ [] (if ((((instLagrange vk x inst.size).toList.drop 0).take
        inst.size).length == inst.size) = true then StateT.lift (computeInnerProduct inst
          (((instLagrange vk x inst.size).toList.drop 0).take inst.size).toArray) else _) _
      rw [hs, ite_eq_left (beq_self_eq_true _), publicEval_run]
      exact ReadsN.pure fun f _ => by simp
  · refine ReadsN.single ((evalsN_many hq _ ?_).imp rfl fun f _ => ?_)
    · rw [List.length_map, Array.length_toList]
    · rw [List.map_map]; rfl
  · refine evalsN_fixed hq vk.cs ?_ ?_
    · rw [hk.selectors]
      exact (List.length_filter_le _ _).trans (by simp)
    · refine hk.counts.1.trans ?_
      unfold Schedule.openedFixedQueries openedQueries
      rw [List.filter_map, List.length_map]
      rfl
  · refine (evalsN_many hq ((List.range P.permColumns).map fun i => (.sigma i, 0)) ?_).bindEnd
      fun a => .pure fun f hf => by rw [hf.2, List.map_map]; rfl
    rw [List.length_map, List.length_range, hk.counts.2.1, hk.plan]; rfl
  · rw [← hpc]
    exact ReadsN.single (evalsN_perm hq P pc)
  · exact ReadsN.single (ReadsN.mapM ls fun l c _ => evalsN_lookup hq c l)
  · exact ReadsN.single (ReadsN.mapM ts fun i c _ => evalsN_trash hq c i)
  · obtain ⟨⟨⟨⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
    rfl

/-- **`readAlgebra` follows the typed walk from the limbs on.** -/
theorem readAlgebra_follows' (hq : q ≤ 2 ^ 256) (hc : G1CodecLaws E.g1) {F : Features}
    {vk : VerifyingKey (Fr q) G₁} {P : ProtocolPlan} (hk : TraceKey vk F P) (inst : Array (Fr q))
    (hni : inst.size < 2 ^ 31) (tr : VerifierTrace (Fr q) G₁) (a : FirstReads (Fr q) G₁)
    (ha : a.pts.length = P.commitments.length)
    (htr : ∀ rd, Extends P a rd → tr = traceOf P vk rd) :
    Follows E H (fun alg (b : FirstReads (Fr q) G₁) =>
        b.pts.length + 2 = P.points.length ∧ b.evals.length = P.evals.length ∧
        ∀ o : OpenReads (Fr q) G₁, Extends P a (.ofParts b o) ∧
          alg = algebraOf P vk inst (.ofParts b o))
      (Verifier.readAlgebra (p := q) E.g1 F vk tr.permutations tr.lookups tr.trashcans 1 1
        (solInstances inst))
      (algebraT E.g1 H P a) := by
  have hpts : P.points = (P.commitments.map .com ++ (List.range P.limbs).map .limb) ++
      [.fCom, .pi] := rfl
  have hlen : P.points.length = P.commitments.length + P.limbs + 2 := by simp [hpts, Nat.add_assoc]
  have hnd : P.points.Nodup := points_nodup (hk.plan ▸ commitments_nodup vk F)
  -- reads that start with `a`, whatever the limbs, the evaluations and the opening are
  have hext : ∀ (limbs : List G₁) (x : Fr q) (evals : List (Fr q)) (o : OpenReads (Fr q) G₁),
      limbs.length = P.limbs →
      Extends P a (.ofParts { a with pts := a.pts ++ limbs, x, evals } o) :=
    fun limbs x evals o hl =>
      { pts := by simp [Reads.ofParts]
        length := by simp [Reads.ofParts, ha, hl, hlen, Nat.add_assoc]
        user := rfl
        named := rfl }
  -- the trace is made from some such reads
  let o₀ : OpenReads (Fr q) G₁ := ⟨0, 0, 1, 0, [], 0, 1⟩
  let rd₀ : Reads (Fr q) G₁ :=
    .ofParts { a with pts := a.pts ++ List.replicate P.limbs 1, x := 0, evals := [] } o₀
  have h0 := htr rd₀ (hext _ _ _ _ List.length_replicate)
  have hall : ∀ rd, Extends P a rd → traceOf P vk rd₀ = traceOf P vk rd :=
    fun rd h => h0.symm.trans (htr rd h)
  subst h0
  rw [← bind_pure (Verifier.readAlgebra _ _ _ _ _ _ _ _ _)]
  have hT : algebraT E.g1 H P a = (do
      let limbs ← timesT (pointT E.g1) P.limbs
      let x ← squeezeT H
      let evals ← timesT scalarT P.evals.length
      return (limbs, x, evals)) >>= fun r =>
        pure { a with pts := a.pts ++ r.1, x := r.2.1, evals := r.2.2 } := by
    simp [algebraT]
  rw [hT]
  refine Follows.bind (readAlgebra_named hq hc hk inst hni (permComsOf P rd₀)
    (P.helpers.mapIdx (lookupComsOf P rd₀))
    ((List.range P.trash).map fun i => ⟨rd₀.ptNamed P (.com (.trash 0 i))⟩)
    (by simp [permComsOf]) (List.ext_getElem (by simp) fun i _ _ => by simp [lookupComsOf])
    (by simp)) fun alg r h => Follows.pure ?_
  obtain ⟨limbs, x, evals⟩ := r
  obtain ⟨h1, h2, h3⟩ := h
  dsimp only at h1 h2 h3 ⊢
  refine ⟨by simp [ha, h1, hlen], h2, fun o => ⟨hext limbs x evals o h1, ?_⟩⟩
  set rd := Reads.ofParts { a with pts := a.pts ++ limbs, x, evals } o with hrd
  have he := hext limbs x evals o h1
  have htr := hall rd he
  have hp : permComsOf P rd₀ = permComsOf P rd := by
    simpa [traceOf] using congrArg VerifierTrace.permutations htr
  have hl : P.helpers.mapIdx (lookupComsOf P rd₀) = P.helpers.mapIdx (lookupComsOf P rd) := by
    simpa [traceOf] using congrArg VerifierTrace.lookups htr
  have ht : ((List.range P.trash).map fun i =>
      (⟨rd₀.ptNamed P (.com (.trash 0 i))⟩ : Trash.Committed G₁)) =
      (List.range P.trash).map fun i => ⟨rd.ptNamed P (.com (.trash 0 i))⟩ := by
    simpa only [traceOf, Array.mk.injEq, List.cons.injEq, and_true, List.toArray_inj] using
      congrArg VerifierTrace.trashcans htr
  rw [h3 (fun e => rd.evalNamed P e.1 e.2) (evals_named hk.evals h2), hp, hl, ht]
  refine recordOf_named vk inst rd ?_
  have := prefix_named hnd he.length (pts := a.pts ++ limbs) (by simp [Reads.ofParts])
    (ns := P.commitments.map .com ++ (List.range P.limbs).map .limb)
    (by rw [hpts]; exact List.prefix_append _ _) (by simp [ha, h1])
  rw [List.map_append] at this
  simpa [Function.comp_def] using (List.append_inj this (by simp [ha])).2

end

end Midfall.Proofs.Algebra.Stages
