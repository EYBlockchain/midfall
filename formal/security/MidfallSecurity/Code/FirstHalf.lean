import MidfallSecurity.Code.Trace
import Midfall.Proofs.Algebra.Stages.TranscriptVAlgebra
import Midfall.Spec.Exclusions

/-!
# Code.FirstHalf: the first half of `verify` never panics

## What this file is
Stages 1 and 2 of T10 (chapter `docs/security/J-code.md` §4): the first half of the Reference
verifier, `prepareUpToAlgebra` (`plonk/verifier.rs:24-439`: `parse_trace`, the shape check, and
every read of `verify_algebraic_constraints` up to the last evaluation), raises no panic in the
Solidity shape, for any proof bytes, on a key with `TraceKey` and fewer than `2^31` public
inputs. Its trace and its `AlgebraRead` record have the sizes the later stages index with
(`AlgRows`).

## What it is for
`Code/NoPanic.lean`: the first half's panics are none of the allowed sites, so a panic of
`verify` happens after it, and the later stages need the sizes.

## Where it sits
Imports `Code/Trace.lean` (`parseTrace_safe`) and the main package's window lemmas
(`Proofs/Algebra/Stages/TranscriptVAlgebra.lean`: `rotBounds_zero`, `window_eq`,
`lIRange_size`, `solInstances_eq`).

## The main declarations
* `fill_length`: the simple-selector back-fill of `readFixedEvals` succeeds and gives one value
  per fixed query.
* `readFixedEvals_safe`, `permEvaluate_safe`, `logupEvaluate_safe`: the evaluation reads.
* `AlgRows`, `PermEvalOk`: the sizes.
* `readAlgebra_safe`: **`readAlgebra` never panics**.
* `firstHalf_safe`: **`prepareUpToAlgebra` never panics**, in the Solidity shape.

## How to read it
`readAlgebra` has four panic sites. `verifier.rs:348` (`i32::MIN.abs()`) needs an instance
rotation; `TraceKey.rotations` makes every one 0. `verifier.rs:366` (a public column past the
ones passed) needs an instance query of a column `≥ 2`; `TraceKey.instances` excludes it.
`verifier.rs:370` (the slice overruns the window of Lagrange values) needs `2^31` public inputs or
more (research 15 §2.2); `inst.size < 2^31` excludes it, by `window_eq`. `verifier.rs:410`
(`Vec::insert` past the end) needs more opened fixed queries than evaluations read;
`TraceKey.counts` makes the two equal. `utils/arithmetic.rs:83` is excluded by the `:370` check
just before it.

## What it does not do
Nothing about which proofs get through. Nothing about the values read.

## Trust
No axiom.
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference
open Midfall.Proofs.Algebra.Stages (TraceKey rotBounds_zero window_eq lIRange_size solInstances_eq
  openedQueries)

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-! ### The fixed evaluations -/

/-- **The back-fill of the simple selectors succeeds and gives one value per query.** If the list
    starts with `pre` and then one value for each query that is no simple selector's, the fold of
    `readFixedEvals` inserts a 1 at each simple selector's query and ends with `pre` and one value
    for each query. (`fill_ones` of the main package says which values; here only the length.) -/
theorem fill_length {F : Type} [One F] (simple : ℕ → Bool) (site : String) :
    ∀ (qs : List (Column × Rotation)) (pre vs : List F),
      vs.length = (openedQueries simple qs).length → ∃ out,
      (List.zip (List.range' pre.length qs.length) qs).foldlM (m := TranscriptM)
        (fun acc step => if simple step.2.1.index = true then
          StateT.lift (Verifier.listInsertAt acc step.1 1 site) else pure acc) (pre ++ vs) =
        pure (pre ++ out) ∧ out.length = qs.length
  | [], pre, vs, h => ⟨vs, rfl, by simpa [openedQueries] using h⟩
  | e :: qs, pre, vs, h => by
    -- As `fill_ones`: a simple selector's query inserts a 1 at the end of `pre`; another query
    -- moves the first value of `vs` to `pre`.
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldlM_cons]
    by_cases hs : simple e.1.index = true
    · have ho : openedQueries simple (e :: qs) = openedQueries simple qs := by
        simp [openedQueries, hs]
      rw [ho] at h
      obtain ⟨out, h1, h2⟩ := fill_length simple site qs (pre ++ [1]) vs h
      rw [List.length_append, List.length_singleton] at h1
      refine ⟨1 :: out, ?_, by simp [h2]⟩
      have hi : Verifier.listInsertAt (pre ++ vs) pre.length 1 site = .ok ((pre ++ [1]) ++ vs) := by
        simp [Verifier.listInsertAt]
      rw [ite_eq_left hs, hi, List.append_cons pre 1 out]
      exact h1
    · have ho : openedQueries simple (e :: qs) =
          (e.1.index, e.2.int) :: openedQueries simple qs := by simp [openedQueries, hs]
      rw [ho] at h
      match vs, h with
      | v :: vs, h =>
        obtain ⟨out, h1, h2⟩ := fill_length simple site qs (pre ++ [v]) vs (Nat.succ.inj h)
        rw [List.length_append, List.length_singleton] at h1
        refine ⟨v :: out, ?_, by simp [h2]⟩
        rw [ite_eq_right hs, pure_bind]
        simpa using h1

/-- **The fixed evaluations: no panic, one value per fixed query.** When the key reads one
    evaluation for each opened fixed query (`TraceKey.counts`, first conjunct), the back-fill
    never inserts past the end (`verifier.rs:410`). With more simple selectors than fixed
    columns the read fails with an ordinary error (`:400`). -/
theorem readFixedEvals_safe (cs : ConstraintSystem (Fr p))
    (hn : cs.numFixedColumns - cs.numSimpleSelectors =
      (cs.fixedQueries.toList.filter fun q => !cs.hasSimpleSelectorCol q.1.index).length) :
    Safe (fun _ => False) (Verifier.readFixedEvals cs)
      (fun fe => fe.size = cs.fixedQueries.size) := by
  -- The error branch; the read of `n` values (`Safe.readN`); then `fill_length` with `pre = []`.
  unfold Verifier.readFixedEvals
  refine Safe.guardWhen fun _ => ?_
  refine (Safe.readN _ _).bind fun vs hvs => ?_
  have hl : vs.toList.length = (openedQueries cs.hasSimpleSelectorCol cs.fixedQueries.toList).length := by
    rw [Array.length_toList, hvs, hn]
    simp [openedQueries, List.filter_map, Function.comp_def]
  obtain ⟨out, h1, h2⟩ := fill_length cs.hasSimpleSelectorCol "proofs/src/plonk/verifier.rs:410"
    cs.fixedQueries.toList [] vs.toList hl
  rw [List.nil_append, List.nil_append, List.length_nil, ← List.range_eq_range',
    Array.length_toList] at h1
  dsimp only
  rw [h1, pure_bind]
  exact Safe.pure' (by simp [h2])

/-! ### The argument evaluations -/

/-- **One permutation argument's evaluations have the shape the identities and the queries
    use**: one set per product commitment, and every set but the last has its third
    evaluation (`permutation.rs:225`, `permutation/verifier.rs:178`). -/
structure PermEvalOk {F G : Type} (e : Permutation.Evaluated F G) : Prop where
  /-- One set per product commitment. -/
  size : e.sets.size = e.coms.permutationProductCommitments.size
  /-- Every set but the last has `permutationProductLastEval`. -/
  last : ∀ (i : Nat) (s : Permutation.SetEvaluated F), e.sets[i]? = some s →
    i + 1 < e.sets.size → s.permutationProductLastEval.isSome

/-- **The permutation evaluations: no panic, `PermEvalOk`.** -/
theorem permEvaluate_safe (pc : Permutation.Committed G) :
    Safe (fun _ => False) (Permutation.Committed.evaluate (p := p) pc) PermEvalOk := by
  -- The loop over `List.range k` with the invariant: after `j` steps, `j` sets, and each set
  -- below `k - 1` has its third evaluation.
  unfold Permutation.Committed.evaluate
  refine Safe.bind (Q₁ := fun sets : Array (Permutation.SetEvaluated (Fr p)) =>
      sets.size = pc.permutationProductCommitments.size ∧
      ∀ (i : Nat) (s : Permutation.SetEvaluated (Fr p)), sets[i]? = some s →
        i + 1 < pc.permutationProductCommitments.size → s.permutationProductLastEval.isSome)
    ?_ fun sets h => Safe.pure' ⟨h.1, fun i s hs hi => h.2 i s hs (h.1 ▸ hi)⟩
  refine (Safe.forInYield (I := fun (pre : List Nat) (sets : Array (Permutation.SetEvaluated (Fr p))) =>
      sets.size = pre.length ∧
      ∀ (i : Nat) (s : Permutation.SetEvaluated (Fr p)), sets[i]? = some s →
        i + 1 < pc.permutationProductCommitments.size → s.permutationProductLastEval.isSome)
    _ ⟨rfl, by simp⟩ fun pre x suf sets hl hsets => ?_).imp (fun _ h => h)
      fun sets h => ⟨by simpa using h.1, h.2⟩
  obtain ⟨rfl, hk⟩ := range_eq_append hl
  refine (Safe.read _).bind fun a _ => (Safe.read _).bind fun b _ => ?_
  -- The new set, whatever its third evaluation, keeps the invariant when the evaluation is there
  -- for every set below `k - 1`.
  have key : ∀ l : Option (Fr p), (pre.length + 1 < pc.permutationProductCommitments.size →
      l.isSome) → Safe (fun _ => False)
        (pure (ForInStep.yield (sets.push (Permutation.SetEvaluated.mk a b l))) :
          TranscriptM (ForInStep (Array (Permutation.SetEvaluated (Fr p)))))
        fun r => ∃ b', r = .yield b' ∧ b'.size = (pre ++ [pre.length]).length ∧
          ∀ (i : Nat) (s : Permutation.SetEvaluated (Fr p)), b'[i]? = some s →
            i + 1 < pc.permutationProductCommitments.size → s.permutationProductLastEval.isSome := by
    intro l hl'
    refine Safe.pure' ⟨_, rfl, by simp [hsets.1], fun i s hs hi => ?_⟩
    rw [Array.getElem?_push] at hs
    split at hs
    · cases hs; subst_vars; rw [← hsets.1] at hl'; exact hl' hi
    · exact hsets.2 i s hs hi
  dsimp only
  split
  · rename_i h
    exact (Safe.read _).bind fun e _ => by
      simp only [pure_bind]; exact key (some e) fun _ => rfl
  · rename_i h
    simp only [pure_bind]
    exact key none fun h' => absurd (by omega) h

/-- **A lookup argument's evaluations: no panic, one helper evaluation per helper.** -/
theorem logupEvaluate_safe (lc : Logup.Committed G) :
    Safe (fun _ => False) (Logup.Committed.evaluate (p := p) lc)
      (fun e => e.committed = lc ∧ e.evaluated.helperEvals.size = lc.helperPolys.size) := by
  unfold Logup.Committed.evaluate
  exact (Safe.read _).bind fun _ _ => (Safe.readN _ _).bind fun hs hhs =>
    (Safe.read _).bind fun _ _ => (Safe.read _).bind fun _ _ => Safe.pure' ⟨rfl, hhs⟩

/-! ### `readAlgebra` -/

/-- **An inner product of two arrays of one size does not panic** (`utils/arithmetic.rs:83`). -/
theorem computeInnerProduct_safe {F : Type} [Field F] {a b : Array F}
    (h : a.size = b.size) (S : String → Prop) :
    SafeE S (fun _ => True) (computeInnerProduct a b) := by
  simp [computeInnerProduct, h, SafeE]
  exact trivial

/-- **The sizes of the `AlgebraRead` record that the later stages index with**: one instance
    evaluation per instance query and one advice evaluation per advice query in every row, one
    fixed evaluation per fixed query, one common permutation evaluation per sigma commitment,
    every permutation argument `PermEvalOk`, one helper evaluation per helper, the committed
    count passed in, and `xn = x^n`. -/
structure AlgRows (vk : VerifyingKey (Fr p) G) (nbCommitted : Nat)
    (alg : Verifier.AlgebraRead (Fr p) G) : Prop where
  /-- The number of committed instance columns is the one passed in. -/
  committed : alg.nbCommitted = nbCommitted
  /-- One instance evaluation per instance query, in every row. -/
  instances : ∀ row ∈ alg.instanceEvals.toList, row.size = vk.cs.instanceQueries.size
  /-- One advice evaluation per advice query, in every row. -/
  advice : ∀ row ∈ alg.adviceEvals.toList, row.size = vk.cs.adviceQueries.size
  /-- One fixed evaluation per fixed query, after the back-fill. -/
  fixed : alg.fixedEvals.size = vk.cs.fixedQueries.size
  /-- One common permutation evaluation per sigma commitment. -/
  common : alg.permutationsCommon.permutationEvals.size = vk.permutation.commitments.size
  /-- Every permutation argument's evaluations have their shape. -/
  perm : ∀ e ∈ alg.permutationsEvaluated.toList, PermEvalOk e
  /-- One helper evaluation per helper commitment. -/
  lookups : ∀ row ∈ alg.lookupsEvaluated.toList, ∀ e ∈ row.toList,
    e.evaluated.helperEvals.size = e.committed.helperPolys.size
  /-- `xn = x^n`. -/
  xn : alg.xn = alg.x ^ vk.n

/-- **`readAlgebra` never panics** in the Solidity shape (one proof, one committed instance
    column, the public inputs as the one public column).

    In words: on a key whose instance queries are all in the current row and of the two
    instance columns, which reads one evaluation per opened fixed query, and whose number of rows
    is a power of two, with fewer than `2^31` public inputs, `readAlgebra` either fails with an
    ordinary error (a short or malformed proof) or succeeds with a record of the sizes `AlgRows`.

    Hypotheses: `hrot`, `hinst`, `hcount`, `hrows` (the fields `rotations`, `instances`,
    `counts.1`, `rows` of `TraceKey`); `hni : inst.size < 2^31`.

    Proof strategy: statement by statement. The quotient limbs and `x` are reads. The rotation
    bounds are `(0, 0)` (`rotBounds_zero`), so `i32Abs 0` succeeds and the window is the rows
    `0, …, inst.size - 1` (`window_eq`); it has `inst.size` Lagrange values (`lIRange_size`),
    so the slice of an instance query of the public column is exactly `inst.size` long and the
    inner product's sizes agree. The other evaluations are reads, with `readFixedEvals_safe` and
    `permEvaluate_safe` for their shapes. -/
theorem readAlgebra_safe (g1 : G1Codec G) (F : Features) (vk : VerifyingKey (Fr p) G)
    (hrot : ∀ e ∈ vk.cs.instanceQueries.toList, e.2.int = 0)
    (hinst : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 2)
    (hcount : vk.cs.numFixedColumns - vk.cs.numSimpleSelectors =
      (vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).length)
    (hrows : vk.n = 2 ^ vk.domain.k)
    (perms : Array (Permutation.Committed G)) (lookups : Array (Array (Logup.Committed G)))
    (trash : Array (Array (Trash.Committed G))) (numProofs : Nat) (inst : Array (Fr p))
    (hni : inst.size < 2 ^ 31) :
    Safe (fun _ => False)
      (Verifier.readAlgebra (p := p) g1 F vk perms lookups trash 1 numProofs (solInstances inst))
      (AlgRows vk 1) := by
  have hn : 1 ≤ vk.n := by rw [hrows]; exact Nat.one_le_two_pow
  unfold Verifier.readAlgebra
  rw [solInstances_eq]
  dsimp only
  rw [rotBounds_zero _ hrot]
  refine (Safe.readN _ _).bind fun limbs _ => Safe.squeeze.bind fun x _ => ?_
  -- `i32Abs 0`, then the window of `inst.size` rows
  refine Safe.bind (Q₁ := fun a : Int => a = 0) (Safe.lift (SafeE.ok rfl)) fun absMin habs => ?_
  subst habs
  dsimp only
  have hmax : List.foldl max 0 (List.flatMap (fun row : Array (Array (Fr p)) =>
      List.map (fun col => col.size) row.toList) [#[inst]]) = inst.size := by simp
  rw [hmax, window_eq hni]
  generalize hlis : vk.domain.lIRange x (powVartime x (vk.n - 1) * x)
    ((List.range inst.size).map fun i => (i : Int)) = lis
  have hlisz : lis.size = inst.size := by rw [← hlis, lIRange_size]; simp
  -- the instance evaluations: a read, or an inner product of matching sizes
  refine Safe.bind (Q₁ := fun l : List (List (Fr p)) =>
      ∀ evs ∈ l, evs.length = vk.cs.instanceQueries.size)
    ((Safe.mapM (R := fun _ evs => evs.length = vk.cs.instanceQueries.size) _
      fun row hrow => ?_).imp (fun _ h => h) fun l hl => ?_) fun ie hie => ?_
  · refine (Safe.mapM (R := fun _ _ => True) _ fun q hq => ?_).imp (fun _ h => h)
      fun l hl => by rw [← hl.length_eq, Array.length_toList]
    simp only [List.mem_singleton] at hrow
    subst hrow
    split
    · exact (Safe.read _).imp (fun _ h => h) fun _ _ => trivial
    · rename_i hlt
      have h0 : q.1.index - 1 = 0 := by have := hinst q hq; omega
      rw [h0, hrot q hq]
      simp only [Array.getElem?_singleton, Int.sub_zero, Int.toNat_zero, List.drop_zero,
        List.length_take, Array.length_toList, hlisz, Nat.min_self, beq_self_eq_true, ite_true]
      refine Safe.lift ((computeInnerProduct_safe ?_ _).imp (fun _ h => h) fun _ _ => trivial)
      simp [hlisz]
  · exact forall₂_right hl fun _ _ h => h
  -- the advice evaluations: one block of `adviceQueries.size` per proof
  refine Safe.bind (Q₁ := fun l : List (Array (Fr p)) =>
      ∀ r ∈ l, r.size = vk.cs.adviceQueries.size)
    ((Safe.mapM (R := fun _ r => r.size = vk.cs.adviceQueries.size) _
      fun _ _ => Safe.readN _ _).imp (fun _ h => h) fun l hl => forall₂_right hl fun _ _ h => h)
    fun ae hae => ?_
  -- the fixed evaluations, with the back-fill
  refine (readFixedEvals_safe vk.cs hcount).bind fun fe hfe => ?_
  -- the common permutation evaluations
  refine Safe.bind (Q₁ := fun c : Permutation.CommonEvaluated (Fr p) =>
      c.permutationEvals.size = vk.permutation.commitments.size)
    (by unfold Permutation.VerifyingKey.evaluate
        exact (Safe.readN _ _).bind fun _ h => Safe.pure' h) fun pcm hpcm => ?_
  -- the permutation, lookup and trash evaluations
  refine Safe.bind (Q₁ := fun l : List (Permutation.Evaluated (Fr p) G) => ∀ e ∈ l, PermEvalOk e)
    ((Safe.mapM (R := fun _ e => PermEvalOk e) _ fun pc _ => permEvaluate_safe pc).imp
      (fun _ h => h) fun l hl => forall₂_right hl fun _ _ h => h) fun pe hpe => ?_
  refine Safe.bind (Q₁ := fun l : List (List (Logup.Evaluated (Fr p) G)) => ∀ row ∈ l,
      ∀ e ∈ row, e.evaluated.helperEvals.size = e.committed.helperPolys.size)
    ((Safe.mapM (R := fun _ row => ∀ e ∈ row,
        e.evaluated.helperEvals.size = e.committed.helperPolys.size) _ fun row _ =>
      (Safe.mapM (R := fun _ e => e.evaluated.helperEvals.size = e.committed.helperPolys.size) _
        fun lc _ => (logupEvaluate_safe lc).imp (fun _ h => h) fun e he => by
          rw [he.1]; exact he.2).imp (fun _ h => h)
        fun l hl => forall₂_right hl fun _ _ h => h).imp (fun _ h => h)
      fun l hl => forall₂_right hl fun _ _ h => h) fun le hle => ?_
  refine Safe.bind (Q₁ := fun _ => True)
    ((Safe.mapM (R := fun _ _ => True) _ fun row _ => (Safe.mapM (R := fun _ _ => True) _
      fun t _ => by
        unfold Trash.Committed.evaluate
        exact (Safe.read _).bind fun _ _ => Safe.pure' trivial).imp (fun _ h => h)
          fun _ _ => trivial).imp (fun _ h => h) fun _ _ => trivial) fun te _ => ?_
  -- the record
  refine Safe.pure' ⟨rfl, ?_, ?_, hfe, hpcm, ?_, ?_, ?_⟩
  · intro row hrow
    simp only [List.mem_map] at hrow
    obtain ⟨l, hl, rfl⟩ := hrow
    simpa using hie l hl
  · intro row hrow
    exact hae row (by simpa using hrow)
  · intro e he
    exact hpe e (by simpa using he)
  · intro row hrow e he
    simp only [List.mem_map] at hrow
    obtain ⟨l, hl, rfl⟩ := hrow
    exact hle l hl e (by simpa using he)
  · show powVartime x (vk.n - 1) * x = x ^ vk.n
    rw [Midfall.Proofs.powVartime_eq, ← pow_succ]
    congr 1
    omega

/-! ### The first half -/

section
variable {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p]

/-- **The first half of `verify` never panics** (stages 1 and 2 of `J-code.md` §4).

    In words: in the Solidity shape (the committed instance `solCommitted`, the public inputs as
    the one public column), on a key with `TraceKey` and fewer than `2^31` public inputs,
    `prepareUpToAlgebra` (`parse_trace`, the shape check of `verify_algebraic_constraints`, and
    every read up to the last evaluation) either fails with an ordinary error or returns a trace
    with `TraceRows` and a record with `AlgRows` and one committed instance column.

    Hypotheses: `hc : F.committedInstances = true` (`EnvOk.committed`), `hk : TraceKey vk F P`,
    `hni : inst.size < 2^31`.

    Proof strategy: `parseTrace_safe`; the shape check is an ordinary error; `nbCommitted` is the
    size of the one committed row, 1; `readAlgebra_safe`. -/
theorem firstHalf_safe (g1 : G1Codec G₁) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {P' : Midfall.Gen.ProtocolPlan} (hc : F.committedInstances = true) (hk : TraceKey vk F P')
    (inst : Array (Fr p)) (hni : inst.size < 2 ^ 31) :
    Safe (fun _ => False)
      (prepareUpToAlgebra g1 F vk (solCommitted (G₁ := G₁)) (solInstances inst))
      (fun r => TraceRows vk r.1 ∧ AlgRows vk 1 r.2) := by
  unfold prepareUpToAlgebra
  refine (parseTrace_safe g1 F vk hk.degree hk.chunks _ _).bind fun tr htr => ?_
  simp only [hc, ↓reduceIte]
  refine Safe.guardWhen fun _ => ?_
  have h1 : ((solCommitted (G₁ := G₁))[0]?.map (fun r => r.size)).getD 0 = 1 := rfl
  have h2 : (solInstances inst).size = 1 := rfl
  rw [h1, h2]
  refine (readAlgebra_safe g1 F vk hk.rotations hk.instances hk.counts.1 hk.rows _ _ _ 1 inst
    hni).bind fun alg halg => Safe.pure' ⟨htr, halg⟩

end

end Midfall.Security.Code
