import Midfall.Proofs.Algebra.Stages.Transcript
import Midfall.Proofs.Algebra.Meaning.FEval
import Midfall.Proofs.Algebra.Schedule.Queries
import Midfall.Proofs.Domain

/-!
# Midfall.Proofs.Algebra.Stages.Opening: the typed opening block (stage 6)

## Purpose
The opening argument as a function on field elements and points, shaped by the plan
(`Midfall.Gen.Plan.sets`): the function that the contract's block `Pcs.yul` computes on words
(group W6 of docs/STAGES.md), and that the Reference's `multiPrepare` computes after its reads
(group V6). It also fixes, for the comparison with the Reference, what the queries built by
`linearizeAt` must be (`QueriesMatch`). Layer: algebra (SPEC §10), the typed program.

## Main definitions
* `rotPoint` (`Midfall/Proofs/Domain.lean`): an opening point.
* `linComT`, `comT`, `evalT`: the linearized commitment, any opened commitment, any evaluation.
* `refValue`: the group value of a commitment as the Reference uses it.
* `QueriesMatch`: **the Reference's opening queries are the planned ones.**
* `powT`: a power of a batching challenge, cut to 128 bits when challenges are truncated.
* `setPointsT`, `setEvalsT`, `fEvalT`, `vT`, `finalComT`: the parts of the block, in its order.
* `openingT`: **the opening block**, field `opening` of `StageFns`.

## Main statements
* `powT_list`: the powers are the Reference's list `powers` or `truncatedPowers`.
* `openingT_eq_some`: the value of the block, when `f_eval` exists.
* `openingT_isSome_iff`: the block fails exactly when `x3` is an opening point or a point set
  repeats a point.

## Proof strategy
Definitions, and three short lemmas: induction on `powers`, unfolding, and `fEval_ok_iff`.

## Assumptions
None. The generator of the group is an argument (`g`); the statements about the Reference take
`AdmissiblePairing.g₁` for it, because that is the point the Reference negates.

## Not covered
The words: `opening_refines` (`Stages/Opening/Section.lean`). The comparison with `multiPrepare`:
`opening_sound` and `opening_complete` (`Stages/OpeningRef.lean`). A point of the proof that is not
in the group is not a value of the type `G`: such calldata is the subject of `garbage`
(`Stages/Garbage/Accepted.lean`).

## References
`templates/partials/verifier/pcs/Pcs.yul`; `src/lowering/kzg/mod.rs:793-1900` (the emitter);
`proofs/src/poly/kzg/mod.rs:321-574` (`multi_prepare`); `Midfall/Ir/Blocks/Opening/*.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan ProtocolPlan ProofPoint PointSet)

/-! ### The points and values of an opening -/

section Values
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (p : Plan) (vk : VerifyingKey (Fr r) G) (rd : Reads (Fr r) G) (q : Quot (Fr r))
  (lin : Fr r × Fr r)

/-- **The linearized commitment**: limb `j` of the quotient times `(1 - x^n) · (x^(n-1))^j`, and
    the commitment of simple selector `j` times its bucket. The two numbers are
    `lin = (x^(n-1), 1 - x^n)` (`linStage`).

    The contract never computes this point: its terms go into the last multiplication, each times
    the power of `x4` and of `x1` of the linearized polynomial (`finalMsmPC`). -/
def linComT : G :=
  ((List.range p.protocol.limbs).map fun j =>
      gsmul (lin.2 * lin.1 ^ j) (rd.ptNamed p.protocol (.limb j))).prod *
    (p.protocol.selectors.zipIdx.map fun (c, j) =>
      gsmul (q.buckets.getD j 0) (vk.fixedCommitments.getD c 1)).prod

/-- **The commitment that `comRef` addresses**, as a point: a commitment of the proof, a
    commitment of the key, the identity for a committed instance column, and for `none` the
    linearized commitment. -/
def comT : Option CommitSlot → G
  | none => linComT p vk rd q lin
  | some (.instance_ _ _) => 1
  | some (.anon _) => 1
  | some (.fixed c) => vk.fixedCommitments.getD c 1
  | some (.sigma i) => vk.permutation.commitments.getD i 1
  | some s => rd.ptNamed p.protocol (.com s)

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- **The evaluation that `evalRef` addresses**: of the polynomial at the rotation, and for `none`
    the value the contract computed for the linearized polynomial (`QUOTIENT_EVAL_MPTR`). -/
def evalT : Option CommitSlot → Int → Fr r
  | none, _ => q.eval
  | some s, rot => rd.evalNamed p.protocol s rot

/-- **The group value of a commitment, as `multiPrepare` uses it**: a one-piece commitment is its
    point; a linear combination is the sum of its terms. `none` when the three vectors of a linear
    combination do not have one length: then Rust panics (`query.rs:154`) or drops the last terms
    (`kzg/mod.rs:383`). -/
def refValue : CommitmentReference (Fr r) G → Option G
  | .onePiece _ c => some c
  | .linear ps ss ls =>
      if ps.size = ss.size ∧ ps.size = ls.size then
        some ((ps.toList.zip ss.toList).map fun (c, s) => gsmul s c).prod
      else none

/-- **The Reference's opening queries `qs` are the ones the plan predicts.**

    In words: `qs` has one query for each entry of `p.protocol.queries`, in that order. The query
    of the entry `(c, i)`
    * is of the commitment with the slot `c` (`seen`; `none`: the linear combination), at the
      point `x · ω^i`;
    * claims the evaluation that the contract reads at `evalRef … c i` (`evalT`);
    * has a commitment whose group value is that of the point at `comRef … c` (`comT`).

    `qs` is the result of `linearizeAt` (`Midfall/Spec/Exclusions.lean`); `rd`, `q`, `lin` are the
    values of the typed stages before this one.

    Why only values: the Reference's linear combination has a term only for a selector that occurs
    in an identity, and the contract has one for every simple selector, with the scalar 0 when it
    does not occur. The lists of terms differ, the values agree.

    What the grouping needs (`constructIntermediateSets`): which queries share a commitment. That
    is `seen`: `kzgCommitBeq` compares slots, and there is one linear combination
    (`ProtocolPlan.queries` ends with its only `none`).

    Not said: anything about labels, which no computed value depends on, or the terms of the linear
    combination.

    Proved by `linearize_ok` (`Stages/QuotientV/Linearize.lean`); its field `seen` is
    `linearizeVia_queries`. Used by `opening_sound` and `opening_complete`
    (`Stages/OpeningRef.lean`). -/
structure QueriesMatch (qs : Array (VerifierQuery (Fr r) G)) : Prop where
  /-- Slots and points. -/
  seen : qs.toList.map Schedule.seen =
    p.protocol.queries.map fun s => (s.1, rotPoint vk rd.x s.2)
  /-- Evaluations. -/
  evals : qs.toList.map (·.eval) = p.protocol.queries.map fun s => evalT p rd q s.1 s.2
  /-- Group values of the commitments. -/
  coms : qs.toList.map (fun v => refValue v.commitment) =
    p.protocol.queries.map fun s => some (comT p vk rd q lin s.1)

end Values

/-! ### The powers of a batching challenge -/

/-- **Power `i` of a batching challenge**, cut to its low 128 bits when challenges are truncated:
    the running product keeps all bits, each stored power is cut (`truncated_powers`,
    `proofs/src/utils/arithmetic.rs:255-257`; in the contract the variables `x1_pow_full` and
    `x4_pow_full` keep the product). -/
def powT (trunc : Bool) (x : Fr r) (i : Nat) : Fr r :=
  if trunc then truncate frFc.numBits (x ^ i) else x ^ i

/-- The Reference's list of powers, by index. -/
theorem powers_go (x : Fr r) : ∀ (n : Nat) (a : Fr r),
    powers.go x n a = (List.range n).map fun i => a * x ^ i
  | 0, a => by rw [powers.go]; rfl
  | n + 1, a => by
      rw [powers.go, powers_go x n, List.range_succ_eq_map, List.map_cons, List.map_map]
      refine congrArg₂ _ (by simp) (List.map_congr_left fun i _ => ?_)
      simp only [Function.comp_apply, Nat.succ_eq_add_one]
      ring

/-- **The powers are those of the Reference**, cut or not. Used by `Loop.buildQ_run`, `finalCom_ok`
    and `vCalc_ok`. -/
theorem powT_list (trunc : Bool) (x : Fr r) (n : Nat) :
    (if trunc then truncatedPowers frFc.numBits x n else powers x n) =
      (List.range n).map (powT trunc x) := by
  have h : powers x n = (List.range n).map fun i => x ^ i := by
    rw [powers, powers_go]
    simp
  cases trunc
  · simp [h, powT]
  · simp only [truncatedPowers, h, List.map_map, ite_true]
    exact List.map_congr_left fun i _ => by simp [powT]

/-! ### The parts of the block -/

section Block
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (p : Plan) (vk : VerifyingKey (Fr r) G) (g : G) (rd : Reads (Fr r) G) (q : Quot (Fr r))
  (lin : Fr r × Fr r)

/-- **Challenges are cut** (`truncated-challenges`): the field `truncated` of `p.opening`. -/
def cutT : Bool := p.input.render.truncatedChallenges

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- **The point sets as points**: each rotation of each set at `x` (`rotationsPC`, and the table
    of rotation indices of `fEvalBodyPC`). -/
def setPointsT (x : Fr r) : Array (Array (Fr r)) :=
  (p.sets.map fun s => (s.rots.map (rotPoint vk x)).toArray).toArray

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- **The batched evaluations of a point set** (`evalSetPC`): at each rotation, the sum over the
    polynomials of the set of the evaluation times the power of `x1` of its position. -/
def setEvalT (s : PointSet) : List (Fr r) :=
  s.rots.map fun rot =>
    (s.coms.zipIdx.map fun (c, i) => powT (cutT p) rd.x1 i * evalT p rd q c rot).sum

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- The batched evaluations of all sets, one array for each set. -/
def setEvalsT : Array (Array (Fr r)) := (p.sets.map fun s => (setEvalT p rd q s).toArray).toArray

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- **`f_eval`** (`fEvalBodyPC`): the Reference's function, on the values above. It fails where the
    contract's `scalar_inv` reverts (`fEval_sem`). -/
def fEvalT : Except Fault (Fr r) :=
  MultiPrepare.fEval (setPointsT p vk rd.x) (setEvalsT p rd q) rd.qEvals rd.x2 rd.x3

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- **`v`** (first half of `finalMsmPC`): the evaluations at `x3`, one for each point set, and
    `f_eval` last, each times the power of `x4` of its position. -/
def vT (fe : Fr r) : Fr r :=
  ((List.range p.sets.length).map fun s => powT (cutT p) rd.x4 s * rd.qEvals.getD s 0).sum +
    powT (cutT p) rd.x4 p.sets.length * fe

/-- **The final commitment** (second half of `finalMsmPC`): each commitment times the power of `x1`
    of its position in its set and the power of `x4` of the set, and `f_com` times the last power
    of `x4`. -/
def finalComT : G :=
  (p.sets.zipIdx.map fun (S, s) =>
    (S.coms.zipIdx.map fun (c, i) =>
      gsmul (powT (cutT p) rd.x1 i * powT (cutT p) rd.x4 s) (comT p vk rd q lin c)).prod).prod *
    gsmul (powT (cutT p) rd.x4 p.sets.length) (rd.ptNamed p.protocol .fCom)

/-- **The two points of the pairing**, from `f_eval` (`pairingInputsPC`): `π`, and
    `final_com - v·G + x3·π`. -/
def pairT (fe : Fr r) : PairIn G :=
  let pi := rd.ptNamed p.protocol .pi
  { lhs := pi
    rhs := finalComT p vk rd q lin * (gsmul (vT p rd fe) g)⁻¹ * gsmul rd.x3 pi }

/-- **The opening block**: field `opening` of `StageFns`, for the generator `g`.

    In words: the two points of the pairing check of the proof, or `none` when the inversion for
    some point set does not exist. The block of the contract rejects in the same cases on a good
    calldata: every other test in it (the answers of the precompiles) only clears the flag
    `success`, and on points of the group no precompile refuses. -/
def openingT : Option (PairIn G) := (fEvalT p vk rd q).toOption.map (pairT p vk g rd q lin)

/-- The value of the block. -/
theorem openingT_eq_some {k : PairIn G} :
    openingT p vk g rd q lin = some k ↔
      ∃ fe, fEvalT p vk rd q = .ok fe ∧ pairT p vk g rd q lin fe = k := by
  unfold openingT
  cases fEvalT p vk rd q <;> simp [Except.toOption]

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- The point sets, from any numbering of the rotations. -/
theorem setPointsT_eq (x : Fr r) (L : List Int) (hL : ∀ s ∈ p.sets, ∀ i ∈ s.rots, i ∈ L) :
    setPointsT p vk x = pointsOf (fun k => rotPoint vk x (L.getD k 0))
      (p.sets.map fun s => s.rots.map (L.idxOf ·)) := by
  unfold setPointsT pointsOf
  rw [List.map_map]
  refine congrArg List.toArray (List.map_congr_left fun s hs => ?_)
  simp only [Function.comp_apply, List.map_map]
  refine congrArg List.toArray (List.map_congr_left fun i hi => ?_)
  have h := List.idxOf_lt_length_of_mem (hL s hs i hi)
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]

/-- **When the block fails**: `openingT` has a value exactly when every point set is `Good`: its
    points are distinct, and `x3` is none of them.

    Hypotheses: no set is empty, and the proof has one evaluation at `x3` for each set. Both hold
    for an accepted plan and the values of the transcript.

    Used by `V6Hyp.opening_ok` (`Stages/OpeningRef.lean`): the Reference fails there too. -/
theorem openingT_isSome_iff (hne : ∀ s ∈ p.sets, s.rots ≠ [])
    (hq : rd.qEvals.length = p.sets.length) :
    (openingT p vk g rd q lin).isSome ↔ ∀ s ∈ p.sets,
      Good s.rots.length (fun j => rotPoint vk rd.x (s.rots.getD j 0)) rd.x3 := by
  -- Number the rotations by their position in the list of all of them, then `fEval_ok_iff`.
  set L := p.sets.flatMap PointSet.rots with hLdef
  have hL : ∀ s ∈ p.sets, ∀ i ∈ s.rots, i ∈ L := fun s hs i hi =>
    List.mem_flatMap.mpr ⟨s, hs, hi⟩
  have hok := fEval_ok_iff (rot := fun k => rotPoint vk rd.x (L.getD k 0)) (x2 := rd.x2)
    (x3 := rd.x3) (evals := setEvalsT p rd q) (qs := rd.qEvals)
    (sets := p.sets.map fun s => s.rots.map (L.idxOf ·))
    (by
      intro ix hix
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hix
      simpa [List.length_pos_iff] using hne s hs)
    (by simp [setEvalsT, setEvalT, Function.comp_def]) (by simpa using hq)
  rw [← setPointsT_eq p vk rd.x L hL] at hok
  have h1 : (openingT p vk g rd q lin).isSome ↔ ∃ v, fEvalT p vk rd q = .ok v := by
    unfold openingT
    cases fEvalT p vk rd q <;> simp [Except.toOption]
  rw [h1]
  refine hok.trans ?_
  rw [List.forall_mem_map]
  refine forall₂_congr fun s hs => ?_
  have h2 : ∀ j < s.rots.length, rotPoint vk rd.x
      (L.getD ((s.rots.map (L.idxOf ·)).getD j 0) 0) = rotPoint vk rd.x (s.rots.getD j 0) := by
    intro j hj
    have hm := hL s hs s.rots[j] (List.getElem_mem hj)
    have h := List.idxOf_lt_length_of_mem hm
    simp [List.getD_eq_getElem?_getD, hj, List.getElem?_eq_getElem h]
  rw [List.length_map]
  unfold Good
  refine and_congr (forall₂_congr fun j hj => by simp only [h2 j hj])
    (forall₂_congr fun j hj => forall₂_congr fun k hk => by simp only [h2 j hj, h2 k hk])

end Block

end Midfall.Proofs.Algebra.Stages
