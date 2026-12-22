import Mathlib.Algebra.Field.ZMod
import Midfall.Reference.Common.Curve
import Midfall.Reference.Exec.Circuit
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Query
import Midfall.Reference.Exec.VerifyingKey

/-!
# Midfall.Reference.Exec.Linearization: the commitment query of the linearization polynomial

## Purpose
Ports `compute_linearization_commitment` (`proofs/src/plonk/linearization/verifier.rs:45-104`).
It turns the partially evaluated identities into the `VerifierQuery` that the multi-open
argument checks: the linearization commitment opens to the expected evaluation at `x`. Layer:
Reference (the Rust verifier as Lean functions; docs/SPEC.md §2.3, §3). Used by
`Verifier.linearize` in `Exec/Verifier.lean`.

Two details are easy to get wrong silently. First, Rust groups the identity multiples in a
`BTreeMap<Option<usize>, F>` and then iterates it, so the term order of the MSM is the key order
of the map (`None` before `Some`, `Some` ascending), not insertion order. That order decides the
point, scalar and label vectors that `construct_intermediate_sets` later groups by commitment, so
the port keeps a list sorted by the same order (`optionNatLt`, `groupedAdd`). Second, the powers
of `y` are accumulated while walking the expressions in reverse
(`linearization/verifier.rs:75`): the last identity gets `y^0` and the first gets `y^m`. The
two orders agree on a circuit with one identity and differ in general.

## Main definitions
* `optionNatLt`: the derived order on `Option<usize>` that `BTreeMap` uses.
* `groupedAdd`: insert-or-add into the sorted association list
  (`linearization/verifier.rs:76`).
* `computeLinearizationCommitment`: the port of `compute_linearization_commitment`.

## Main statements
None (definitions and two KATs, `linearizationKats_ok` and `linearizationPanicKats_ok`, checked
by `#guard`).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
docs/SPEC.md §2.3; `proofs/src/plonk/linearization/verifier.rs:45-104`,
`proofs/src/poly/query.rs:208-232` (`new_linear`); docs/port-audit.md, review table of
`Exec/Linearization.lean` (all "same"). Port conventions R1 to R10: module docstring of
`Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

/-- The derived Ord on Option<usize> that BTreeMap uses: None < Some _ and Some
    ascending. Written out rather than trusted (rule R6). -/
def optionNatLt : Option Nat → Option Nat → Bool
  | none, some _ => true
  | some a, some b => a < b
  | _, _ => false

/-- Insert-or-add into the sorted association list, i.e
    `*grouped_points.entry(col).or_insert(F::ZERO) += y_pow * eval`
    (linearization/verifier.rs:76). -/
def groupedAdd {F : Type} [Ring F] (acc : List (Option Nat × F))
    (key : Option Nat) (v : F) : List (Option Nat × F) :=
  go acc
where
  go : List (Option Nat × F) → List (Option Nat × F)
    | [] => [(key, v)]
    | (k, e) :: rest =>
      if k == key then (k, e + v) :: rest
      else if optionNatLt key k then (key, v) :: (k, e) :: rest
      else (k, e) :: go rest

/-- rust: linearization/verifier.rs:45-104 (compute_linearization_commitment).

    Panic sites kept as Fault.panic:
    * linearization/verifier.rs:84 `vk.fixed_commitments[col_idx]` - an identity naming a
      simple-selector column beyond the VK's fixed commitments. The Rust indexes
      directly and panics there; the port checks and returns that panic site, because a
      malformed-but-parseable VK can reach it.
    * the two length asserts inside VerifierQuery.newLinear (query.rs:217, :222).
      Points, scalars and labels are built in lockstep here so they cannot
      disagree, but the check is kept rather than dropped so a future edit that
      desynchronises them fails.

    The Rust takes &VerifyingKey and reads vk.cs.num_simple_selectors() (only as
      a capacity hint) and vk.fixed_commitments; the port takes the whole vk so
      the reads that matter are visible in the signature. -/
def computeLinearizationCommitment {F G₁ : Type} [Field F] [BEq F]
    (expressions : Array (Option Nat × F)) (vk : VerifyingKey F G₁) (x : F)
    (y : F) (xn : F) (splittingFactor : F)
    (quotientLimbCommitments : Array G₁) : Except Fault (VerifierQuery F G₁) := do
  -- verifier.rs:84 reached through a bad col_idx (checked up front so the
  -- error is reported at the Rust site rather than as a Lean index failure).
  if expressions.toList.any (fun e =>
       match e.1 with | some ci => ci ≥ vk.fixedCommitments.size | none => false) then
    throw (Fault.panic "proofs/src/plonk/linearization/verifier.rs:84")
  -- verifier.rs:63-70: the quotient limbs first, each scaled by
  -- (1 - xn) * splitting_factor^i. splitting_pow starts at ONE - xn, so the
  -- first limb already carries the vanishing factor.
  let limbStep : F := 1 - xn
  let limbPairs :=
    (List.range quotientLimbCommitments.size).foldl
      (init := (([] : List F), limbStep))
      (fun (acc : List F × F) _ => ((acc.1 ++ [acc.2]), acc.2 * splittingFactor))
  let limbScalars := limbPairs.1
  -- verifier.rs:73-78: group by selector column, walking expressions in
  -- reverse so the last identity gets y^0 and the first gets y^m.
  let groupedPairs :=
    expressions.toList.reverse.foldl (init := (([] : List (Option Nat × F)), (1 : F)))
      (fun st e =>
        ((groupedAdd st.1 e.1 (st.2 * e.2)), st.2 * y))
  let grouped := groupedPairs.1;
  -- verifier.rs:80-94: emit in BTreeMap key order. The None bucket - fully
  -- evaluated identities - folds into the expected evaluation instead of a
  -- point, and note the sign: expected_eval -= eval.
  let step (st : List G₁ × List F × List CommitmentLabel × F)
      (entry : Option Nat × F) : Except Fault (List G₁ × List F × List CommitmentLabel × F) := do
    match entry with
    | (some colIdx, eval) =>
        match vk.fixedCommitments[colIdx]? with
        | none => .error (Fault.panic "proofs/src/plonk/linearization/verifier.rs:84")
        | some com =>
          .ok (st.1 ++ [com], st.2.1 ++ [eval], st.2.2.1 ++ [CommitmentLabel.fixed colIdx],
               st.2.2.2)
    | (none, eval) => .ok (st.1, st.2.1, st.2.2.1, st.2.2.2 - eval)
  let (pts, scals, labs, expectedEval) ←
    grouped.foldlM
      (init := (quotientLimbCommitments.toList, limbScalars,
                 List.replicate quotientLimbCommitments.size CommitmentLabel.noLabel,
                 (0 : F)))
      step
  VerifierQuery.newLinear x (CommitmentLabel.custom "linearization_poly")
    pts.toArray scals.toArray labs.toArray expectedEval

section Kats

local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

-- Hand-computed over Fr 17. expressions = [(Some 0, 3), (None, 5)], y = 2,
-- xn = 4, splitting_factor = 7, one quotient limb, two fixed commitments.
--  limbStep = 1 - 4 = -3 = 14, so limb scalars = [14] and labels = [NoLabel].
--  reversed walk: (None,5) at y^0 -> bucket None = 5; (Some 0,3) at y^1 = 2 ->
--  bucket Some 0 = 2*3 = 6. Key order puts None first, so expected_eval =
--  0 - 5 = 12 and the only point appended is fixedCommitments[0] with scalar 6.
--  Result: points [limb0, com0], scalars [14, 6], labels [NoLabel, Fixed 0],
--  expected 12, commitment label Custom "linearization_poly", point x.
def linearizationKats_ok : Bool :=
  match EvaluationDomain.new (F := Fr 17) fc17 3 2 with
  | .error _ => false
  | .ok dom =>
      let vk : VerifyingKey (Fr 17) Nat :=
        { domain := dom, fixedCommitments := #[9, 10], permutation := ⟨#[]⟩,
          cs := ConstraintSystem.default (F := Fr 17), csDegree := 3,
          transcriptRepr := 7 };
      match computeLinearizationCommitment (F := Fr 17) (G₁ := Nat)
          (#[((some 0 : Option Nat), 3), ((none : Option Nat), 5)]) vk 1 2 4 7 #[3] with
      | .error _ => false
      | .ok q =>
          q.point == 1 && q.eval == 12 &&
          q.commitmentLabel == CommitmentLabel.custom "linearization_poly" &&
          match q.commitment with
          | .linear ps ss ls =>
              ps.toList == [3, 9] && (ss.map ZMod.val).toList == [14, 6] &&
              ls.toList == [CommitmentLabel.noLabel, CommitmentLabel.fixed 0]
          | .onePiece _ _ => false

-- an identity naming a column the VK does not have is the verifier.rs:84 panic.
def linearizationPanicKats_ok : Bool :=
  match EvaluationDomain.new (F := Fr 17) fc17 3 2 with
  | .error _ => false
  | .ok dom =>
      let vk : VerifyingKey (Fr 17) Nat :=
        { domain := dom, fixedCommitments := #[9], permutation := ⟨#[]⟩,
          cs := ConstraintSystem.default (F := Fr 17), csDegree := 3,
          transcriptRepr := 7 };
      match computeLinearizationCommitment (F := Fr 17) (G₁ := Nat)
          (#[((some 4 : Option Nat), (1 : Fr 17))]) vk 1 2 4 7 #[] with
      | .error (Fault.panic "proofs/src/plonk/linearization/verifier.rs:84") => true
      | _ => false

end Kats

#guard Midfall.Halo2.linearizationKats_ok
#guard Midfall.Halo2.linearizationPanicKats_ok
end Midfall.Halo2
