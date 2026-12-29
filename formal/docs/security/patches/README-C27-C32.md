# C27–C32 worktree deliverables

This directory contains **proposal patches only**.  No frozen statement has been edited by these
patches; the separate Lean source changes in the worktree prove the new C32 route and its supporting
lemmas.

## C27 — exact patch, not applied

`C27-identities-delta.patch` removes the two old declarations whose statements omit `DeltaOf`,
renames the already proved `identities_values_of_delta` / `identities_abs_of_delta` declarations to
`identities_values` / `identities_abs`, and updates the only external call in `AbsSound.lean`.
This is the minimal replacement; no wrapper or new axiom is needed.  It must not be applied before
owner approval and a new freeze baseline.

The source declarations currently available for immediate use remain the proved `_of_delta` versions
in `Assembly/Identities.lean`.

## C29 — fixed-array size is genuinely independent of `KeyOf`

`Assembly/BlockerExamples.lean` defines `vkExtraFixed` by appending an unconstrained fixed
commitment to the gate-only toy key and proves `gate_keyOf_extraFixed` without any extra premise.
`not_hfixSize_extraFixed` kernel-checks that this key has two fixed commitments but one fixed column.
Thus `KeyOf` cannot imply `hfixSize`.

`C29-keyof-fixed-size.patch` is the proposed correction: add

```lean
fixedSize : vk.fixedCommitments.size = C.cs.numFixedColumns
```

to `KeyOf`, and fill it at the four existing key witnesses.  After approval, assembly consumers use
`hK.fixedSize.le`.  The counterexample is intentionally a falsifier of this patched structure and
should then be kept only as documentation of why the field is necessary (or moved to a separate
falsifier module not built against the patched `KeyOf`).

## C30 — the residual degree really is under-bounded

`highMinCircuit` in `Assembly/BlockerExamples.lean` raises the toy circuit's `minimumDegree` to 100.
With `outerSingleHCommitment = true`, `c30_degree_bound_fails` kernel-checks `circDeg = 100` and the
failure of the old inequality used by `IdentityDegrees`.  A root-polynomial branch cannot repair
this: membership in `badX` concerns roots at the opening challenge `x`, whereas T3's third disjunct
is a root at the setup secret `τ`.  Either the residual count must include a `circDeg` factor, or the
old `hdegX` side condition must be imposed.  The deployed profile (`outerSingleHCommitment = false`)
already has the proved route `xGuard_of_keyOf_of_outerSingle_false`.

## C31 — width failure can discard the whole bad set

`nonUniformRows` has selected input `[0,1]` and table `[1]`.  These tuples are unequal but compress
to the same value for every challenge.  `badTheta_nonUniformRows_eq_univ` proves that the unguarded
bad set is all of `ZMod 7681`; `nonUniformRows_not_widthUniform` proves the guard false.  Therefore
silently replacing the guarded set by the empty set is unsound, and there is no smaller uniform
polynomial-degree count for this example.

`C31-keyof-lookup-width.patch` adds the tuple-width condition to `KeyOf` and the existing key
witnesses.  Independently of that proposal, `Assembly/LookupBridge.lean` now proves
`widthUniform_lookupRows`, the exact adapter from the standalone `LookupWidthUniform C` predicate to
the `WidthUniform` premise used by `thetaBad` and `soundCore_of_pieces`.

## C32 — solved without a statement change

The assembly no longer takes `hCongr` or `huniq`.

* `ClaimCollision` records two equal commitments with different assigned query polynomials.
* `openingErrPoly` is the original opening residual when no collision exists.  On a collision it is
  the selected difference of the two query polynomials instead.
* `queryPoly_spec` explains each indexed query by its own polynomial.  Equal commitments therefore
  imply that the collision difference vanishes at `τ`; unequal polynomials make it nonzero.
* `claimPoly_linCom_of_congr` shows that polynomial consistency alone suffices for the linearisation
  evaluation, even if an earlier claim has the same commitment.  Commitment uniqueness is not needed.
* `outcome_of_claimCollision` returns the existing root disjunct.  The other branch uses
  `claimsTrue_linEval_of_polyEq` and the original satisfaction assembly.

The error polynomial still takes only the environment, circuit, features, key, public inputs,
message-indexed coefficient polynomials and challenges; `τ` is not an argument.

## Validation

Modules are checked with Lean 4.36 using `decide +kernel` for finite computations.  No new proof uses
`sorry`, `axiom`, `native_decide`, or `unsafe`.  The final build log and `#print axioms` output are
recorded with the worktree report; in particular they cover `soundCore_of_pieces`, the two C27
`_of_delta` theorems, and the three counterexample families.
