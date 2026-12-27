# T2: verifier-side completeness (wave 2, agent T2)

Files: `security/MidfallSecurity/Completeness/Defs.lean` (the four definitions),
`Completeness/Stages.lean` (one lemma per stage of `prepare`, and the theorem). Why the frozen
statement cannot hold is §1 (argued, not formalised).

## 1. Finding first: `Statements.VerifierComplete` is false as frozen (proposal C11)

**The statement.** T2 takes `h : L.Honest C N` and the messages `L.honestMsgs h τ`; neither
`honestMsgs`, `IdentitiesHold` nor `NoFailurePoint` sees the key `vk`, the profile `F` or the
environment `E`. But the verifier's read schedule depends on `F`:
`quotientLimbs vk F = if F.outerSingleHCommitment then 1 else vk.domain.quotientPolyDegree`
(`Spec/Schedule.lean`), and `KeyOf` with `CountsAgree` pins the second branch to
`vk.csDegree - 1 ≥ 2` (`TraceKey.degree : 3 ≤ csDegree`). `EnvOk` does not pin
`F.outerSingleHCommitment`.

**Counterexample (for every instantiation of the four fields).** Fix any instance on which the
hypotheses of T2 hold for the profile `F₀` (with `outerSingleHCommitment = false`) and some hash
`H₀`; that is what non-vacuity (V1) asks for. Let `F₁` be `F₀` with the flag on. Then:

1. `EnvOk E F₁` holds (`EnvOk` does not read the flag), and `KeyOf C F₁ τ N vk` holds: the only
   part of `KeyOf` that reads the flag is `CountsAgree`'s third conjunct, which becomes `1 = 1`;
   `PointSetsFixed` and `queryShape` do not involve the limbs.
2. The schedules differ: `commitReads vk F₀` has `csDegree - 1` limb points, `commitReads vk F₁`
   one, so `schedule vk F₀ ≠ schedule vk F₁` (different lengths). The slot list of
   `L.honestMsgs h τ` is one list, so it equals at most one of them, and by
   `verify_iff_scheduled` (proved, layer A) and `msgsWire` lengths (48 bytes a point, 32 a
   scalar), `verify` rejects `msgsWire E (L.honestMsgs h τ)` for at least one of `F₀`, `F₁`,
   for every hash.
3. The hypotheses `L.IdentitiesHold h ch inst`, `L.NoFailurePoint h ch` read `F` only through
   `ch = Abs.challenges H E F vk inst ms`. `H` is universally quantified; a hash `H₁` that maps
   the chain queries of the `F₁` run to digests whose residues are the challenges of the `F₀`
   run (the queries are pairwise distinct when the digests are, and every residue mod
   `p ≤ 2^256` has a 256-bit representative) gives the same `ch`. So both hypotheses hold for
   `(F₁, H₁)` too, and T2 fails there.

So T2 as frozen holds only if `IdentitiesHold ∧ NoFailurePoint` is false at every challenge
record a hash can produce, which is vacuity (V1). The same defect appears for the opening
messages: the honest `x1`/`x4` weights are cut to 128 bits or not according to
`F.truncatedChallenges` and `E.field.numBits`, which the honest data cannot see either.

**Proposal C11** (affects T2 only; for the main session and the owner):
`Layers.IdentitiesHold` and `Layers.NoFailurePoint` take the environment, the profile and the
key, `E F vk`, before `h`, and `NoFailurePoint` also the public inputs `inst` (the LogUp
denominators read instance values); T2 passes them; and T2 gains `inst.size < 2 ^ 31` (the `i32` window
D9, as in T1's `verify_refines_abs`; the first-half stage needs it). `Honest` and `honestMsgs`
are unchanged: the honest data carries its own limbs and evaluations, and `IdentitiesHold`
checks them against the key's counts. The theorem proved here, `verifierComplete'`, is T2 in
this form. It is **not** `Statements.VerifierComplete`; until C11 is decided it proves nothing
about the frozen text.

## 2. The four definitions (task T2a, `Completeness/Defs.lean`)

* `Honest C N`: one polynomial per committed column, by role (advice by column, lookup
  multiplicity, permutation product, lookup helper, lookup accumulator, trash), the quotient
  limbs, the evaluation scalars, `f`, the `q_i(x3)` scalars and the opening polynomial `π`; every
  polynomial of degree `< N`.
* `honestMsgs h τ`: the commitments `[f(τ)]₁` in the key's reading order (advice phase by
  phase, multiplicities, products, per lookup its helpers and accumulator, trash, limbs), the
  evaluations, `[f(τ)]₁`, the `q_i(x3)`, `[π(τ)]₁`. The counts come from `C.cs` and the degree
  `C.cs.degree`; the number of limbs is `h.limbs.length`.
* `IdentitiesHold E F vk h ch inst` (C11 form): (a) the limb count is the key's; (b) the
  evaluation scalars are the true values of the honest polynomials at the points of the key's
  queries at `ch.x`, in the verifier's reading order; (c) at **every** point `z` off the domain,
  layer A's own identity formulas (`Formulas.identitiesOf`, no verifier call) on the true values
  at `z` satisfy `Σ_j y^(m-1-j)·id_j(z) = (z^n − 1)·Σ_i (z^(n−1))^i·h_i(z)` (a tagged gate value
  multiplied by its selector's fixed polynomial at `z`): the quotient identity as an identity of
  functions off the domain; (d) the grouping of the key's queries at `ch.x` succeeds, and `f`,
  the `q_i(x3)` and `π` are the multi-open polynomials of layer E's `Grouped` formulas for that
  grouping and the challenges.
* `NoFailurePoint E F vk h ch inst`: `x^n ≠ 1`; no LogUp denominator `f_j(x) + β` of the honest
  evaluations is zero; `x3` is none of the points `ω^r·x` of the key's queries.

None is trivially false (chapter §5).

## 3. The cut (task T2b, `Completeness/Stages.lean`)

`verify = prepare` then `assertEmpty` then `DualMSM.check`; `prepare` is cut in the main package
into `runUpToAlgebra`, `linearizeAt`, `openRun` (`prepareMsgs_ok_iff`, `Stages/Split.lean`).

| Stage | Lemma | Content | Status |
|---|---|---|---|
| S0 schedule | `honestMsgs_schedule` | the slots of the honest messages are `schedule vk F` (KeyOf, IdentitiesHold (a), (b), (d)) | sorry |
| S0' bytes | `verify_of_verifyMsgs` | `verifyMsgs` ok on scheduled messages gives `verify` ok (`verify_iff_scheduled`) | proved |
| S1 split | `verifyMsgs_of_stages` | the three steps succeed, no byte is left, `τ·L = R` gives `verifyMsgs` ok (`prepareMsgs_ok_iff`, `pairing_iff`) | proved |
| S2 first half | `firstHalf_ok` | `runUpToAlgebra` succeeds on scheduled messages | sorry |
| S3 linearize | `linearize_ok` | `linearizeAt` succeeds (no zero denominator) and its queries are the honest claims (`QueriesHonest`), the linearisation claim true by (c) at `z = x`; uses `challenge_eq` (layer A, sorry) | sorry |
| S4a opening run | `opening_run` | `openRun` succeeds (`x3` fresh, grouping `honestSets`), leaves no byte, and its points are `[π(τ)]₁`, `[(Fin + x3·π − v)(τ)]₁` for the honest grouping; needs C10's strengthened `phases_spec` (layer E) | sorry |
| S4b opening algebra | `opening_algebra` (helpers `vanish_dvd_of_roots`, `eval_divByMonic_vanish`) | true claims, `x3 ∉ T` and the honest `u`, `f`, `π` give `τ·L = R` | proved |
| T2 | `verifierComplete'` | S0 to S4 composed | proved from the stages |

## 4. Proof strategy of the opening stage

Every commitment is `[f(τ)]₁`, every claim true, so in layer E's terms the grouping `Γ` has
`ClaimsTrue`, `u_i = q_i(x3)`, `f = Σ_i x2^i (q_i − r_i)/Z_{S_i}` (exact), `fEval = f(x3)` (as
`x3 ∉ T`), hence `Fin(x3) = v` and `π = (Fin − v)/(X − x3)` is exact: the residual
`Fin − v − (X − x3)·π` is the zero polynomial, and `DescribesRun` (from the strengthened
`phases_spec`, C10) gives `τ·L = R`.

## 5. Non-vacuity (task T2c)

See §6 for what was done. What would establish it: an `h` for layer I's toy circuit
(`Witness/Full.lean` builds the honest polynomials as coefficient lists, `FullAccept.lean` checks
acceptance by the kernel), with (b) and (d) by evaluation and (c) by the polynomial identity the
toy prover satisfies. Each of these is a kernel computation on the toy literals, which the brief
forbids here (no `Witness/` build).

## 6. Status (2026-12-27, end of the wave)

* Builds: `lake build MidfallSecurity.Completeness.Defs MidfallSecurity.Completeness.Stages`
  passes; `freeze.py check` OK (new declarations only).
* `sorry`-using declarations in the two modules: 0 before (the files are new), 4 after:
  `honestMsgs_schedule` (S0), `firstHalf_ok` (S2), `linearize_ok` (S3), `opening_run` (S4a).
* Proved: `verify_of_verifyMsgs` (S0'), `verifyMsgs_of_stages` (S1), `vanish_dvd_of_roots`,
  `eval_divByMonic_vanish`, `opening_algebra` (S4b), and `verifierComplete'` from the stages.
* Dependencies of the open stages on other layers: S3 needs layer A's `challenge_eq` (sorry) and
  the equality of `Formulas.identitiesOf` with `partiallyEvaluateIdentities` off zero
  denominators (tested in chapter A §8, not proved); S4a needs layer E's `phases_spec` in its C10
  form; S0 needs that the number of point sets of the key's queries is the same at every
  non-zero `x` (stated in `Spec/Schedule.lean`'s docstring of `pointSetCount`, not proved).
* Non-vacuity (T2c): not established. What would: an `h` for layer I's toy circuit
  (`Witness/Full.lean` has the honest polynomials as coefficient lists), with `limbs`, `evals`
  and `opening` by evaluation at the toy run's challenges, `quotient` from the polynomial
  identity the toy prover's quotient satisfies (`degOk` in `Witness/Full.lean`, plus the
  barycentric form of `lag` off the domain), and `NoFailurePoint` by evaluation. All of it is a
  kernel computation on the toy literals (a `Witness/` build), excluded by the brief.
* Statement finding: §1 (proposal C11). `verifierComplete'` is T2 in the C11 form, not the
  frozen `Statements.VerifierComplete`.
