# V3. Falsifiers: each mandatory hypothesis, and what fails without it

Status: written on 2026-12-27 (wave 2, agent V3), on the merged state `51397ee1`. The new
falsifiers are in `formal/security/MidfallSecurity/Falsifiers/` and compile with no `sorry`, no
axiom and no `native_decide` (`decide` and `decide +kernel` only). No statement was changed;
`tools/freeze.py check` reports no CHANGED or REMOVED item. The new modules are not yet imported
by the root module `MidfallSecurity.lean` (read-only for this agent): the main session adds
`MidfallSecurity.Falsifiers.{Selectors, Lookup, Cosets, InstSize}`.

Rule V3 of SECURITY-SPEC §8: for each hypothesis of a headline statement, an example showing that
the statement is false without it. Mandatory: `SelectorsLinear`, the boolean lookup selector,
the characteristic bound, `SrsOf`, `inst.size ≤ n`, coset disjointness.

Files:

| File | Content |
|---|---|
| `Falsifiers/Selectors.lean` | `SelectorsLinear`: layer B's mis-verified gate lifted to `gateIdentities_zeroOnRows_iff` on a Core circuit |
| `Falsifiers/Lookup.lean` | boolean lookup selector (the count of `atMost_badBetaVals` negated) and the characteristic bound (rows over `ZMod 5` with `u · K = p`) |
| `Falsifiers/Cosets.lean` | coset disjointness: layer C's count `atMost_badBeta` negated over `ZMod 5`; a Core circuit over `Fr 17` with `δ = 1` whose key data are those of the same circuit with no copy constraint |
| `Falsifiers/InstSize.lean` | `inst.size ≤ n`: nine public inputs at `n = 8` over `Fr 17`; the verifier's public-input value is that of eight zeros at every `x`, the relation separates them |

## 1. The table (task V1)

"Level" says where the falsified conclusion sits: *headline* (a statement of `Statements.lean`
or the byte-level verifier), *verifier* (the Reference's own functions, not a headline),
*layer* (a lemma of a layer), *relation* (Core's relation and key data, no verifier).

| Hypothesis | Hypothesis of | Falsifier (file : declaration) | What it shows (which conclusion fails) | Level |
|---|---|---|---|---|
| `SelectorsLinear` (`KeyOf.selectors`, SPEC §10.2) | T1, T2, T3, T3′, T4, T4′, T7 (all through `KeyOf`); used by layer B's `gateIdentity_eq_denotePoly`, `gateIdentities_zeroOnRows_iff` | `Piop/Vanishing/Gates.lean`: the `example` after `badEnv` (existing) | for the gate `[s1·a, s2·a]`, the identity the verifier checks for `s2·a` is `0` and the gate polynomial is `1`: the conclusion of `gateIdentity_eq_denotePoly` fails | layer |
| | | `Falsifiers/Selectors.lean`: `selectors_hypotheses`, `selectors_falsifier` (new) | on a Core circuit with every other hypothesis of `gateIdentities_zeroOnRows_iff` true, every verifier gate identity vanishes on the rows and `GatesHold` fails: the `→` direction of that lemma fails | layer (B's main gate lemma) |
| boolean lookup selector (`KeyOf.boolean`, `LookupSelectorsBoolean`, SPEC §10.4) | T1 to T4′, T7; used by layer D's `atMost_badBetaVals` (`hbool`), `lookup_sound_order`, `valuesSatisfied_of_weighted` | `Piop/Logup/Sound.lean`: `selector_counterexample` (existing) | over `ZMod 11`, selectors `1, −1`, input `3`, table `1`: the relation fails and the row identities hold at every non-pole `β` | layer |
| | | `Falsifiers/Lookup.lean`: `bool_hypotheses`, `selector_falsifier_count` (new) | the characteristic hypothesis holds; the bad set of `atMost_badBetaVals` has ≥ 9 elements against its bound 7: that count is false | layer (D's count) |
| characteristic bound (`KeyOf.char`: `usable · K < p`) | T1 to T4′, T7; used by layer D's `atMost_badBetaVals` (`hchar`), `netWeight_ne_of_not_mem_finset`, `valuesSatisfied_of_weighted` | `Piop/Logup/Sound.lean`: `crossPoly_char_counterexample` (existing) | over `ZMod 2`, two copies of a non-member: the cross polynomial is `0`, so "violation ⇒ `crossPoly ≠ 0`" fails | layer (D's algebraic core) |
| | | `Falsifiers/Lookup.lean`: `char_hypotheses`, `char_weighted_not_values`, `char_rowIdentities`, `char_every_beta_bad`, `char_badBeta_count` (new) | over `ZMod 5`, five rows, boolean selector, `u·K = 5 = p`: `valuesSatisfied_of_weighted` fails; the row identities hold at every `β ≠ 2` (4 of 5 challenges bad). `atMost_badBetaVals` itself stays true (its bound 19 exceeds `p`; see §2) | layer |
| `SrsOf` | T1, T2, T3, T3′, T7, T8 | `Witness/Stated.lean`: `srs_falsifier`, from `Witness/SrsForge.lean`: `srs_forged_accepts` (existing, kernel-checked) | with the parameters on `σ = 5` instead of the key's `τ`, the byte-level verifier (`verifyMsgs`) accepts the false statement `instFalse` for the joint key | verifier (one step from the headline, §3) |
| | | `Witness/ForgeAccept.lean`: `forged_accepts_lit` (existing) | not a falsifier of `SrsOf`: with `SrsOf` and `τ` known, a false statement is accepted, so T3's root disjunct is needed (rule V7) | verifier |
| `inst.size ≤ n` (T7: `ni ≤ C.n`, SPEC §10.7) | T3, T3′, T7 | `Falsifiers/InstSize.lean`: `pubEval_alias`, `instanceEvalsOf_alias`, `pubEval_control`, `instC_keyConditions`, `instC_falsifier` (new) | nine inputs `[1, 0, …, 0, −1]` at `n = 8`: the Reference's public-input value (`lIRange`, `computeInnerProduct`, `readAlgebra`'s window) and layer A's formula M2 are those of eight zeros at every `x`; every table satisfies the circuit at the zeros, none at the nine inputs; the circuit meets `KeyOf`'s circuit conditions. T3's first disjunct fails for every extraction on a run for the nine inputs | verifier + relation (no layer lemma takes the bound yet) |
| coset disjointness (`PermutationOk.cosets`, `LabelsOk.cosets`) | T1 to T4′, T7, T8; used by layer C's `cellLabel_injective`, hence `atMost_badBeta` (`hι`) | `Falsifiers/Cosets.lean`: `collidingLabel_only_cosets_fails`, `collidingLabel_not_injective`, `badTable_breaks_copy`, `cosets_products_agree`, `cosets_badBeta_univ`, `cosets_falsifier_count` (new) | over `ZMod 5`, `δ = ω`: every field of `LabelsOk` but `cosets` holds; the key joins the copy constraint, the table breaks it, the grand products agree at every `(β, γ)`, every `β` is bad: `atMost_badBeta`'s count (3) fails (5) | layer (C's count) |
| | | `Falsifiers/Cosets.lean`: `copyC_bij`, `copyC_delta_ne_zero`, `copyC_noSelector`, `copyC_not_cosets`, `copyC_keyData`, `copyC_falsifier` (new) | over `Fr 17`, `δ = 1`: `PermutationOk` but `cosets` holds; the sigma polynomials (so the key data `KeyOf` reads) of the circuit with the copy constraint are those of the circuit without it; one table satisfies the second and not the first | relation |

Existing examples that are **not** falsifiers, checked: `Core/Examples.lean` (every Core
hypothesis can hold: `tiny_*`, `small_*`; `batchErr` at `p = 5`), `labelsOk_zmod5` and the two
`example`s at the end of `Piop/Permutation/Count.lean` (labels and `PermutationOk` can hold, and
`CopySatisfied` is not trivially true there), the table-pole `example` of `Logup/Sound.lean`
(a pole really is bad). They are non-vacuity checks (V1), the converse of V3.

## 2. What the falsifiers say about the hypotheses

Two kinds of hypothesis turned up.

**Link hypotheses**: `SelectorsLinear`, `inst.size ≤ n`, `SrsOf`. Each links what the verifier
checks to what the relation says. Without it, the verifier's identities hold *as polynomials*
on data that violate the relation: the verifier's gate identity is `0` (Selectors), its
public-input value is that of another input array (InstSize), its pairing is on another secret
(SrsOf). No challenge is involved. Layer B's bad sets are defined on the identities the verifier
checks (`badY`, `badX` in `Piop/Vanishing/Quotient.lean`: some identity does not vanish on the
rows), so on the Selectors data they hold no challenge outside `x^n = 1`; the InstSize data
break the bridge from the verifier's public-input value to the relation's (`Interpolates.inst`),
and the SrsOf forgery leaves a residual that vanishes at `σ`, not at `τ`. With bad sets of that
form, T3 is false on such a run.

**Count hypotheses**: coset disjointness, the boolean selector, the characteristic bound. Each is
used only to bound a bad set. Without it, the identity holds at *every* challenge (Cosets:
`cosets_badBeta_univ`; boolean: `selector_counterexample`; char: `char_every_beta_bad`). A bad set
defined as "the relation fails and the identity holds" (the form of `badBeta`, `badBetaVals`) then
contains every challenge, and T3, whose second disjunct is membership in it, stays **true**
(it would be false only with a bad set of the form "root of a named non-zero polynomial", which
layers C and D do not use). What
fails is the count, hence T4's bound: with the count of the layer lemma (`#cells − 1`,
`2(uK + u) − 1`) in `roundError`, an honest prover of the relaxed relation is accepted with
probability close to 1 against a small bound.

**The characteristic bound is weaker than the other two.** Over `Fr p` (the verifier's field)
layer D's count holds without it: `atMost_badBetaVals_zmod` proves it with no characteristic
hypothesis, because when `u·K ≥ p` the bound `2(uK + u) − 1` is at least `p`. So dropping the
bound makes the count *empty*, not false, and no falsifier of T3 or of a count at the bound of
`atMost_badBetaVals` exists over a prime field. `char_badBeta_count` shows the emptiness is real
(4 of the 5 challenges are bad, so no count below `p − 1` holds), and
`char_weighted_not_values` falsifies `valuesSatisfied_of_weighted`. A falsifier of
`atMost_badBetaVals` itself needs a field of characteristic `p` with more than `4p` elements
(for example `GF(25)` with the same rows: 24 bad challenges against the bound 19), which
`decide` cannot reach. **For the main session:** `KeyOf.char` could be dropped from the headlines if layer D used
`atMost_badBetaVals_zmod`; at BLS12-381 size it holds anyway (`u·K` is far below `2^254`).
Not changed here: statements are frozen.

## 3. What lifting each falsifier to the headline needs (task V3)

None of the falsifiers is at the headline level, and none can be yet: every headline but T5 is
stated over the record `L : Layers`, whose fields are free. With `L.BadChallenge := True`, T3
holds with no hypothesis at all, so a falsifier of T3 is a statement about `Layers.ofLayers`
(not written). The common requirements are:

1. **`Layers.ofLayers`**, at least `BadChallenge` (the union of the layers' bad sets in round
   order) and `errPoly` (from the run's residual, rule V13); for T4, `ksExperiment` and
   `roundError` (layer G).
2. **An accepted run** of `Reference.verify` on the falsifier's data, checked by the kernel as in
   `Witness/` (`decide +kernel` on `verifyMsgs`, 6 to 14.5 GB per module), and T1's wire lemma
   to go from `verifyMsgs` to `verify … (msgsWire E ms)`.
3. **`KeyOf` for that key** (W3.3 of layer I is done for the gate-only circuit only): a key needs
   `KeyShape.blinding`, `b + 1 < n`, so at least 8 rows (blinding factors are 6 for the circuits
   here), commitments to the fixed and sigma polynomials, `char`.
4. **The run's challenges outside `BadChallenge`** and `τ` not a root of `errPoly`, by evaluation.

Per hypothesis:

| Hypothesis | Lift to | What is missing beyond 1 to 4 |
|---|---|---|
| `SelectorsLinear` | T3 | a fixture with simple selectors (the Witness fixture assumes none, chapter I §6.3): the honest prover of the relation the verifier checks (`s1 · a` for both polynomials) on a table with `s1 = 0`, `s2 = 1`, `a = 1`; at least 8 rows |
| boolean selector | T4 | a lookup whose selector is a fixed column with values `1, −1` (`LookupSelectorsBoolean` fails, every other field of `KeyOf` holds); the prover sets the multiplicity to `0`; the experiment's success probability `≥ 1 − (#poles)/p` against `roundError` with the count 7 (or its analogue at the run's sizes) |
| characteristic bound | none over `Fr p` (§2) | a field of characteristic `p` with more than `4p` elements, which the verifier never uses; at the headline the hypothesis guards a non-trivial bound, not truth |
| `SrsOf` | T3 | KeyOf for the joint key `(setupOf true true true).vk` (owed, chapter I §6.2) or the forgery redone on the gate-only key, where `gate_jointWitness` proves `KeyOf`; `∀ w, ¬ C.Satisfied … instFalse w` from `not_square_17` through the gate field; `errPoly` at `τ = 3001` non-zero on the `σ = 5` forgery (the residual vanishes at `σ`, not at `τ`) |
| `inst.size ≤ n` | T3 | the toy key with an instance query of column 1 and the gate `fixed₀ · instance₁`; the honest prover of the eight zeros run with a transcript that absorbs the nine inputs (the transcript is the only place the raw inputs enter, SPEC §3.3); the proof that `pubEval` is `readAlgebra`'s computation (or `Formulas.instanceEvalsOf` wired into `Abs.Accepts`, chapter A) |
| coset disjointness | T4 | a key with `δ = 1` (or `δ ∈ H`) and two permutation columns; `copyC_keyData` gives the key of the copy-free circuit, whose honest prover is accepted; the experiment as for the boolean selector, against the count `#cells − 1` |

T3 cannot be falsified by dropping a count hypothesis while the bad sets are defined as "the
relation fails and the identity holds" (§2): the lift of those three is to T4, and T4's
experiment is a probability over the random oracle, so the lift also needs the probability of
the honest prover's acceptance, not only one accepted run.

## 4. Work breakdown

| Item | State |
|---|---|
| V1: the table | **done** (§1) |
| V2: `inst.size ≤ n` | **done** (`InstSize.lean`, verifier + relation level) |
| V2: coset disjointness | **done** (`Cosets.lean`, layer C count and relation level) |
| V2: characteristic bound | **done at the layer level** (`Lookup.lean`); no headline falsifier exists over `Fr p` (§2) |
| V2: boolean selector, count form | **done** (`Lookup.lean`, `selector_falsifier_count`) |
| V2: `SelectorsLinear`, at B's main lemma | **done** (`Selectors.lean`) |
| V3: what the lifts need | **done** (§3) |
| Headline lifts | open: they need `Layers.ofLayers` and new kernel-checked runs (§3) |
| Root module imports the four files | open (main session; `MidfallSecurity.lean` is read-only here) |
