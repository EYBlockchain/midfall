# 04 — Custom gates, trash argument, quotient (vanishing) check, linearisation

Research report for the Reference-verifier security spec. Research only: nothing in W or L was modified, no `lake`/build was run.

- **W** = `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011` (commit 41295e8a)
- **L** = `W/formal/.lake/packages` (Mathlib rev `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, ArkLib rev `608f550b89b881cc1c9c6c32825fcc61b53c96ab`, toolchain `leanprover/lean4:v4.36.0`)
- Lean paths below are relative to `W/formal/Midfall/Reference/Exec/` unless they start with `Spec/` (then `W/formal/Midfall/Spec/`). Rust paths are relative to `W/proofs/src/plonk/` unless they start with `proofs/`.

**Status of this file.** Complete: Sections 1–8 as briefed, Section 9 (most decision-relevant findings), Section 10 (what was not verified). Every Lean statement in Section 7 is a *proposal that was not compiled* (the rules forbid running `lake`). Library names cited as "verified" were found by `grep` in L at the quoted file and line; names marked "not verified" were not checked.

## Notation

| symbol | meaning |
|---|---|
| `F` | scalar field (`Fr p`), order `p` |
| `n = 2^k` | `vk.n`, number of rows; `ω` the domain generator; `H = {ω^i : i < n}`; `V(X) = X^n − 1` |
| `bf` | `cs.blindingFactors`; usable rows are `0 .. n − (bf+1) − 1`; row `u = n − bf − 1` carries `l_last`; rows `u+1 .. n−1` are blinding rows |
| `d` | `vk.csDegree` (recorded constraint-system degree) |
| `ℓ` | number of quotient limb commitments read by the verifier |
| `m` | number of identities in the flat list `e_0 … e_{m−1}` |
| `θ, β, γ, r, y, x` | lookup, permutation (two), trash, combination and evaluation challenges |
| `D` | largest degree of a polynomial the adversary can commit to (number of G1 SRS powers − 1). **Not** an input of `Reference.verify`: a parameter of the security game |
| `ρ` | largest probability of a single value of a challenge (`1/|Ch|` when uniform over `Ch ⊆ F`) |

---

## 1. Custom gates

### 1.1 Expression language

- Lean: `inductive Expression` at `Circuit.lean:435–446`, constructors `constant`, `selector`, `fixed`, `advice`, `instance`, `challenge`, `negated`, `sum`, `product`, `scaled`. Rust: `enum Expression<F>` at `circuit.rs:825–848`.
- Leaves: `Selector` (`Circuit.lean:323–327`; Rust `Selector(pub(crate) usize, bool)`, `circuit.rs:463–487`, the `bool` is "simple"), `FixedQuery` (`Circuit.lean:338–344`; Rust `:490–498`), `AdviceQuery` (`Circuit.lean:353–361`), `InstanceQuery` (`Circuit.lean:369–375`), `Challenge` (`Circuit.lean:401–405`; Rust `:601–622`), `Rotation` (`Circuit.lean:123–133`).
- Evaluation is a fold over callbacks: `Expression.Callbacks` (`Circuit.lean:500–520`), `Expression.evaluate` (`:527–537`); Rust `Expression::evaluate` (`circuit.rs:907–1012`).
- Degree: `Expression.degree` (`Circuit.lean:543–553`; Rust `circuit.rs:1206–1219`): constant and challenge 0; selector, fixed, advice, instance 1; negated and scaled keep the degree; sum is `max`; product is `+`.

### 1.2 How the verifier evaluates a query

`Expression.verifierCallbacks` (`Circuit.lean:1729–1755`; Rust closures at `mod.rs:524–551`):

| leaf | value |
|---|---|
| `constant c` | `c` |
| `selector _` | **panic** (`mod.rs:532`): virtual selectors must have been converted to fixed columns |
| `fixed q` | `fixedEvals[q.index]` |
| `advice q` | `adviceEvals[q.index]` |
| `instance q` | `instanceEvals[q.index]` |
| `challenge c` | `challenges[c.index]` |

The arrays are indexed by **position in the query tables** of the constraint system (`cs.fixedQueries`, `cs.adviceQueries`, `cs.instanceQueries`, each a list of `(column, rotation)`), not by column. Entry `i` of the fixed array is the claimed value `f_{col_i}(ω^{rot_i}·x)` (`queryEvalsAt`, `Circuit.lean:1696–1702`; `rotateOmega`, `Domain.lean:235–240`). The verifier never looks at the `columnIndex`/`rotation` stored inside the expression leaf: the agreement `cs.fixedQueries[q.index] = (q.columnIndex, q.rotation)` is an extra hypothesis. It already exists in the repository as `Midfall.Spec.namesQuery` (`Spec/Quotient.lean:65–72`) and `Expression.readable` (`Spec/Quotient.lean:77–86`).

**Polynomial meaning.** For column polynomials `f_c` (fixed), `a_c` (advice), `p_c` (instance) and challenge values `ch`, the denotation `⟦E⟧(X) ∈ F[X]` is the ring homomorphic extension of

```
⟦fixed q⟧    = f_{q.col}(ω^{q.rot}·X)      ⟦advice q⟧  = a_{q.col}(ω^{q.rot}·X)
⟦instance q⟧ = p_{q.col}(ω^{q.rot}·X)      ⟦challenge c⟧ = ch[c.index]      ⟦constant c⟧ = c
```

Rotations wrap around the domain: on the table, row `i` at rotation `ρ` reads row `(i + ρ) mod n` (prover side: `get_rotation_idx`, `evaluation.rs:12–13`, `rem_euclid`). With `col(ω^j) = table[col][j]` this gives the bridge lemma `⟦E⟧(ω^i) = E evaluated on row i of the table` (induction on `E`).

### 1.3 How gate polynomials are formed

- `ConstraintSystem::create_gate` (`circuit.rs:2124–2156`) runs the user closure, asserts the constraint list is non-empty (before the selector is applied), then calls `apply_selector_to_constraints` (`circuit.rs:2678–2699`):
  - `Constraints::with_selector(q, cs)` (`:1583`), `SelectorType::Multiplicative`: each polynomial becomes `q.clone() * constraint.poly`;
  - `Constraints::with_additive_selector(q, cs)` (`:1597–1605`), `SelectorType::Additive`: pushes `trash::Argument::new(names.join("&"), q, polys)` to `cs.trashcans` and returns `vec![]`, so the gate keeps **zero** polynomials (an empty gate stays in `cs.gates`);
  - `Constraints::without_selector(cs)` (`:1609`): polynomials unchanged.
- A `Gate` (`Circuit.lean:772–782`; Rust `circuit.rs:1618–1627`) records its polynomials and its `queriedSelectors`.
- Rust operator overloads restrict simple selectors: `Add` panics if either side contains a simple selector (`circuit.rs:1336–1350`, check at `:1339–1341`), `Sub` likewise (`:1373–1387`), `Mul` panics if **both** sides contain one (`:1410–1427`, check at `:1413–1415`). `Mul<F>` (→ `Scaled`, `:1450–1455`) and `Neg` have no check. Lean ports: `Expression.add/sub/mul` (`Circuit.lean:589–623`), `containsSimpleSelector` (`:561–573`). So an expression built with the operators that contains a simple selector is a product chain with exactly one occurrence of exactly one simple selector. **The enum is public**, so nothing forces this on a hand-built constraint system, and `Reference.verify` takes the key as given.

### 1.4 On which rows a gate must hold

The gate identities carry **no** active-row factor (unlike the permutation and lookup identities, which multiply by `l_0`, `l_last`, `1 − (l_last + l_blind)`). The quotient check therefore enforces `⟦P⟧(ω^i) = 0` on **all `n` rows**, blinding rows included.

Circuits avoid constraining the blinding rows through the fixed columns, not through the protocol: keygen lets fixed cells and selectors be assigned only on `usable_rows = 0 .. n − (cs.blinding_factors() + 1)` (`proofs/src/plonk/keygen.rs:82–84`, `:130–132`, `:262`), the rest stay 0, and `n ≥ cs.minimum_rows()` is checked (`keygen.rs:253`). A gate `q·g` is thus switched off on rows `≥ u` by `q = 0`. A gate **without** selector constrains the blinding rows too; since the prover fills advice blinding rows with random values (`prover.rs:596–729`), such a gate makes honest proofs fail (a completeness matter, no soundness effect). Because of the wrap-around, a gate enabled on a usable row close to `u` with a positive rotation reads `l_last`/blinding rows; this is standard halo2 behaviour and is the circuit author's business.

Lagrange polynomials on the key side: `compute_lagrange_polys` (`keygen.rs:359–402`): `l_blind` = indicator of the last `bf` rows, `l_last` at row `n − bf − 1`, `l_active = 1 − l_last − l_blind`. Verifier side: `lagrangeTriple` (`Verifier.lean:288–308`), from `lIRange` over rotations `−(bf+1) .. 0`: first entry is `l_last`, sum of the next `bf` is `l_blind`, last is `l_0`.

### 1.5 Selectors in this fork

- No selector compression. `directly_convert_selectors_to_fixed` (`circuit.rs:2160–2202`) gives every selector its own new fixed column (column index `nr_fixed_columns + selector index`), records `SelectorFlag(true, Some(column.index()))` for simple selectors (`:2176–2178`; Lean `SelectorFlag`, `Circuit.lean:817–821`), replaces `Expression::Selector` by a fixed query at `Rotation::cur()` (`:2179–2181`) everywhere (`replace_selectors_with_fixed`, `:2204–2261`), and shifts each `gate.queried_selectors` index by `nr_fixed_columns` (`:2195–2199`) so that the selector's index **is** its fixed-column index.
- Two kinds (`meta.selector()` → simple, `circuit.rs:2267–2272`; `meta.complex_selector()` → not simple, `:2276–2281`):
  - **complex selector**: an ordinary fixed column: committed in the key, evaluated by the prover, opened at `x`.
  - **simple selector**: its commitment is in `vk.fixedCommitments` but it is **never opened**. The verifier back-fills the missing evaluation with the constant `1` and puts the selector's commitment into the linearisation MSM (Section 4).
- Simple selectors are forbidden in lookups (`circuit.rs:1927–1930`, `:1984–1993`) and in the trash selector and trash constraints (`assert!(!selector.is_simple())`, `:2213–2217`, `:2254–2260`).
- Lean helpers: `ConstraintSystem.hasSimpleSelectorCol` (`Circuit.lean:1192–1194`), `numSimpleSelectors` (`:1204–1205`); Rust `has_simple_selector_col` (`circuit.rs:1838–1842`), `num_simple_selectors` (`:1845–1847`).

**What the verifier does with a gate** (`partiallyEvaluateIdentities`, `Verifier.lean:334–400`, gate part `:359–365`; Rust `mod.rs:524–551`):

```lean
let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
let simples := sels.map (fun s => s.index)
let selIdx := match simples with | x :: _ => some x | [] => none
pure (acc ++ (es.map fun e => (selIdx, e)))
```

Each polynomial of the gate is evaluated with the back-filled fixed array (every query of a simple-selector column reads `1`), and **every polynomial of the gate** receives the same tag: the index of the gate's *first* simple queried selector, or `none`. The existing spec has the same notion: `Midfall.Spec.firstSimple` (`Spec/Quotient.lean:101–102`, `g.queriedSelectors.toList.find? (·.isSimple)`), `simpleSelectorColumns` (`:105–106`), `QuotientReadable` (`:116–128`).

**The identity the verifier really enforces for a gate polynomial `P` of gate `g`** is therefore

```
I(X) = S_g(X) · P̃(X)
   S_g = fixed polynomial of column (firstSimple g).index, or 1 if the gate has no simple selector
   P̃   = ⟦P⟧ with every fixed query whose query-table column is a simple-selector column replaced by the constant 1
```

`I = ⟦P⟧` holds exactly when `P` is homogeneous of degree 1 in the query of the tag selector (at rotation 0) and contains no other simple-selector query. This is what the operators and `with_selector` produce for a gate with a single simple selector, but it is **not checked** by the verifier, and (see Section 8, hazard H1) it can fail even through the public Rust API when two polynomials of one gate use different simple selectors, or when one uses a simple selector and another none.

### 1.6 `Expression.challenge` and phases

- A `Challenge` has an index and a phase. In the verifier it is the field constant `challenges[c.index]` (degree 0).
- Transcript order (`parseTrace`, `Verifier.lean:148–268`; Rust `verifier.rs:24–231`): key hash, committed instances, instance values, then **for each phase in `cs.phases`** (`Circuit.lean:1524–1526`; Rust `phases`, `circuit.rs:2435–2439`): read the advice commitments of that phase, then squeeze every challenge whose phase is that phase (Rust `verifier.rs:112–144`). Then `θ` (`Verifier.lean:226`), lookup multiplicities, `β` (`:238`), `γ` (`:239`), permutation products, lookup commitments, the trash challenge (`:258`), trash commitments (`:259–264`), `y` (`:266`).
- `challenge_usable_after(phase)` (`circuit.rs:2404–2418`) allocates a challenge available after the given phase; `assert_phase_exists` (`:2423–2432`).
- Consequence for the statements: a challenge of phase `φ` is fixed after all advice columns of phases `≤ φ` are committed, and may be read by any gate. For the lemmas of this report the challenges are **constants**: once their values are fixed, every identity is a fixed univariate polynomial. The multi-phase aspect only changes the *relation* (the witness of phase `φ+1` may depend on the challenge of phase `φ`), which is the coordinator's "general relation".
- Hazard (Section 8, H8): a challenge whose phase is larger than every advice phase is never squeezed and keeps its initial value. `VerifyingKey.WellFormed.singlePhase` currently requires `numChallenges = 0` (`VerifyingKey.lean:154–230`).

---

## 2. The trash argument

### 2.1 What the code does

Sources: `trash.rs` (89 lines), `trash/prover.rs` (96), `trash/verifier.rs` (75), Lean `Trash.lean` (276).

- **Creation.** Only through `Constraints::with_additive_selector` (`circuit.rs:1597–1605`). Its doc comment (`:1590–1596`) is the only prose specification in the repository: the enforced constraint has the form `(sum_i r^i constraints[i]) - (1 - selector) * trash`, with `r` a Fiat–Shamir challenge and `trash` an unrestricted column. (The comment's `r^i` is loose: the code uses descending powers, below.)
- **Data.** `trash::Argument { name, selector, constraint_expressions }` (`trash.rs:11–15`); Lean `TrashArgument` (`Circuit.lean:1052–1058`). The selector must be a non-simple selector, and after keygen it is an `Expression::Fixed` (the prover has `unreachable!()` otherwise, `evaluation.rs:623–626`). All real uses pass a `complex_selector()`: `circuits/src/hash/poseidon/poseidon_chip.rs:254` (`q_partial_round`, declared `:180`), `proofs/examples/two-chip.rs:286` (`s_mul`, `:261`), `proofs/src/dev/cost_model.rs:903`.
- **Degree.** `required_degree = max(2, max_i degree(C_i))` (`trash.rs:31–34`, the `2` "comes from (1 - q) * trash"); Lean `TrashArgument.requiredDegree` (`Circuit.lean:1064–1065`). Compare `1 + deg C` for a multiplicative selector: this is the purpose of the argument (upstream commit title: Poseidon degree reduced to 5).
- **Challenge.** `trash_challenge` is squeezed unconditionally (even with no trashcan) after the lookup commitments: Rust `verifier.rs:194`, Lean `Verifier.lean:258`. Then one trash commitment per trashcan (`verifier.rs:204–212`, `Trash.readCommitted`, `Trash.lean:125–128`), then `y`.
- **Committed polynomial.** `trash/prover.rs:27–69`: the trash polynomial of a trashcan is the Lagrange vector, over **all `n` rows**, of the compressed expression `Σ_i r^{k−1−i} C_i` evaluated on the table, committed with `CS::commit_lagrange` (no blinding) and written to the transcript. So the honest `t` equals the compressed value on every row.
- **Evaluation.** One evaluation `t(x)` per trashcan (`Trash.Committed.evaluate`, `Trash.lean:132–135`; `trash/verifier.rs:42–62`), one opening query at `x` (`Trash.Evaluated.queries`, `Trash.lean:140–144`; `trash/verifier.rs:66–74`).
- **Identity.** `Trash.expressions` (`Trash.lean:169–181`; Rust `trash.rs:58–88`):

```lean
let compressed ← (argument.constraintExpressions.toList.foldlM
    (init := (0 : Fr p)) fun acc e => do pure (acc * trashChallenge + (← evaluateExpression e)))
let q ← evaluateExpression argument.selector
return #[compressed - (1 - q) * ev.trashEval]
```

  Horner in `r`, left fold: for constraints `C_0 … C_{k−1}` the identity of the trashcan is

```
T_r(X) = Σ_{i<k} r^{k−1−i} · C_i(X)  −  (1 − q(X)) · t(X)        must vanish on all of H
```

  No active-row factor, exactly like a gate. With `k = 0` it degenerates to `(1 − q)·t = 0`.
- **Prover numerator.** `evaluation.rs:592–632`: `*value = *value * y + (compressed_expression - (one - q) * trash_poly[idx])` (`:629`).
- **Blinding.** Each trashcan adds 1 to `blinding_factors` (Section 5).

### 2.2 The relation it enforces

For a row `a ∈ H` write `q = q(a)`, `comp = Σ r^{k−1−i} C_i(a)`.

- **Exact row-wise equivalence** (no probability): `∃ t, comp − (1 − q)·t = 0  ⟺  (q = 1 → comp = 0)`. If `q ≠ 1` take `t = comp/(1 − q)`.
- Hence the enforced relation is: **on every row where the selector equals 1, all constraints vanish.** Rows where `q ≠ 1` are unconstrained, *whatever* the value of `q` (0 or anything else).
- Contrast with a multiplicative selector `q·C = 0`, which enforces `C = 0` on every row where `q ≠ 0`. The two agree only for boolean selectors. A selector that is "neither 0 nor 1" on a row switches the constraint **off** for the additive form and **on** for the multiplicative form. The fixed column is part of the circuit, so this is a property of `KeyOf circuit vk`, not of the proof; the relation in the spec should be stated with `q = 1`, without assuming booleanity.
- **Honest prover and non-boolean selectors.** The honest `t` is `comp` on every row. Then `T_r(a) = comp − (1 − q)·comp = q·comp`: zero iff `q = 0` or `comp = 0`. So with a non-boolean selector value the honest prover fails although a valid `t` exists. This does not concern verifier-side completeness (which quantifies over polynomials satisfying the identity).

### 2.3 Soundness lemma (paper proof, explicit error)

**Setting.** The constraints `C_i` read only fixed, advice, instance columns and user challenges, all of which are fixed in the transcript before `r` is squeezed (every advice phase precedes `θ`). The trash polynomial `t` is committed after `r`; the adversary may choose it depending on `r`.

**Lemma T (trash compression).** Let `q, C_0, …, C_{k−1} ∈ F[X]` be fixed. Suppose there is a row `a ∈ H` with `q(a) = 1` and `C_i(a) ≠ 0` for some `i`. Then

```
B_r := { r ∈ F : ∃ t ∈ F[X], T_r vanishes on H }     has   |B_r| ≤ k − 1.
```

*Proof.* If `T_r(a) = 0` for some `t`, then since `1 − q(a) = 0` we get `g(r) = 0` for `g(Y) := Σ_{i<k} C_i(a)·Y^{k−1−i} ∈ F[Y]`. `g` is non-zero (the coefficient of `Y^{k−1−i}` is `C_i(a) ≠ 0`, and the exponents are distinct) and has degree `≤ k − 1`, so it has at most `k − 1` roots. ∎

- One violating row is enough; there is no union over rows.
- With several trashcans, a violated statement has one violated trashcan `τ`; the bad set is contained in the root set for that trashcan, so the error is `max_τ (k_τ − 1)·ρ_r`, not a sum.
- **Error:** `ε_trash = max_τ (k_τ − 1) · ρ_r`. For `k = 1` the error is 0 (the challenge is not used).
- The lemma does not need `t` to be committed after `r`, nor any degree bound on `t`; it needs only that the `C_i` and `q` are fixed before `r`.

**Lemma T′ (completeness direction).** If for every `a ∈ H`, `q(a) = 1 → ∀ i, C_i(a) = 0`, then for every `r` there is `t` of degree `< n` such that `T_r` vanishes on `H` (interpolate `t(a) = comp(a)/(1 − q(a))` where `q(a) ≠ 1`, and `0` elsewhere).

### 2.4 Upstream description (web)

Queries never contained the project name. Findings:

- `W/proofs/CHANGELOG.md:110`: "Introduce trash arguments for additive selectors [#59]"; `:72`: "Cost model properly accounts for PIs and fix trash argument [#154]".
- Upstream PR #59, `https://github.com/midnightntwrk/midnight-zk/pull/59` ("Trash arguments and additive selectors"), opened 5 Aug 2025, merged 13 Aug 2025: **no description**; commit titles only ("proofs: introduce trash argument", "circuits/poseidon: reduce degree to 5 with additive selector"). No soundness discussion.
- Upstream PR #154, `https://github.com/midnightntwrk/midnight-zk/pull/154`: no description; a commit "Fix trash argument" whose content I could not inspect.
- Upstream `main` has since moved on (CHANGELOG on `main`, fetched 2026-12-24): PR #513 squeezes the trash challenge right after `γ`, before the permutation and lookup commitments, and commits trash polynomials in a generic argument group; PR #639 changes how the trash polynomial is computed. The pinned tree W predates these: in W the trash challenge comes after the lookup commitments. Lemma T holds for both orders.
- I found **no** upstream document, book chapter or paper describing the argument or proving its soundness. The doc comment at `circuit.rs:1590–1596` is the only prose specification. The proof in 2.3 is my own derivation from the code.

---

## 3. The combined vanishing check: identities, order, powers of `y`

### 3.1 The flat list of identities

Built by `partiallyEvaluateIdentities` (`Verifier.lean:334–400`; Rust `partially_evaluate_identities`, `mod.rs:470–608`). For one proof the list is (`Verifier.lean:386`)

```lean
pure (gateTerms ++ (permEs.map fun e => (none, e)) ++ lookupTerms ++ trashTerms)
```

| # | block | order inside the block | tag | source |
|---|---|---|---|---|
| 1 | gates | gates in `cs.gates` order, polynomials in gate order | `firstSimple g` (same for all polynomials of the gate) | `Verifier.lean:359–365`, `mod.rs:524–551` |
| 2 | permutation | `l_0·(1 − z_0)`; `l_last·(z_last² − z_last)`; for `i ≥ 1`: `l_0·(z_i − z_{i−1}(ω^{last}·x))`; then per set `(1 − (l_last + l_blind))·(z_i(ωx)·Π(v + β·σ + γ) − z_i(x)·Π(v + β·x·δ^{…} + γ))` | `none` | `Permutation.expressions`; Rust `permutation.rs:187–282`, `mod.rs:552–569` |
| 3 | lookups (LogUp) | per lookup: boundary `(l_0 + l_last)·Z(x)`; one helper identity per chunk; the accumulator identity times the active-row factor | `none` | `Logup.expressions`; Rust `logup.rs:400–482`, `mod.rs:570–589` |
| 4 | trash | one identity per trashcan, in `cs.trashcans` order | `none` | `Trash.expressions`, `Trash.lean:169–181`; `mod.rs:590–604` |

With several proofs the per-proof lists are concatenated (`Verifier.lean:388–399`); the five per-proof vectors are zipped, so a shorter one truncates silently. The `verify` path uses one proof. The exact formulas of blocks 2 and 3 belong to the permutation and lookup reports; I quote them only for the order (the permutation expressions were read in `permutation.rs:187–282`, the LogUp ones in `logup.rs:400–482`).

### 3.2 Powers of `y`

`computeLinearizationCommitment` walks the list **in reverse** with a running power starting at 1 (`Linearization.lean:108–112`; Rust `linearization/verifier.rs:74–78`):

```lean
let groupedPairs :=
  expressions.toList.reverse.foldl (init := (([] : List (Option Nat × F)), (1 : F)))
    (fun st e => ((groupedAdd st.1 e.1 (st.2 * e.2)), st.2 * y))
```

So identity `e_j` has coefficient **`y^{m−1−j}`**: the first identity gets `y^{m−1}`, the last gets `y^0`. This matches the prover's Horner accumulation `value = value·y + identity` in the same order (`evaluation.rs:244–248` for gates, `:430–516` permutation, `:518–590` lookups, `:592–632` trash).

### 3.3 The quotient

- Prover (`prover.rs:52–118`, `compute_h_poly`): `h = (Σ_j y^{m−1−j} I_j)/(X^n − 1)`, truncated to `(n − 1)·quotient_poly_degree` coefficients (`:75`), cut into limbs of `n − 1` coefficients (`:98`). `blind_quotient_limbs` (`:120–132`) asserts at least 2 limbs, appends a random coefficient `t_i` to limb `i − 1` (at `X^{n−1}`) and subtracts `t_i` from the constant coefficient of limb `i`; the last limb gets a 0. The recombination `Σ_i X^{i(n−1)}·h_i` is unchanged. With feature `single-h-commitment` there is one commitment of the whole `h` (needs an SRS of at least `h_poly.len()` powers, `:79–92`).
- Verifier (`Verifier.readAlgebra`, `Verifier.lean:881–976`; Rust `verifier.rs:283–327`):
  - number of limb commitments `nbQuotientComs := if feat.outerSingleHCommitment then 1 else vk.domain.getQuotientPolyDegree` (`Verifier.lean:890–892`; `Features.outerSingleHCommitment`, `Features.lean:70`; `Features.solidity` has it off, `Features.lean:84`; `getQuotientPolyDegree`, `Domain.lean:222`);
  - then `x` is squeezed (`Verifier.lean:894`, `verifier.rs:304`);
  - `splittingFactor := powVartime x (vk.n − 1)` (`:897`, Rust `:326`), `xn := splittingFactor * x` (`:898`, Rust `:327`).

### 3.4 How the combination is checked: no field equation, one extra opening

The proof contains **no evaluation of `h`** and the verifier performs **no explicit field equation** `Σ y^… e_j = (x^n − 1)·h(x)`. Instead (`computeLinearizationCommitment`, `Linearization.lean:88–133`; Rust `linearization/verifier.rs:45–104`) it builds a *linear* commitment reference and one opening claim:

```
L  :=  Σ_{i<ℓ} (1 − x^n)·(x^{n−1})^i · [h_i]   +   Σ_{s} c_s · [q_s]
          c_s := Σ_{j : tag_j = some s} y^{m−1−j} · e_j          ([q_s] = vk.fixedCommitments[s])
v  :=  − Σ_{j : tag_j = none} y^{m−1−j} · e_j
claim:  L opens at x to v
```

- limb scalars: `limbStep := 1 − xn`, multiplied by `splittingFactor` at each step (`Linearization.lean:100–105`; Rust `splitting_pow = F::ONE - *xn`, `linearization/verifier.rs:65`);
- `none` bucket: `expectedEval − eval` (`Linearization.lean:125`; Rust `expected_eval -= eval`, `:91`);
- `some colIdx` bucket: point `vk.fixedCommitments[colIdx]` (`Linearization.lean:119–124`; panic `linearization/verifier.rs:84` if out of range, checked up front at `Linearization.lean:94–96`);
- MSM order: limbs first, then selector buckets in `BTreeMap` key order (`groupedAdd`, `Linearization.lean:62–71`, `optionNatLt`, `:54–57`); relevant for byte equality, not for soundness;
- result: `VerifierQuery.newLinear x (CommitmentLabel.custom "linearization_poly") pts scals labs expectedEval` (`Linearization.lean:132–133`; `VerifierQuery.newLinear`, `Query.lean:185–193`, two length panics `proofs/src/poly/query.rs:217`, `:222`; `CommitmentReference.linear`, `Query.lean:127–131`).

The query is appended **last** to the multi-open query list (`Verifier.collectQueries`, `Verifier.lean:774–845`; Rust `iter::once(lin_com)`, `verifier.rs:646`), and the whole list goes to `CS::multi_prepare` (`verifier.rs:651`).

**Equivalent field equation.** If every commitment opens to a polynomial (`[h_i] ↦ h_i`, `[q_s] ↦ q_s`), the claim `L(x) = v` is, after moving terms,

```
Σ_j y^{m−1−j} · I_j(x)  =  (x^n − 1) · Σ_{i<ℓ} x^{i(n−1)} · h_i(x)
     I_j(x) := q_{tag_j}(x)·e_j   if tag_j = some s,     I_j(x) := e_j   otherwise.
```

So the "final equation" of the vanishing argument exists only inside the KZG multi-open. The security statement for it must go through the opening argument (Section 4.3).

---

## 4. Linearisation

### 4.1 What the proof contains after `x` (read order)

`Verifier.readAlgebra` (`Verifier.lean:881–976`; Rust `verifier.rs:329–439`):

1. instance evaluations: for public instance columns the verifier computes them itself from the instance values with a Lagrange window; for committed instances they are read from the proof (`verifier.rs:329–377`);
2. advice evaluations, one per advice query (`verifier.rs:379–393`);
3. fixed evaluations: `numFixedColumns − numSimpleSelectors` scalars are read, then a `1` is inserted at every fixed-query index whose column is a simple-selector column (`Verifier.readFixedEvals`, `Verifier.lean:737–751`, `listInsertAt acc idx 1`; Rust `fixed_evals.insert(idx, F::ONE)`, `verifier.rs:395–412`);
4. permutation common evaluations (the `σ` polynomials) (`verifier.rs:414`);
5. permutation product evaluations (`verifier.rs:416–419`);
6. lookup evaluations (`verifier.rs:421–429`);
7. trash evaluations, one per trashcan (`verifier.rs:431–439`).

The record is `Verifier.AlgebraRead` (`Verifier.lean:856–873`).

### 4.2 What is not opened

- the quotient limbs `h_i` (no evaluation in the proof; their commitments appear only inside `L`);
- the simple-selector fixed columns (the prover writes one fixed evaluation per **non-simple** fixed query, `prover.rs:861–873`; the verifier's fixed opening queries are filtered to non-simple columns, `Verifier.lean:774–845`, Rust `verifier.rs:635`);
- `L` itself has no evaluation in the proof: its claimed value `v` is computed by the verifier.

Prover side: `compute_linearization_poly` (`linearization/prover.rs:41–86`) builds `L'(X) = Σ y^… eval·fixed_polys[col] − Σ (x^n − 1)·splitting^i·limb_i` and the constant `C` separately; the verifier uses `−C` (doc comment `linearization/verifier.rs:10–42`; CHANGELOG `W/proofs/CHANGELOG.md:47` "Implemented linearization prover [#190]", `:37` constant part split off [#313]).

### 4.3 The soundness lemma for the linearisation, and what it needs

**Lemma L (linearisation, algebraic).** Let `e_j`, `tag_j`, `c_s`, `v` be as in 3.4 and let `h_i(x)`, `q_s(x)` be field elements. Then

```
(Σ_i (1 − x^n)·(x^{n−1})^i·h_i(x)) + Σ_s c_s·q_s(x) = v
   ⟺   Σ_j y^{m−1−j}·I_j(x) = (x^n − 1)·Σ_i (x^{n−1})^i·h_i(x).
```

This is a regrouping of finite sums (`ring` after `Finset.sum` manipulations). Error 0.

**What turns the opening claim into the left-hand side.** Three facts about the commitment scheme, to be provided by the KZG/AGM layer:

- (a) *binding to polynomials*: every commitment in the transcript and in the key has an associated polynomial of degree `≤ D` (AGM: the algebraic representation over the SRS; for the key: `KeyOf circuit vk` says `vk.fixedCommitments[s]` commits to the circuit's fixed polynomial `q_s`);
- (b) *linearity*: the polynomial associated with `Σ_k a_k·P_k` is `Σ_k a_k·f_{P_k}`. In the AGM this is by definition of the representation of a group element the verifier computes from already-represented elements. It is what makes a `CommitmentReference.linear` sound without the prover ever committing to `L`;
- (c) *evaluation binding of the multi-open*: for each accepted query `(C, z, val)`, `f_C(z) = val` (up to the multi-open error, other report).

From (c) on the ordinary queries, every evaluation read in 4.1 equals the associated polynomial at the rotated point, so `e_j` is the value at `x` of the partially evaluated identity. From (a), (b), (c) on the last query, the left-hand side of Lemma L holds with the true `h_i(x)`, `q_s(x)`. Hence

```
P_y(x) = 0     where   P_y(X) := Σ_j y^{m−1−j}·I_j(X) − (X^n − 1)·Σ_i X^{i(n−1)}·h_i(X),
                        I_j(X) := q_{tag_j}(X)·P̃_j(X)  (gates)   or the identity polynomial itself.
```

**Important qualification.** The evaluations `e_j` equal the values of the *identity polynomials* only if the verifier's own computed inputs are the true polynomial values: the Lagrange values `l_0(x), l_last(x), l_blind(x)` and the public-instance evaluations. Both come from `lIRange` (`Domain.lean:256–263`), which returns 0 instead of the true value when `x^n = 1` (Section 8, H3). So the step "accepted ⇒ `P_y(x) = 0`" needs `x ∉ H`.

**Completeness direction.** If the evaluations in the proof are the true ones, `x ∉ H`, and `Σ_j y^{m−1−j} I_j = (X^n − 1)·Σ_i X^{i(n−1)} h_i` as polynomials, then the polynomial `L_x(X) := Σ_i (1 − x^n)(x^{n−1})^i·h_i(X) + Σ_s c_s·q_s(X)` satisfies `L_x(x) = v`, so the last query is a true opening claim and the honest opening proof exists.

### 4.4 Upstream evidence on the selector hazard (web)

The CHANGELOG on upstream `main` (fetched 2026-12-24) lists, after the pinned version:

- PR #547 (`https://github.com/midnightntwrk/midnight-zk/pull/547`, Oct 2026): `ConstraintSystem::create_gate` now panics on a gate whose polynomials are not all multiples of the same simple selector; the commit message says such a gate is one the verifier would mishandle by taking the selector's evaluation as 1.
- PR #566 (`https://github.com/midnightntwrk/midnight-zk/pull/566`, Oct 2026): the linearisation is removed; simple selectors become ordinary fixed columns that are committed, evaluated and opened; `SelectorFlag` is removed; the verifier then checks that the quotient commitment scaled by `(1 − x^n)` opens to `−nu(x)`.

So upstream itself identified the gap described in Section 1.5 / hazard H1, and the linearisation of W is a property of the **pinned** version only. Whether the check of #547 is absent in W is confirmed in Section 8 (H1).

---

## 5. Degrees, quotient pieces, blinding

### 5.1 Definitions in the code

- **`Expression.degree`** (`Circuit.lean:543–553`; Rust `circuit.rs:1206–1219`): see 1.1.
- **`ConstraintSystem.degree`** (`Circuit.lean:1544–1564`; Rust `circuit.rs:2443–2468`). Candidates: `cs.permutation.requiredDegree` (always present; 3 in this fork by my reading of `permutation.rs:45–80`), the maximum `TrashArgument.requiredDegree`, the maximum `Expression.degree` over all gate polynomials, and `cs.minimumDegree`. `dwl` ("degree without lookup") is their maximum. Each batched lookup is then asked `degreeBatchedArgument dwl` (Rust `logup.rs:241–270`) and the result is `max dwl (max of those)`. The doc comment notes that this is not idempotent in the lookups (the raised degree is not fed back into the chunking).
- **`vk.csDegree`** is a *free field* of `VerifyingKey` (`VerifyingKey.lean:61–77`). Rust sets it to `cs.degree()` (`mod.rs:233`, in `from_parts`, `:223–280`) and builds the domain with `EvaluationDomain::new(cs.degree() as u32, k)` (`mod.rs:175`). In Lean the tie is the hypothesis `VerifyingKey.WellFormed` (`VerifyingKey.lean:154–230`): `csDegreeMatches`, `chunkLenPositive` (`3 ≤ csDegree`), `domainConsistent` (`n = 2^k ∧ quotientPolyDegree = csDegree − 1`). `WellFormed` is **not** a hypothesis of `Reference.verify`.
- **Number of quotient pieces.** `EvaluationDomain.new` (`Domain.lean:125–185`) sets `quotientPolyDegree := j − 1` for a requested degree `j`; the verifier reads `ℓ = vk.domain.getQuotientPolyDegree` limb commitments, or 1 with `single-h-commitment` (`Verifier.lean:890–892`). For a well-formed key `ℓ = d − 1`.
- **`blindingFactors`** (`Circuit.lean:1588–1608`; Rust `circuit.rs:2472–2513`):

```
f0 = max over numAdviceQueries (1 if the vector is empty)
f1 = max 3 f0
f2 = f1 + number of trashcans
f3 = f2 + Σ over lookups of numChunks(cs.degree)
bf = f3 + 1 + 1 + 1          (panic circuit.rs:2510 above i32::MAX)
```

- **Usable rows**: `0 .. n − (bf + 1)` (`keygen.rs:82–84`). `minimum_rows = bf + 3` (`circuit.rs:2517–2525`, not ported; checked by keygen at `keygen.rs:253`).

### 5.2 Honest degrees

With all column polynomials of degree `≤ n − 1`:

- gate identity: `≤ degree(P)·(n − 1) ≤ d·(n − 1)`;
- permutation product identity: active-row factor (`n − 1`) × `z` (`n − 1`) × `chunk_len = d − 2` column factors: `d·(n − 1)` (`permutation.rs:187–282`);
- trash identity: `max(2, max deg C_i)·(n − 1) ≤ d·(n − 1)`;
- numerator `N_y = Σ y^{m−1−j} I_j`: degree `≤ d·(n − 1)`;
- quotient `h = N_y/(X^n − 1)`: degree `≤ d(n − 1) − n = (d − 1)(n − 1) − 1`, i.e. `(d − 1)(n − 1)` coefficients = `d − 1` limbs of `n − 1` coefficients (`prover.rs:75`, `:98`);
- after blinding each limb but the last has `n` coefficients (degree `≤ n − 1`); the last has degree `≤ n − 2`.

SRS need: `n` G1 powers for the limb form; `(d − 1)(n − 1)` powers with `single-h-commitment` (`prover.rs:79–92`).

### 5.3 Degree bounds that soundness needs

Soundness must not assume honest degrees. In the AGM every commitment is bound to a polynomial of degree `≤ D` (`D + 1` = number of G1 SRS powers given to the adversary; `D ≥ n − 1`; `D` may be larger than `n − 1`, and must be for `single-h-commitment`).

- **Gates, trash, y-combination: no degree bound at all.** These lemmas only use values on `H`.
- **Evaluation at `x`:** needs `natDegree P_y ≤ Δ` with

```
Δ = max( Δ_N ,  n + (ℓ − 1)(n − 1) + D )
Δ_N = max_j natDegree I_j  ≤  δ·D        (δ = largest true expression degree of an identity,
                                          a Lagrange or fixed factor counted as one leaf, D ≥ n − 1)
```

  For `D = n − 1`, `ℓ = d − 1`, `δ = d`: `Δ = d(n − 1) + 1` (the `+1` because an adversarial last limb may have degree `n − 1`).
- The bound uses the **true** degrees `δ`, not the recorded `csDegree`. A wrong `csDegree` changes `ℓ` (hence `Δ`), the permutation and lookup chunking, and completeness; it does not break the lemmas.
- No bound `deg < n` on the advice polynomials is needed here. The extracted witness is the table of values of the advice polynomials on `H`, which is defined for any degree. (A degree bound `< n` matters for zero-knowledge and for uniqueness of interpolation, not for these lemmas.)
- **`D` is not an input of `Reference.verify`**: the verifier holds only the KZG verification parameters. The final error bound therefore has a parameter of the security game (SRS length) in it; the theorem statement must quantify over it explicitly.

---

## 6. Paper proofs with explicit error terms

### 6.0 Conventions

- A challenge is a random variable `c` with values in `F`. `ρ_c := max_a Pr[c = a]`. If `c` is uniform over a set `Ch ⊆ F` then `ρ_c = 1/|Ch|`. For any `B ⊆ F`: `Pr[c ∈ B] ≤ |B ∩ supp c|·ρ_c ≤ |B|·ρ_c`. All lemmas below are therefore stated as **cardinality bounds on a bad set**; the probability layer is one line on top, and a challenge set that is a strict subset of the field costs nothing extra.
- Example (Keccak transcript, `proofs/src/transcript/implementors.rs:20`, `sample_keccak_digest_be_mod_r`): the challenge is a 256-bit digest reduced modulo the field order. For the BLS12-381 scalar field `2^256/p ≈ 2.208`, so each residue has 2 or 3 preimages and `ρ = 3/2^256 ≈ 1.36/p` if the digest is uniform. (I did not re-read the Lean transcript's sampling function for this report; Blake2b in Rust uses `from_uniform_bytes`.)
- The errors below are per-round ("round-by-round") errors. Their combination under Fiat–Shamir (factor in the number of random-oracle queries) belongs to the Fiat–Shamir report.
- `ZeroOn H f` means `∀ a ∈ H, f(a) = 0`. For `n ≥ 1` and `ω` a primitive `n`-th root of unity, `ZeroOn H f ⟺ (X^n − 1) ∣ f`.

### 6.1 (i) Combination with powers of `y`

**Lemma Y.** Let `I_0, …, I_{m−1} ∈ F[X]` be fixed and suppose some `I_{j0}` does not vanish on `H`. Then

```
B_y := { y ∈ F : ZeroOn H (Σ_j y^{m−1−j}·I_j) }     has   |B_y| ≤ m − 1.
```

*Proof.* Pick `a ∈ H` with `I_{j0}(a) ≠ 0`. For `y ∈ B_y`, `g(y) = 0` where `g(Y) := Σ_j I_j(a)·Y^{m−1−j} ∈ F[Y]`. The exponents `m − 1 − j` are distinct, so the coefficient of `Y^{m−1−j0}` in `g` is `I_{j0}(a) ≠ 0`: `g ≠ 0`, `deg g ≤ m − 1`, at most `m − 1` roots. ∎

- **Error:** `ε_y = (m − 1)·ρ_y`.
- `y = 0` is not special: it is one of the possible roots (then only the last identity is checked).
- The proof is pointwise at one row; it avoids reduction modulo `X^n − 1`.
- **Converse (completeness).** If every `I_j` vanishes on `H` then for every `y` the combination vanishes on `H`. Trivial (`ZeroOn` is closed under linear combinations).
- **Timing requirement.** All `I_j` must be fixed before `y`: true, since the trash commitments are the last messages before `y` (`Verifier.lean:259–266`) and the limbs `h_i` do not occur in the `I_j`.

### 6.2 (ii) Evaluation at `x`

**Lemma X.** Let `N ∈ F[X]` not vanish on `H` (`n ≥ 1`, `ω` primitive), let `h_0, …, h_{ℓ−1} ∈ F[X]` be arbitrary, `h := Σ_i X^{i(n−1)}·h_i`, and `P := N − (X^n − 1)·h`. Then `P ≠ 0`, hence

```
B_x := { x ∈ F : N(x) = (x^n − 1)·Σ_i (x^{n−1})^i·h_i(x) }     has   |B_x| ≤ natDegree P ≤ Δ.
```

*Proof.* If `P = 0` then `(X^n − 1) ∣ N`, so `N` vanishes on `H`: contradiction. A non-zero polynomial has at most `natDegree` roots, and `B_x` is the root set of `P` (`(x^{n−1})^i = x^{i(n−1)}`). ∎

- The polynomial statement needs **no** exclusion of `x ∈ H`.
- **The implemented check needs it.** The verifier's inputs to the identities are the true polynomial values only when `x^n ≠ 1` (4.3, H3). So the bad event for the round is `x ∈ B_x ∪ H`:
- **Error:** `ε_x = (Δ + n)·ρ_x`, `Δ` from 5.3.
- **Converse (completeness).** If `N` vanishes on `H` there is a unique `h` with `N = (X^n − 1)·h`; for any limbs with `Σ_i X^{i(n−1)} h_i = h` the equation holds at **every** `x`. For the implemented check one again needs `x^n ≠ 1`; this is the existing exclusion event `EvalChallengeInDomain` (`Spec/Exclusions.lean:746–753`).
- **Timing requirement.** `N = N_y` and the `h_i` must be fixed before `x`: true, the limb commitments are read before `x` is squeezed (`Verifier.lean:890–894`).

### 6.3 (iii) Linearisation

Lemma L of 4.3: a ring identity, **error 0**. Its hypotheses (binding, linearity, evaluation binding) carry the KZG/AGM and multi-open errors, which are accounted for once in the opening layer and not again here. Converse: 4.3, completeness direction.

### 6.4 Trash

Lemma T of 2.3: `ε_trash = max_τ (k_τ − 1)·ρ_r`. Converse: Lemma T′.

### 6.5 Putting the four together (the part of the IOP owned by this report)

Fix the transcript prefix up to (not including) `r`. Let `Sat` be: every gate identity `I_j` (in the verifier's form `S_g·P̃`) vanishes on `H`, and every trashcan satisfies its row relation (2.2). The permutation and lookup identities are handled by their own lemmas (other reports) and enter here only as members of the list `I_j`.

| step | bad event | bound on the number of bad challenge values |
|---|---|---|
| `r` | some trashcan violates its row relation, yet some `t` makes `T_r` vanish on `H` | `max_τ (k_τ − 1)` |
| `y` | some `I_j` does not vanish on `H`, yet `N_y` does | `m − 1` |
| `x` | `N_y` does not vanish on `H`, yet the check passes; or `x ∈ H` | `Δ + n` |
| openings | the linear query is accepted although `L_x(x) ≠ v` for the bound polynomials | KZG layer |

So, conditioned on the opening layer being sound: if the verifier accepts and none of the three challenges is bad, then every identity vanishes on `H`, hence all gate identities hold on all rows and all trash row relations hold.

### 6.6 Converse directions together (verifier-side completeness for this part)

Assume: `x^n ≠ 1`; all identity polynomials vanish on `H` (for the trash identities: with the given `t`); `h_i` are limbs of the true quotient; every evaluation in the proof is the true value; openings are valid. Then `Σ_j y^{m−1−j} I_j(x) = (x^n − 1)·Σ_i x^{i(n−1)} h_i(x)`, so by Lemma L the last query `(L, x, v)` is a true claim about `L_x`. Further hypotheses needed for "every check passes" in the executable: no evaluation fault (`Expression.readable`, array bounds from `WellFormed`), and no LogUp inversion panic (`LookupZeroDenominator`, `Spec/Exclusions.lean:711–719`).

---

## 7. Proposed Lean 4 statements

**None of this was compiled** (no `lake`). The statements are written against names found by `grep` in L (table in 7.10) and against the Reference definitions re-read for this report: `Expression` (`Circuit.lean:435–446`), `FixedQuery`/`AdviceQuery`/`InstanceQuery` (`index : Option Nat`, `columnIndex : Nat`, `rotation : Rotation`; `Circuit.lean:338–375`), `Challenge` (`index`, `phase`; `:401–405`), `Gate` (`polys`, `queriedSelectors`; `:772–782`), `TrashArgument` (`selector`, `constraintExpressions`; `:1052–1058`), `ConstraintSystem` (`gates`, `fixedQueries`, `trashcans`, `selectorFlags`, …; `:1098–1139`). `Rotation` has an integer projection used as `rot.int` in `Spec/Quotient.lean:71`. Namespaces and universe details will need adjusting; `Expression` lives in `Midfall.Halo2` (see `_root_.Midfall.Halo2.Expression.readable`, `Spec/Quotient.lean:77`).

Design choices:

1. **Counting lemmas first.** Every probabilistic step is a bound on the cardinality of a bad set inside an arbitrary finite challenge set `Ch : Finset F`. The probability statement (ArkLib/VCVio `Pr{…}[…]`) is derived on top. This keeps the lemmas usable for a non-uniform or subset challenge distribution.
2. **Reuse ArkLib's vocabulary**: `Polynomial.ZeroOn` (`L/ArkLib/ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:34`), the row domain `Plonk.Batch.points ω hω` (`L/ArkLib/ArkLib/ProofSystem/Plonk/Batch/Data.lean:26`), and `Plonk.Quotient.nodal_eq` (`L/ArkLib/ArkLib/ProofSystem/Plonk/Quotient/Data.lean`).
3. **Two gate predicates**: the circuit's (`GatesSatisfied`) and the verifier's (`GateIdentitiesVanish`), linked by a selector-linearity hypothesis that belongs in `KeyOf`.

```lean
import Mathlib
import ArkLib.Data.Polynomial.FiniteDomainQuotient
import ArkLib.ProofSystem.Plonk.Quotient.Data
-- plus the Reference: Midfall.Reference.Exec.{Circuit, Trash, Linearization, Verifier}, Midfall.Spec.Quotient

open Polynomial
open scoped Classical   -- the bad sets are filters by undecidable-looking predicates (∃ t : F[X], …)

namespace Midfall.Security.Vanishing

variable {F : Type} [Field F] [DecidableEq F]
```

### 7.1 Denotation of expressions

```lean
/-- **The polynomials behind a transcript.** One polynomial for each fixed, advice and instance
    column, the domain generator, and the values of the user challenges. In the soundness proof
    the advice polynomials are the extractor's; the fixed ones are the circuit's (`KeyOf`). -/
structure PolyEnv (F : Type) [Field F] where
  ω : F
  fixed : Nat → F[X]
  advice : Nat → F[X]
  inst : Nat → F[X]
  challenges : Nat → F

/-- **The polynomial that an expression denotes.** A query of the column `c` at the rotation `ρ`
    denotes `col_c (ω ^ ρ * X)`; a challenge denotes a constant. A virtual selector denotes `0`:
    `Expression.readable` (`Spec/Quotient.lean`) excludes it, and every statement that uses
    `denote` assumes `readable`. -/
noncomputable def denote (env : PolyEnv F) : Expression F → F[X]
  | .constant c  => C c
  | .selector _  => 0
  | .fixed q     => (env.fixed q.columnIndex).comp (C (env.ω ^ q.rotation.int) * X)
  | .advice q    => (env.advice q.columnIndex).comp (C (env.ω ^ q.rotation.int) * X)
  | .instance q  => (env.inst q.columnIndex).comp (C (env.ω ^ q.rotation.int) * X)
  | .challenge c => C (env.challenges c.index)
  | .negated a   => - denote env a
  | .sum a b     => denote env a + denote env b
  | .product a b => denote env a * denote env b
  | .scaled a s  => denote env a * C s

/-- **The verifier evaluates the denotation.** If the evaluation arrays hold, at each position of
    the key's query tables, the value of that column's polynomial at the rotated point, then the
    Reference evaluation of a readable expression does not fault and returns `(denote env e)(x)`.
    The conclusion is an equation with `.ok _`, so the statement is not vacuous on faults.
    Proof: induction on `e`; `eval_comp`, `eval_mul`, `eval_C`, `eval_X`, `eval_add`, `eval_neg`;
    `namesQuery` turns `q.index` into `(q.columnIndex, q.rotation)`. -/
theorem evaluate_verifierCallbacks_eq (env : PolyEnv F) (cs : ConstraintSystem F) (x : F)
    (adviceEvals fixedEvals instanceEvals challenges : Array F)
    (hfix : ∀ i (h : i < cs.fixedQueries.size), fixedEvals[i]? =
      some ((env.fixed cs.fixedQueries[i].1.index).eval (env.ω ^ cs.fixedQueries[i].2.int * x)))
    (hadv : ∀ i (h : i < cs.adviceQueries.size), adviceEvals[i]? =
      some ((env.advice cs.adviceQueries[i].1.index).eval (env.ω ^ cs.adviceQueries[i].2.int * x)))
    (hins : ∀ i (h : i < cs.instanceQueries.size), instanceEvals[i]? =
      some ((env.inst cs.instanceQueries[i].1.index).eval (env.ω ^ cs.instanceQueries[i].2.int * x)))
    (hch : ∀ i, i < cs.numChallenges → challenges[i]? = some (env.challenges i))
    (e : Expression F) (hread : e.readable cs = true) :
    Expression.evaluate
        (Expression.verifierCallbacks adviceEvals fixedEvals instanceEvals challenges) e
      = .ok ((denote env e).eval x) := by
  sorry

/-- **Degree of the denotation.** With every column polynomial of degree at most `D`, an
    expression of degree `δ` (`Expression.degree`) denotes a polynomial of degree at most `δ * D`.
    Proof: induction; `natDegree_comp_le` with `natDegree (C a * X) ≤ 1` (`natDegree_C_mul_le`,
    `natDegree_X_le`); `natDegree_add_le`; `natDegree_mul_le`; `natDegree_neg`;
    `natDegree_mul_C_le`; `natDegree_C`. -/
theorem natDegree_denote_le (env : PolyEnv F) (D : ℕ)
    (hf : ∀ c, (env.fixed c).natDegree ≤ D) (ha : ∀ c, (env.advice c).natDegree ≤ D)
    (hi : ∀ c, (env.inst c).natDegree ≤ D) (e : Expression F) :
    (denote env e).natDegree ≤ e.degree * D := by
  sorry
```

### 7.2 Gates: the circuit's predicate, the verifier's identity, and the link

```lean
/-- **The gates hold on every row.** Each gate polynomial of the circuit vanishes on the whole
    row domain `H` (blinding rows included: the protocol has no active-row factor on gates). -/
def GatesSatisfied (env : PolyEnv F) (cs : ConstraintSystem F) (H : Finset F) : Prop :=
  ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, Polynomial.ZeroOn H (denote env P)

/-- **The environment in which the verifier evaluates.** The polynomial of every fixed column
    that holds a simple selector is replaced by the constant `1`: this is the back-fill of
    `Verifier.readFixedEvals` (verifier.rs:395-412). -/
noncomputable def PolyEnv.eraseSimple (env : PolyEnv F) (cs : ConstraintSystem F) : PolyEnv F :=
  { env with fixed := fun c => if cs.hasSimpleSelectorCol c then 1 else env.fixed c }

/-- **The identity that the verifier enforces for the polynomial `P` of the gate `g`**: the
    polynomial of the gate's first simple selector (or `1`), times `P` read with every simple
    selector equal to `1`. This, and not `denote env P`, is what the quotient check proves. -/
noncomputable def gateIdentity (env : PolyEnv F) (cs : ConstraintSystem F) (g : Gate F)
    (P : Expression F) : F[X] :=
  (match Midfall.Spec.firstSimple g with
    | some s => env.fixed s.index
    | none   => 1) * denote (env.eraseSimple cs) P

/-- **The verifier's gate identities vanish on every row.** -/
def GateIdentitiesVanish (env : PolyEnv F) (cs : ConstraintSystem F) (H : Finset F) : Prop :=
  ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, Polynomial.ZeroOn H (gateIdentity env cs g P)

/-- **No query of a simple-selector column.** -/
def noSimple (cs : ConstraintSystem F) : Expression F → Bool
  | .fixed q => !cs.hasSimpleSelectorCol q.columnIndex
  | .negated a | .scaled a _ => noSimple cs a
  | .sum a b | .product a b => noSimple cs a && noSimple cs b
  | _ => true

/-- **`P` is a multiple of the selector in column `s`**: homogeneous of degree one in the query
    of column `s` at rotation 0, with no other query of a simple-selector column. A syntactic,
    decidable condition; it is what the Rust operators produce (circuit.rs:1336-1427) but not what
    the `Expression` type forces. -/
def linearIn (cs : ConstraintSystem F) (s : Nat) : Expression F → Bool
  | .fixed q => q.columnIndex == s && q.rotation.int == 0
  | .negated a | .scaled a _ => linearIn cs s a
  | .sum a b => linearIn cs s a && linearIn cs s b
  | .product a b => (linearIn cs s a && noSimple cs b) || (noSimple cs a && linearIn cs s b)
  | _ => false

/-- **The gates are multiples of their selectors.** A gate with a simple selector has every
    polynomial linear in it; a gate without one queries no simple-selector column. To be a
    conjunct of `KeyOf circuit vk` (or of a well-formedness predicate that `KeyOf` implies).
    Decidable. Not implied by the present `QuotientReadable` or `VerifyingKey.WellFormed`. -/
def SelectorsLinear (cs : ConstraintSystem F) : Prop :=
  ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList,
    match Midfall.Spec.firstSimple g with
    | some s => linearIn cs s.index P = true ∧ cs.hasSimpleSelectorCol s.index = true
    | none   => noSimple cs P = true

/-- **Under selector linearity the verifier's identity is the gate polynomial.**
    Proof: induction on `P` for `linearIn` (`comp` with `C (ω ^ 0) * X = X`; `mul_assoc`,
    `mul_left_comm`, `mul_add`), and `denote (env.eraseSimple cs) P = denote env P` for
    `noSimple`. -/
theorem gateIdentity_eq_denote (env : PolyEnv F) (cs : ConstraintSystem F)
    (hlin : SelectorsLinear cs) :
    ∀ g ∈ cs.gates.toList, ∀ P ∈ g.polys.toList, gateIdentity env cs g P = denote env P := by
  sorry

/-- **Corollary: the two gate predicates agree on a key with linear selectors.** Both directions:
    the forward one is soundness, the backward one verifier-side completeness. -/
theorem gateIdentitiesVanish_iff (env : PolyEnv F) (cs : ConstraintSystem F) (H : Finset F)
    (hlin : SelectorsLinear cs) :
    GateIdentitiesVanish env cs H ↔ GatesSatisfied env cs H := by
  sorry
```

Also needed in the same well-formedness predicate (same reason, other blocks): `noSimple cs e` for every expression of the lookups and trashcans (`Midfall.Spec.quotientPolys` minus the gates), and no simple-selector column among the permutation columns. Rust guarantees the first two by the asserts at `circuit.rs:2213–2217`, `:2254–2260`.

### 7.3 Trash

```lean
/-- **The trash relation**: on every row where the selector of a trashcan is `1`, each of its
    constraints is `0`. Rows where the selector is anything else are free. No booleanity of the
    selector is assumed. -/
def TrashSatisfied (env : PolyEnv F) (cs : ConstraintSystem F) (H : Finset F) : Prop :=
  ∀ τ ∈ cs.trashcans.toList, ∀ a ∈ H, (denote env τ.selector).eval a = 1 →
    ∀ c ∈ τ.constraintExpressions.toList, (denote env c).eval a = 0

/-- **The identity of a trashcan** for the challenge `r` and the trash polynomial `t`
    (trash.rs:82-87): `Σ_i r^(k-1-i) C_i - (1 - q) * t`. -/
noncomputable def trashIdentity (env : PolyEnv F) (τ : TrashArgument F) (r : F) (t : F[X]) : F[X] :=
  (∑ i : Fin τ.constraintExpressions.size,
      C (r ^ (τ.constraintExpressions.size - 1 - i.val)) * denote env τ.constraintExpressions[i])
    - (1 - denote env τ.selector) * t

/-- **Horner.** The fold of `Trash.expressions` is the sum with descending powers.
    Proof: `List.reverseRecOn` / `List.foldl_append`, `Fin.sum_univ_castSucc`, `pow_succ`. -/
theorem foldl_horner_eq_sum (r : F) (cs : List F) :
    cs.foldl (fun acc e => acc * r + e) 0
      = ∑ i : Fin cs.length, r ^ (cs.length - 1 - i.val) * cs.get i := by
  sorry

/-- **Row-wise meaning of the identity**: a trash value exists exactly when the selector is not
    `1` or the compressed constraint is `0`. Proof: `by_cases q = 1`; otherwise
    `t := comp / (1 - q)` and `field_simp` with `sub_ne_zero`. -/
theorem exists_trash_value_iff (q comp : F) :
    (∃ t : F, comp - (1 - q) * t = 0) ↔ (q = 1 → comp = 0) := by
  sorry

/-- **A nonzero vector is annihilated by the descending powers of at most `k - 1` elements.**
    Proof: `g := Polynomial.ofFn k (c ∘ Fin.rev)` is nonzero (`ofFn_coeff_eq_val_of_lt`), has
    `natDegree < k` (`ofFn_natDegree_lt`), and `g.eval r` is the sum (`ofFn_eq_sum_monomial`,
    `eval_finsetSum`, `eval_monomial`, reindexing by `Fin.revPerm`); conclude with
    `Polynomial.card_le_degree_of_subset_roots` and `Polynomial.mem_roots`. -/
theorem card_filter_sum_pow_rev_eq_zero_le {k : ℕ} (c : Fin k → F) (hc : c ≠ 0) (Ch : Finset F) :
    (Ch.filter fun r => ∑ i : Fin k, r ^ (k - 1 - i.val) * c i = 0).card ≤ k - 1 := by
  sorry

/-- **Trash soundness (Lemma T).** If on some row the selector is `1` and a constraint is not
    `0`, then at most `k - 1` challenges admit a trash polynomial that makes the identity vanish
    on the domain. `t` is quantified after `r`: the adversary may choose it knowing `r`.
    Proof: evaluate the identity at the bad row, where `(1 - q) * t` vanishes; apply
    `card_filter_sum_pow_rev_eq_zero_le` to `c i := (denote env C_i).eval a`. -/
theorem card_bad_trash_challenge_le (env : PolyEnv F) (τ : TrashArgument F) (H : Finset F)
    (hbad : ∃ a ∈ H, (denote env τ.selector).eval a = 1 ∧
      ∃ c ∈ τ.constraintExpressions.toList, (denote env c).eval a ≠ 0)
    (Ch : Finset F) :
    (Ch.filter fun r => ∃ t : F[X], Polynomial.ZeroOn H (trashIdentity env τ r t)).card
      ≤ τ.constraintExpressions.size - 1 := by
  sorry

/-- **Trash completeness (Lemma T′).** If the relation holds on the rows of `H`, then for every
    challenge there is a trash polynomial of degree below `|H|` for which the identity vanishes
    on `H`. Proof: `Lagrange.interpolate H id` of the row values `comp a / (1 - q a)` (and `0`
    where `q a = 1`); `Lagrange.eval_interpolate_at_node`, `Lagrange.degree_interpolate_lt`. -/
theorem exists_trash_poly (env : PolyEnv F) (τ : TrashArgument F) (H : Finset F)
    (hsat : ∀ a ∈ H, (denote env τ.selector).eval a = 1 →
      ∀ c ∈ τ.constraintExpressions.toList, (denote env c).eval a = 0) (r : F) :
    ∃ t : F[X], t.degree < H.card ∧ Polynomial.ZeroOn H (trashIdentity env τ r t) := by
  sorry
```

(`sorry` above and below marks a **proposed statement whose proof is not written**; the docstring carries the proof sketch. Under the project's policy none of them may be used until proved.)

### 7.4 Combination with powers of `y`

```lean
/-- **The combination of the identities**: identity `j` of `m` gets `y ^ (m - 1 - j)`
    (linearization/verifier.rs:73-78: reverse walk, running power from `1`). -/
noncomputable def combine {m : ℕ} (I : Fin m → F[X]) (y : F) : F[X] :=
  ∑ j : Fin m, C (y ^ (m - 1 - j.val)) * I j

/-- **Lemma Y (soundness).** If some identity does not vanish on `H`, at most `m - 1` values of
    `y` make the combination vanish on `H`. Proof: take a row `a ∈ H` and `j₀` with
    `(I j₀).eval a ≠ 0`; a bad `y` satisfies `∑ j, y ^ (m - 1 - j) * (I j).eval a = 0`
    (`eval_finsetSum`, `eval_mul`, `eval_C`); apply `card_filter_sum_pow_rev_eq_zero_le` with
    `c j := (I j).eval a`, and `Finset.card_le_card` for the inclusion of the filters. -/
theorem card_bad_y_le {m : ℕ} (H : Finset F) (I : Fin m → F[X])
    (hbad : ∃ j, ¬ Polynomial.ZeroOn H (I j)) (Ch : Finset F) :
    (Ch.filter fun y => Polynomial.ZeroOn H (combine I y)).card ≤ m - 1 := by
  sorry

/-- **Lemma Y (completeness).** If every identity vanishes on `H`, so does the combination, for
    every `y`. Proof: `eval_finsetSum`, `Finset.sum_eq_zero`. -/
theorem zeroOn_combine {m : ℕ} (H : Finset F) (I : Fin m → F[X])
    (h : ∀ j, Polynomial.ZeroOn H (I j)) (y : F) : Polynomial.ZeroOn H (combine I y) := by
  sorry
```

### 7.5 Quotient and evaluation at `x`

```lean
variable {n : ℕ}

/-- **Vanishing on the rows is divisibility by `X ^ n - 1`.**
    Proof: `Polynomial.zeroOn_iff_nodal_dvd` (ArkLib) and `Plonk.Quotient.nodal_eq` (ArkLib). -/
theorem zeroOn_points_iff_dvd (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (f : F[X]) :
    Polynomial.ZeroOn (Plonk.Batch.points ω hω) f ↔ (X ^ n - 1 : F[X]) ∣ f := by
  rw [Polynomial.zeroOn_iff_nodal_dvd, Plonk.Quotient.nodal_eq ω hω hn]

/-- **The quotient from its limbs**: limb `i` is shifted by `X ^ (i * (n - 1))`
    (prover.rs:98; verifier.rs:326 `splitting_factor = x^(n-1)`). -/
noncomputable def recombine (n : ℕ) {ℓ : ℕ} (h : Fin ℓ → F[X]) : F[X] :=
  ∑ i : Fin ℓ, X ^ (i.val * (n - 1)) * h i

/-- Proof: `eval_finsetSum`, `eval_mul`, `eval_pow`, `eval_X`, `pow_mul'`. -/
theorem eval_recombine {ℓ : ℕ} (h : Fin ℓ → F[X]) (x : F) :
    (recombine n h).eval x = ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x := by
  sorry

/-- **Lemma X (soundness).** If the numerator `N` does not vanish on the rows, then for any limbs
    (chosen by the adversary before `x`) the number of points where the quotient equation holds
    is at most the degree of the residual. No exclusion of `x ∈ H` is needed for this statement.
    Proof: the residual is nonzero (`Polynomial.sub_mul_nodal_ne_zero`, ArkLib, after
    `Plonk.Quotient.nodal_eq`); the filter is inside its roots (`Polynomial.mem_roots`,
    `eval_sub`, `eval_mul`, `eval_recombine`); `Polynomial.card_le_degree_of_subset_roots`. -/
theorem card_bad_x_le (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (N : F[X])
    (hN : ¬ Polynomial.ZeroOn (Plonk.Batch.points ω hω) N) {ℓ : ℕ} (h : Fin ℓ → F[X])
    (Ch : Finset F) :
    (Ch.filter fun x =>
        N.eval x = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x).card
      ≤ (N - (X ^ n - 1) * recombine n h).natDegree := by
  sorry

/-- **Degree of the residual.** Proof: `natDegree_sub_le`, `natDegree_mul_le`,
    `natDegree_X_pow_sub_C`, `natDegree_sum_le` (or induction on `ℓ`), `natDegree_X_pow`. -/
theorem natDegree_residual_le {ℓ D Δ : ℕ} (N : F[X]) (h : Fin ℓ → F[X])
    (hN : N.natDegree ≤ Δ) (hh : ∀ i, (h i).natDegree ≤ D)
    (hΔ : n + (ℓ - 1) * (n - 1) + D ≤ Δ) :
    (N - (X ^ n - 1) * recombine n h).natDegree ≤ Δ := by
  sorry

/-- **Lemma X (completeness).** If the limbs recombine to the quotient, the equation holds at
    every point. Proof: `congrArg (eval x)`, `eval_mul`, `eval_sub`, `eval_pow`, `eval_X`,
    `eval_one`, `eval_recombine`. -/
theorem quotient_eq_at {ℓ : ℕ} (N : F[X]) (h : Fin ℓ → F[X])
    (hq : N = (X ^ n - 1) * recombine n h) (x : F) :
    N.eval x = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x := by
  sorry

/-- **Existence of the quotient.** Proof: `zeroOn_points_iff_dvd`. Its degree:
    `Polynomial.ZeroOn.existsUnique_quotient` (ArkLib). Cutting it into limbs of `n - 1`
    coefficients is a separate, routine lemma (not stated here). -/
theorem exists_quotient (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n) (N : F[X])
    (hN : Polynomial.ZeroOn (Plonk.Batch.points ω hω) N) :
    ∃ q : F[X], N = (X ^ n - 1) * q := by
  sorry
```

### 7.6 Linearisation

```lean
/-- **Lemma L: the linearisation query is the quotient equation.** `e j` is the partially
    evaluated identity `j`, `tag j` its selector bucket, `qs s` the value at `x` of the selector
    polynomial `s`, `hx i` the value at `x` of limb `i`. The left side is "the linear commitment
    `Σ (1 - x^n)(x^(n-1))^i [h_i] + Σ_s c_s [q_s]` opens at `x` to `-Σ_{untagged} y^… e_j`"
    (linearization/verifier.rs:63-94). Proof: `Finset.sum_comm`/`Finset.sum_filter` to regroup
    by bucket, `Finset.mul_sum`, then `linear_combination`. -/
theorem linearization_iff {ι : Type} [DecidableEq ι] {m ℓ : ℕ} (n : ℕ) (x y : F)
    (e : Fin m → F) (tag : Fin m → Option ι) (sels : Finset ι)
    (htag : ∀ j s, tag j = some s → s ∈ sels) (qs : ι → F) (hx : Fin ℓ → F) :
    (∑ i : Fin ℓ, (1 - x ^ n) * (x ^ (n - 1)) ^ i.val * hx i)
        + ∑ s ∈ sels, (∑ j ∈ Finset.univ.filter (fun j => tag j = some s),
              y ^ (m - 1 - j.val) * e j) * qs s
      = - ∑ j ∈ Finset.univ.filter (fun j => tag j = none), y ^ (m - 1 - j.val) * e j
    ↔
    ∑ j : Fin m, y ^ (m - 1 - j.val) * (match tag j with | some s => qs s * e j | none => e j)
      = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * hx i := by
  sorry
```

Two further statements tie this lemma to the executable; I give their shape only, because they depend on definitions owned by other reports:

- **Refinement of `computeLinearizationCommitment`** (`Linearization.lean:88–133`). If every tag is below `vk.fixedCommitments.size`, the function returns `.ok q` with `q.point = x`, `q.eval = −Σ_{tag j = none} y^{m−1−j}·e_j`, and the MSM value of `q.commitment` (a `CommitmentReference.linear`, `Query.lean:127–131`, semantics through `asTerms`, `Query.lean:152`) equals `Σ_i ((1 − xn)·sf^i) • limbs[i] + Σ_j [tag j = some c] (y^{m−1−j}·e_j) • vk.fixedCommitments[c]`. The conclusion must be an equation with `.ok _`.
- **Interface required from the opening layer.** The multi-open soundness lemma must be stated for *linear* commitment references: with a polynomial bound to each base commitment (transcript commitments by the extractor, key commitments by `KeyOf`), an accepted query `(.linear points scalars _, z, v)` gives `(Σ_k scalars_k · f_{points_k})(z) = v`. In the AGM the representation of a group element is supplied by the adversary and is not a function of the element, so the bound polynomial of a linear reference should be *defined* by linear extension over the base commitments, not looked up from the resulting point.

### 7.7 The deterministic core of this layer

```lean
/-- **Acceptance without bad challenges gives the relation.** `I` lists the identities in the
    verifier's order (Section 3.1), with the gate identities in the verifier's form and the trash
    identities for the committed trash polynomials. If `y` is not bad for `I` and `x` is not a
    root of the residual, the quotient equation at `x` forces every identity to vanish on the
    rows. With `card_bad_trash_challenge_le` this also gives `TrashSatisfied`, and with
    `gateIdentitiesVanish_iff` it gives `GatesSatisfied`.
    Proof: contrapositive of the definitions of the two bad sets. -/
theorem identities_vanish_of_check {m ℓ : ℕ} (ω : F) (hω : IsPrimitiveRoot ω n) (hn : 0 < n)
    (I : Fin m → F[X]) (h : Fin ℓ → F[X]) (y x : F)
    (hy : (∃ j, ¬ Polynomial.ZeroOn (Plonk.Batch.points ω hω) (I j)) →
            ¬ Polynomial.ZeroOn (Plonk.Batch.points ω hω) (combine I y))
    (hx : (combine I y - (X ^ n - 1) * recombine n h) ≠ 0 →
            (combine I y - (X ^ n - 1) * recombine n h).eval x ≠ 0)
    (hcheck : (combine I y).eval x
        = (x ^ n - 1) * ∑ i : Fin ℓ, (x ^ (n - 1)) ^ i.val * (h i).eval x) :
    ∀ j, Polynomial.ZeroOn (Plonk.Batch.points ω hω) (I j) := by
  sorry
```

The hypotheses `hy` and `hx` say "the challenge is not in the bad set"; `card_bad_y_le` and `card_bad_x_le` bound the sets. This shape (a state predicate per round plus a per-round bound) is the one ArkLib's `rbrKnowledgeSoundness` consumes.

### 7.8 Non-vacuity checks to include with the statements

- `GatesSatisfied`, `GateIdentitiesVanish`, `TrashSatisfied` are `∀` over lists and are trivially true for an empty list. That is the correct meaning, but the plan should carry, for each predicate, one `example` of a concrete constraint system and environment where it is **false** and one where it is true.
- `card_bad_y_le` with `m = 0` and `card_bad_trash_challenge_le` with no constraint have unsatisfiable `hbad` (natural subtraction `m − 1 = 0` is then harmless). An `example` with `m = 2` where the bound `1` is attained (`I_0 = 1`, `I_1 = −y₀`) shows the bound is tight and the hypotheses satisfiable.
- `evaluate_verifierCallbacks_eq` and the refinement of `computeLinearizationCommitment` conclude `= .ok _`; a version of the shape "if it returns `.ok v` then …" would be vacuous on a faulting verifier and must be avoided or paired with a no-fault lemma.
- `Polynomial.ZeroOn ∅ f` is true for every `f`; `Plonk.Batch.points ω hω` has `n` elements (`Plonk.Quotient.points_card`), and the statements need `0 < n`.
- `natDegree 0 = 0`: `card_bad_x_le` is stated with `hN`, which makes the residual nonzero, so the degree convention cannot hide a zero residual.
- `denote` maps a virtual selector to `0`; every use must carry `readable`, otherwise a gate `selector s * g` would be "satisfied" for free.

### 7.9 What ArkLib offers for these steps, and the fit

| step | ArkLib component | file | fit |
|---|---|---|---|
| vanishing ⟺ quotient | `Polynomial.ZeroOn`, `zeroOn_iff_nodal_dvd`, `ZeroOn.existsUnique_quotient`, `sub_mul_nodal_ne_zero`, `natDegree_sub_mul_nodal_le` | `L/ArkLib/ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:34–92` | direct reuse |
| evaluation at `x` (probability) | `Polynomial.prob_eval_eq_mul_nodal_le` (`≤ d/|F|`, `x` uniform over `F`) | same file `:97` | reuse if the challenge is modelled uniform over `F` |
| evaluation at `x` (protocol) | `QuotientZeroTest.oracleVerifier_rbrKnowledgeSoundnessWith`, `…_perfectCompleteness` | `L/ArkLib/ArkLib/ProofSystem/Component/QuotientZeroTest.lean` | pattern only: its quotient is **one** degree-bounded oracle queried directly; here there are `ℓ` limbs, an unopened quotient, and the check sits inside a linear KZG query |
| row domain | `Plonk.Batch.points`, `Plonk.Quotient.nodal_eq`, `points_card`, `eval_nodal` | `L/ArkLib/ArkLib/ProofSystem/Plonk/Batch/Data.lean:26`, `…/Plonk/Quotient/Data.lean` | direct reuse |
| `y`-combination (probability) | `prob_dotProduct_powerBatchGenerator_eq_zero_le` (`≤ (k−1)/|F|`), `isZeroEvadingGenerator_powerBatchGenerator` | `L/ArkLib/ArkLib/Data/CodingTheory/ProximityGenerator/ZeroEvading.lean:43`, `:83` | reuse after reindexing: ArkLib uses **ascending** powers `α^i`, the verifier descending |
| `y`-combination (protocol) | `GeneratorBatch.oracleVerifier_rbrKnowledgeSoundnessWith` | `L/ArkLib/ArkLib/ProofSystem/Component/GeneratorBatch.lean:225` | pattern; arity `k` generic, degree-bounded `CPolynomial` oracles |
| single-variable root bound | `Probability.prob_polynomial_eval_eq_le`, `prob_schwartz_zippel_single_variable` | `L/ArkLib/ArkLib/Data/Probability/Instances.lean:46`, `:31` | reuse |
| ArkLib's own Plonk | `Plonk.Quotient.oracleVerifier_rbrKnowledgeSoundnessWith` (error `4(n−1)/|F|`), `Plonk.Batch` (3 fixed families) | `L/ArkLib/ArkLib/ProofSystem/Plonk/Quotient/Reduction.lean:182`, `…/Batch/Reduction.lean` | vanilla Plonk with fixed shape; not this protocol |

A textual search finds no `sorry` in these files (the only matches are the word "sorryAx-free" in two doc comments). Whether their full proof closure is free of `sorryAx` can only be established with `#print axioms`, which I could not run.

All ArkLib probability statements sample the challenge with `$ᵗ F` (uniform over the whole field, `SampleableType F`). If the model keeps the hash-to-field reduction (Section 6.0), use the counting lemmas of 7.3–7.5 and a point-mass bound instead.

### 7.10 Library names verified by `grep` in L

Mathlib (`L/mathlib/Mathlib/…`):

| name | file:line |
|---|---|
| `Polynomial.card_roots'` | `Algebra/Polynomial/Roots.lean:77` |
| `Polynomial.card_roots` | `Algebra/Polynomial/Roots.lean:71` |
| `Polynomial.card_le_degree_of_subset_roots` | `Algebra/Polynomial/Roots.lean:149` |
| `Polynomial.mem_roots`, `mem_roots'` | `Algebra/Polynomial/Roots.lean:107`, `:103` |
| `Polynomial.nthRootsFinset`, `mem_nthRootsFinset`, `mem_nthRoots` | `Algebra/Polynomial/Roots.lean:417`, `:427`, `:381` |
| `Polynomial.prod_multiset_X_sub_C_dvd`, `Multiset.prod_X_sub_C_dvd_iff_le_roots` | `Algebra/Polynomial/Roots.lean:834`, `:845` |
| `Polynomial.X_pow_sub_one_eq_prod` (needs `IsPrimitiveRoot ζ n`, `0 < n`) | `RingTheory/Polynomial/Cyclotomic/Basic.lean:118` |
| `IsPrimitiveRoot.card_nthRootsFinset`, `card_nthRoots_one`, `nthRoots_one_nodup`, `pow_eq_one_iff_dvd`, `pow_inj`, `eq_pow_of_pow_eq_one`, `mem_nthRootsFinset` | `RingTheory/RootsOfUnity/PrimitiveRoots.lean:695`, `:672`, `:690`, `:122`, `:138`, `:572`, `:425` |
| `Polynomial.X_pow_sub_one_separable_iff` | `FieldTheory/Separable.lean:432` |
| `Lagrange.nodal_subgroup_eq_X_pow_card_sub_one` | `LinearAlgebra/Lagrange.lean:605` |
| `Lagrange.nodal_eq`, `eval_nodal`, `eval_nodal_at_node`, `nodal_monic`, `natDegree_nodal`, `degree_nodal` | `LinearAlgebra/Lagrange.lean:540`, `:565`, `:568`, `:562`, `:548`, `:559` |
| `Lagrange.interpolate`, `eval_interpolate_at_node`, `degree_interpolate_lt` | `LinearAlgebra/Lagrange.lean:298`, `:318`, `:335` |
| `Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero`, `eq_of_degree_sub_lt_of_eval_finset_eq` | `LinearAlgebra/Lagrange.lean:47`, `:57` |
| `Polynomial.dvd_iff_isRoot`, `mul_divByMonic_eq_iff_isRoot`, `modByMonic_eq_zero_iff_dvd`, `natDegree_divByMonic`, `mul_divByMonic_cancel_left` | `Algebra/Polynomial/Div.lean:627`, `:620`, `:404`, `:337`, `:453` |
| `Polynomial.pairwise_coprime_X_sub_C`, `isCoprime_X_sub_C_of_isUnit_sub` | `Algebra/Polynomial/RingDivision.lean:302`, `:293` |
| `Finset.prod_dvd_of_coprime` | `RingTheory/Coprime/Lemmas.lean:101` |
| `Polynomial.eval_C`, `eval_X`, `eval_monomial`, `eval_zero`, `eval_add`, `eval_one`, `eval_C_mul`, `eval_mul_X_pow`, `eval_finsetSum`, `eval_mul`, `evalRingHom`, `eval_pow`, `eval_comp`, `eval_prod`, `eval_neg`, `eval_sub`, `IsRoot.def`, `eval_eq_zero_of_dvd_of_eval_eq_zero` | `Algebra/Polynomial/Eval/Defs.lean:282`, `:294`, `:298`, `:302`, `:306`, `:310`, `:314`, `:327`, `:347`, `:609`, `:613`, `:621`, `:625`, `:670`, `:757`, `:761`, `:359`, `:694` |
| `Polynomial.natDegree_C`, `natDegree_one`, `natDegree_C_mul_X`, `natDegree_X_le`, `natDegree_neg`, `natDegree_add_le`, `natDegree_add_le_of_degree_le`, `natDegree_C_mul_X_pow_le`, `natDegree_mul_le`, `natDegree_mul_le_of_le`, `natDegree_pow_le`, `natDegree_X_pow`, `natDegree_sub_le`, `natDegree_sub_le_of_le` | `Algebra/Polynomial/Degree/Defs.lean:168`, `:175`, `:217`, `:246`, `:284`, `:340`, `:343`, `:367`, `:466`, `:472`, `:476`, `:514`, `:530`, `:533` |
| `Polynomial.natDegree_comp_le`, `natDegree_C_mul_le`, `natDegree_mul_C_le`, `natDegree_comp` | `Algebra/Polynomial/Degree/Lemmas.lean:33`, `:88`, `:91`, `:372` |
| `Polynomial.natDegree_X_pow_sub_C`, `X_pow_sub_C_ne_zero`, `natDegree_X_pow_le`, `natDegree_sub_C`, `natDegree_smul_le` | `Algebra/Polynomial/Degree/Operations.lean:770`, `:804`, `:530`, `:553`, `:465` |
| `Polynomial.monic_X_pow_sub_C` | `Algebra/Polynomial/Monic.lean:440` |
| `Polynomial.natDegree_sum_le`, `natDegree_prod_le` | `Algebra/Polynomial/BigOperators.lean:61`, `:137` |
| `Polynomial.coeff_C_mul_X_pow`, `coeff_sum` | `Algebra/Polynomial/Coeff.lean:132`, `:92` |
| `Polynomial.ofFn`, `ofFn_coeff_eq_val_of_lt`, `ofFn_natDegree_lt`, `ofFn_degree_lt`, `ofFn_eq_sum_monomial` | `Algebra/Polynomial/OfFn.lean:46`, `:63`, `:74`, `:79`, `:86` |
| `Fin.revPerm`, `Fin.rev_involutive` | `Data/Fin/Rev.lean:40`, `:35` |
| `Fin.prod_univ_castSucc` (additive form by `to_additive`) | `Algebra/BigOperators/Fin.lean:84` |
| `Finset.card_filter_le`, `Finset.card_le_card` | `Data/Finset/Card.lean:278`, `:66` |
| `MvPolynomial.schwartz_zippel_sup_sum`, `schwartz_zippel_sum_degreeOf`, `schwartz_zippel_totalDegree` | `Algebra/MvPolynomial/SchwartzZippel.lean:72`, `:179`, `:192` |

Core: `Fin.val_rev : (rev i).val = n - (i + 1)` (`Init/Data/Fin/Lemmas.lean:267` of the v4.36.0 toolchain).

CompPoly: `Polynomial.prod_X_sub_C_dvd`, `Polynomial.card_eval_zero_le_natDegree` (`L/CompPoly/CompPoly/ToMathlib/Polynomial/Roots.lean:27`, `:38`).

**Searched and not found** under these names (use another route): `Polynomial.natDegree_sum_le_of_forall_le`, `Polynomial.finset_sum_coeff`, `Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero`, `Fin.sum_univ_eq_sum_range` (my search covered `Algebra/Polynomial`, `Algebra/BigOperators`, `LinearAlgebra/Lagrange.lean`, `Data/Fin`, `Data/Finset/Card.lean`; they may exist elsewhere or under other names). There is no ready-made Mathlib lemma "`ZeroOn (nthRootsFinset n 1) f ↔ X^n − 1 ∣ f`"; the route is `X_pow_sub_one_eq_prod` + `prod_X_sub_C_dvd`, or simply ArkLib's `zeroOn_iff_nodal_dvd` + `Plonk.Quotient.nodal_eq` as in 7.5.

---

## 8. Hazards

Each entry: what, where, effect (S = soundness, C = verifier-side completeness, M = meaning of the statement), and the hypothesis that removes it.

### H1 — Simple selectors are assumed linear, and nothing checks it (S/M, the main one)

- **What.** The verifier evaluates every query of a simple-selector column as `1` and multiplies **all** polynomials of a gate by the commitment of the gate's *first* simple queried selector (Section 1.5). The identity enforced is `S_g·P̃`, not `⟦P⟧`.
- **Where.** `Verifier.lean:359–365`, `:737–751`; `mod.rs:543–547`; `verifier.rs:395–412`.
- **Not checked at the pin.** `create_gate` (`circuit.rs:2124–2156`) has one assert only (non-empty constraint list). A `grep` of `circuit.rs` for the upstream check ("multiples of", "same simple selector") finds nothing. Upstream added the check later (PR #547) and then removed the linearisation (PR #566), see 4.4.
- **Cases where `S_g·P̃ ≠ ⟦P⟧`:**
  - (a) one gate, polynomials `[s1·A, s2·B]` with two simple selectors: reachable through the public API (each polynomial passes the operator checks). The verifier enforces `q_{s1}·A` and `q_{s1}·B`; `B` is unconstrained on rows where only `s2` is on.
  - (b) one gate, polynomials `[s·A, B]`: the verifier enforces `q_s·B` instead of `B`.
  - (c) hand-built `sum (product s A) B`: `P̃ = A + B`, enforced `q_s·(A + B)`.
  - (d) hand-built `product (product s1 A) s2`: enforced `q_{s1}·A`.
  - (e) a simple-selector column queried at a non-zero rotation, or inside a lookup, a trashcan or the permutation: read as `1`.
- **Effect.** For (a), (b) the honest prover computes the quotient from the true polynomials (`evaluation.rs`), so honest proofs should be rejected (my inference from the code, not run). A cheating prover can instead satisfy the verifier's identities. So relative to the circuit as written this is a soundness gap for such keys; relative to the identities `S_g·P̃` there is no gap.
- **Removal.** Make `SelectorsLinear` (7.2) part of `KeyOf circuit vk` / of the well-formedness that `KeyOf` implies, and state soundness through `gateIdentitiesVanish_iff`. Neither `QuotientReadable` (`Spec/Quotient.lean:116–128`: `readable`, `selectors`, `buckets`) nor `VerifyingKey.WellFormed` contains it today. The alternative is to *define* the circuit's gate semantics as `S_g·P̃`; this is honest but surprising to a reader.

### H2 — The verifier reads by query position, the expression also names a column and rotation (M)

`fixedEvals[q.index]` etc. (`Circuit.lean:1729–1755`), while `q.columnIndex`, `q.rotation` are ignored; `q.index = none` is a panic (`mod.rs:533–535`). Removal: `Expression.readable` for every polynomial of `quotientPolys` (`Spec/Quotient.lean:77–95`), already in `QuotientReadable.readable`.

### H3 — `x` in the domain (S and C)

- `lIRange` (`Domain.lean:256–263`): `batchInvert` leaves a zero at zero, so if `x = ω^r` for a requested rotation `r` the entry is `0` instead of `l_r(x) = 1` (doc comment at `Domain.lean:251–255`). The Lagrange values and the public-instance evaluations are then wrong. Also `1 − x^n = 0` removes the limb commitments from `L`.
- Neither Rust nor the Reference rejects `x^n = 1`. Existing event: `EvalChallengeInDomain` (`Spec/Exclusions.lean:746–753`).
- Soundness: count `x ∈ H` as bad: `+ n·ρ_x` (it could be refined to the requested rotations only: `bf + 2` plus the instance window). Completeness: hypothesis `x^n ≠ 1`.

### H4 — `y = 0`, `r = 0` (none)

Not special. `y = 0` keeps only the last identity, `r = 0` only the last constraint of each trashcan; both are among the at most `m − 1`, resp. `k − 1`, roots already counted.

### H5 — Zero or a wrong number of quotient pieces (C; S only through `Δ`)

`ℓ` comes from the key's domain (`Verifier.lean:890–892`). `ℓ = 0` gives the equation `N_y(x) = 0` (Lemma X with `h = 0` still holds). Too few limbs make honest proofs impossible; too many are harmless. Effect on soundness: only the value of `Δ` (5.3). Removal for completeness: `WellFormed.domainConsistent`, `chunkLenPositive`. The prover asserts at least 2 limbs (`prover.rs:120–132`).

### H6 — Wrong recorded degree `csDegree` (C; panics)

`csDegree` is a free field. It drives the permutation chunk length `csDegree − 2` (panic `permutation.rs:237` at 0; wrap of the `usize` subtraction below 2), the lookup chunking, and through the domain the limb count. The soundness lemmas use true degrees and are unaffected; the *shape* of the permutation and lookup identities changes with it (their reports). Removal: `WellFormed.csDegreeMatches`.

### H7 — Number of fixed evaluations read (C)

The verifier reads `numFixedColumns − numSimpleSelectors` scalars (`verifier.rs:398–401`, `Verifier.lean:737–751`); the prover writes one per fixed **query** on a non-simple column (`prover.rs:861–873`). The two counts agree only if the non-simple fixed queries are as many as the non-simple fixed columns (for instance each such column queried exactly once). A non-simple fixed column queried at two rotations, or never queried, breaks the alignment of the transcript for an honest prover (my reading; not run). On the verifier side, too few scalars make `fixedEvals[q.index]` or `Vec::insert` (`verifier.rs:410`) fault. `WellFormed.fixedSelectorBound`, `fixedQueriesBound`, `simpleSelectorQueriesBound` (`VerifyingKey.lean:195–204`) give no-fault bounds; they are inequalities, not the equality an honest transcript needs. Verifier-side completeness should state the proof layout it assumes.

### H8 — A challenge that is never squeezed (S/M)

`cs.phases` is `0 ..= max advice phase` (`Circuit.lean:1524–1526`). A challenge whose phase is larger is never squeezed and keeps the initial value of its slot (by my earlier reading of `parseTrace`/`scatterIndexed`, `Verifier.lean:133–135`, `:148–268`; not re-read for this report). A gate reading it would read a constant known in advance. Rust's `challenge_usable_after` asserts the phase exists (`circuit.rs:2423–2432`); a hand-built key can violate it. `WellFormed.challengePhaseTotal` (`VerifyingKey.lean:177`) fixes only the length, and `singlePhase` (`:163`) currently forbids challenges altogether. For the general multi-phase relation add: every challenge's phase is at most the largest advice phase.

### H9 — Shape of a trashcan (M; C for the honest prover)

- Selector not boolean: rows with `q ∉ {0,1}` are unconstrained (2.2). State `TrashSatisfied` with `q = 1`.
- Selector not a single fixed query: the verifier evaluates any expression; the prover has `unreachable!()` (`evaluation.rs:623–626`).
- Zero constraints: identity `(1 − q)·t = 0`, relation trivially true.
- Simple selector inside a trashcan: read as `1` (H1 (e)); Rust asserts it away (`circuit.rs:2254–2260`).
- The trash polynomial is committed without blinding (`trash/prover.rs:27–69`) and opened at `x`; a zero-knowledge matter, out of scope here.

### H10 — Gate without selector; empty gates (C)

A gate with no selector must hold on the blinding rows too (1.4). An additive-selector gate leaves a gate with zero polynomials in `cs.gates` (1.3); it contributes no identity, and its `queriedSelectors` is then irrelevant.

### H11 — LogUp inversion panic (C)

`f.invert().unwrap()` (`logup.rs:460`) faults on a zero denominator; event `LookupZeroDenominator` (`Spec/Exclusions.lean:711–719`). Belongs to the lookup report; listed because it is a fault inside `partiallyEvaluateIdentities`.

### H12 — Several proofs (M)

The per-proof vectors are zipped and truncate silently (`Verifier.lean:388–399`, `mod.rs:516–523`). The `verify` path uses one proof. State the theorems for one proof.

### H13 — Trace feature (none for the Reference)

`(xn - F::ONE).invert().unwrap()` at `verifier.rs:450` exists only under the trace feature and is not ported.

### H14 — The SRS length is not an input of the verifier (M)

`Δ` contains `D` (5.3). With `single-h-commitment` the SRS must be longer, so `Δ` and `ε_x` are larger. The theorem must quantify over `D` as a parameter of the game.

### H15 — Non-uniform challenges (M)

Section 6.0: with the Keccak transcript `ρ = 3/2^256`, not `1/p`. ArkLib's probability lemmas assume uniform sampling over the field.

### H16 — Pinned version against upstream (M)

The linearisation, `SelectorFlag`, the position of the trash challenge and `single-h-commitment` all changed or disappeared upstream after the pin (4.4, 2.4). The spec describes the pinned Reference; proofs about the linearisation will not carry over to a later port.

### H17 — Vacuity traps in the statements

See 7.8.

---

## 9. Most decision-relevant findings

1. **The quotient check is not a field equation.** It is one extra KZG opening of a *linear combination of commitments* (limbs scaled by `(1 − x^n)(x^{n−1})^i`, plus simple-selector commitments scaled by partially evaluated gate values) to a value the verifier computes. The vanishing argument's soundness therefore *depends on* the opening layer, which must be stated for `CommitmentReference.linear` with the bound polynomial defined by linear extension (7.6).
2. **The verifier's gate identity is `S_g·P̃`**, with `S_g` the gate's first simple selector and `P̃` the polynomial with all simple selectors set to 1. It equals the gate polynomial only under a selector-linearity condition that no existing predicate contains and that the pinned Rust does not check; upstream added the check later and then removed the linearisation. `KeyOf` needs the conjunct `SelectorsLinear` (H1).
3. **Trash relation:** constraints hold where the selector **equals 1**; everything else is free. Soundness error `max_τ (k_τ − 1)·ρ`. No upstream prose or proof exists beyond a doc comment; the proof here is derived from the code (Section 2).
4. **Errors for this layer** (per round): `ε_trash = max_τ(k_τ − 1)·ρ`, `ε_y = (m − 1)·ρ`, `ε_x = (Δ + n)·ρ` with `Δ = max(δ·D, n + (ℓ − 1)(n − 1) + D)`; the linearisation itself adds 0. `D` (SRS length) is a parameter of the game, not of `verify`.
5. **Gates and trash hold on all `n` rows**; only fixed columns keep them off the blinding rows.
6. **`x ∈ H`** must be a bad event (soundness) and a hypothesis (completeness): `lIRange` is wrong there and the verifier does not reject.
7. **Library fit:** ArkLib has the needed algebra (`Polynomial.ZeroOn`, `zeroOn_iff_nodal_dvd`, `prob_eval_eq_mul_nodal_le`, `Plonk.Quotient.nodal_eq`, the power-batch zero-evasion bound) with no textual `sorry`; its protocol components fit only as patterns (single quotient oracle, uniform challenges, ascending powers). All Mathlib names needed are listed in 7.10.

## 10. Not verified / limits of this report

- No Lean statement in Section 7 was compiled.
- Sorry-freedom of the ArkLib lemmas was checked textually only.
- The exact formulas of the permutation and LogUp identities are quoted for order only.
- H1's and H7's consequences for the *honest prover* are inferences from reading the code; nothing was executed.
- The Lean transcript's challenge sampling was not re-read; the Keccak figure comes from the Rust `sample_keccak_digest_be_mod_r`.
- The content of upstream PR #154's "Fix trash argument" commit could not be inspected. Upstream PR and CHANGELOG contents come from web fetches on 2026-12-24.
- H8's "initial value" of an unsqueezed challenge was read before, not re-checked here.

