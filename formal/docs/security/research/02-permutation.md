# 02 — The permutation (copy-constraint) argument of the Reference verifier

Status of this file: research report, written section by section. Paths are relative to
`W = /Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`
(commit 41295e8a) and `L = W/formal/.lake/packages`.

Notation used throughout

| symbol | meaning | where it comes from |
|---|---|---|
| `n = 2^k` | number of rows | `vk.domain.n`, `vk.domain.k` |
| `ω` | generator of the row domain `H = {ω^0..ω^(n-1)}` | `vk.domain.omega` |
| `b` | number of blinding rows | `vk.cs.blindingFactors` (Lean `Exec/Circuit.lean:1588-1608`, Rust `circuit.rs:2472-2513`) |
| `u = n - (b+1)` | index of the "last" row; rows `0..u-1` are the usable rows | Rust `keygen.rs:262` (`usable_rows: 0..n-(b+1)`), `keygen.rs:387` (`l_last[n-b-1] = 1`) |
| `d` | `vk.csDegree` | Rust `mod.rs:67`, `:233-240` |
| `ℓ = d - 2` | chunk length (columns per grand product) | Lean `Exec/Permutation.lean:382`, Rust `permutation.rs:202` |
| `m` | number of permutation columns, `cs.permutation.columns.size` | |
| `K = ⌈m/ℓ⌉` | number of grand-product polynomials ("sets") | Lean `Exec/Permutation.lean:192-198`, Rust `permutation/verifier.rs:41-47` |
| `p_j` | polynomial of the `j`-th permutation column (advice, fixed or instance) | |
| `s_j` | `j`-th sigma polynomial of the key | `vk.permutation.commitments[j]` |
| `z_a` | grand product of set `a`, `0 ≤ a < K` | proof |
| `δ` | `F::DELTA`; in Lean the parameter `delta` (`VerifierEnv.delta`) | `Exec/Native.lean:87-89` |
| `β, γ` | permutation challenges | Lean `Exec/Verifier.lean:238-239`, Rust `verifier.rs:167`, `:172` |
| `L_r(X)` | Lagrange basis polynomial of row `r` on `H` | |
| `N = m·u` | number of usable permutation cells | |

---

## 0. Decision-relevant findings (summary)

1. **Classical grand product, no LogUp.** The permutation argument of this fork is the halo2
   grand-product argument (chunked, with blinding rows). No logarithmic-derivative form occurs in
   `proofs/src/plonk/permutation.rs` or `permutation/{verifier,prover,keygen}.rs`. LogUp is the
   *lookup* argument only (`proofs/src/plonk/logup*`). The only thing the two share is the challenge
   `beta` (and the Lagrange triple `l_0, l_last, l_blind`). See §7.
2. **The soundness error is about twice Plonk's**, because of the `z^2 = z` end condition: a prover
   can also win when some *identity-side* factor `p_j(ω^r) + β δ^j ω^r + γ` is zero (then it sets
   the product to 0 from that row on and ends at 0). The bad set is the zero set of one explicit
   non-zero polynomial in `(β, γ)` of total degree `≤ 2N - 1`, `N = m·u`. See §4.
3. **ArkLib already has the algebraic core, sorry-free**:
   `L/ArkLib/ArkLib/Data/Polynomial/PermutationFingerprint.lean`
   (`PermutationFingerprint.fingerprint`, `.polynomial`, `polynomial_ne_zero`,
   `totalDegree_polynomial_le`, `prob_fingerprint_eq_zero_le`),
   `L/ArkLib/ArkLib/Data/Finset/CyclicProduct.lean` (`CyclicProduct.prefix_invariant`: the
   division-free telescoping), `L/ArkLib/ArkLib/Data/Polynomial/AffineFactorBadChallenge.lean`.
   ArkLib's own Plonk grand product (`ArkLib/ProofSystem/Plonk/GrandProduct/*`) is the *vanilla*
   3-wire cyclic argument (no blinding rows, no chunks, no `z^2 = z`), so its protocol-level
   theorems do not apply as they are; the three generic modules above do.
4. **The repository already has the "evaluations at x" closed form**:
   `perm_expressions` (`formal/Midfall/Proofs/Algebra/Stages/Quotient/PermRef.lean:158`) proves
   `Permutation.expressions = permVals (permArgOf …)`, and `Entry.lagrangeTriple_eq`
   (`formal/Midfall/Proofs/Algebra/Stages/Entry/Lagrange.lean:172`) gives the Lagrange triple in
   closed form. The new work is (a) the bridge "closed form = evaluation at `x` of the identity
   polynomials", (b) the telescoping with chunk links and the `{0,1}` end, (c) the counting.
5. **Side conditions that the security statement must carry** (each is needed; without it the
   statement is false or vacuous): `vk.permutation.commitments.size = cs.permutation.columns.size`
   (otherwise the product identities are silently dropped by a `zip`), `0 < d - 2`, `b + 1 < n`,
   `ω` of exact order `n`, `δ ≠ 0` and `δ^(i·n) ≠ 1` for `0 < i < m`, every permutation column
   queried at rotation 0 (`PermutationRead`), and no permutation column is a simple-selector fixed
   column (its "evaluation" is replaced by 1). See §3.
6. `δ` is *not* tied to Rust's value in the Reference (`delta` is a parameter). For Rust's value
   `frDelta = 7^(2^32)` I checked numerically (not in Lean) that its order is exactly `rOddPart`
   (odd, 223 bits), so the coset condition holds for every `k ≤ 32` and every realistic `m`. In
   Lean, oddness of the order is free from existing lemmas; a lower bound on the order needs one
   prime factor of `r - 1` and one modular exponentiation (`frDelta_labelsOk`, §5.1). Nothing
   about the order of `frDelta` is in the tree today. See §3.2.
7. **`β`, `γ` are full field elements but not uniform**: a challenge is a 256-bit digest reduced
   mod `r`, and `2^256/r ≈ 2.208`. The lemma is therefore stated as a *count* over any finite
   set and as *one bad polynomial* `badPoly` of total degree `≤ 2·m·u - 1`; the Fiat–Shamir
   layer chooses the distribution bound (for independent uniform digests: `≈ 1.846·(2mu-1)/r`).
8. **The honest prover is not perfectly complete**, contrary to the comment at
   `proofs/src/plonk/permutation.rs:73-74`: if a permuted-side factor vanishes on a row before
   any identity-side factor does, no valid product exists (probability about `m·u/|F|`). Out of
   scope by decision 3, but the non-vacuity lemma for verifier-side completeness
   (`exists_rowIdentities`, §5.7) must carry the hypothesis "no permuted-side factor is zero".
9. **Hypothesis on the number of products**: soundness needs only that the sets cover the
   columns (`m ≤ K·ℓ`), and needs no degree bound on any polynomial; degree bounds enter only in
   the quotient step. The zero-column case (`m = 0`, `K = 0`) is covered by the same statements
   without a special case.

---

## 1. The identities the verifier enforces

### 1.1 Polynomial form (standard notation)

Write `act(X) = 1 - (L_u(X) + Σ_{r=u+1}^{n-1} L_r(X))` (the "active rows" polynomial; it is 1 on
rows `0..u-1` and 0 on rows `u..n-1`). The chunk of set `a` is the column range
`C_a = { j : aℓ ≤ j < min((a+1)ℓ, m) }`.

The verifier enforces that each of the following polynomials vanishes on `H` (is a multiple of
`X^n - 1`), through the `y`-combination and the quotient:

* **(P1) start**, only if `K ≥ 1`:  `L_0(X) · (1 - z_0(X))`
* **(P2) end**, only if `K ≥ 1`:  `(z_{K-1}(X)^2 - z_{K-1}(X)) · L_u(X)`
* **(P3) link**, for `1 ≤ a < K`:  `(z_a(X) - z_{a-1}(ω^u X)) · L_0(X)`
  (the code opens `z_{a-1}` at `x·ω^{-(b+1)}`, and `ω^{-(b+1)} = ω^u`)
* **(P4) product rule**, for `0 ≤ a < K`:
  `( z_a(ωX) · ∏_{j∈C_a} (p_j(X) + β·s_j(X) + γ)  -  z_a(X) · ∏_{j∈C_a} (p_j(X) + β·δ^j·X + γ) ) · act(X)`

Degrees, in units of `n - 1`, if every committed polynomial has degree `< n`: (P1) 2, (P2) 3,
(P3) 2, (P4) `1 + |C_a| + 1 ≤ ℓ + 2 = d`. This is why `ℓ = d - 2` (Rust comment
`permutation/prover.rs:64-69`; `Argument::required_degree` returns the constant 3,
`permutation.rs:46-79`, so `d ≥ 3` and `ℓ ≥ 1` for every key Rust builds).

Evaluated on `H` these say (this is all the soundness proof uses):

* (H1) `z_0(ω^0) = 1`
* (H2) `z_{K-1}(ω^u) ∈ {0, 1}`
* (H3) `z_a(ω^0) = z_{a-1}(ω^u)` for `1 ≤ a < K`
* (H4) for `0 ≤ a < K` and every usable row `0 ≤ r < u`:
  `z_a(ω^{r+1}) · ∏_{j∈C_a}(p_j(ω^r) + β s_j(ω^r) + γ) = z_a(ω^r) · ∏_{j∈C_a}(p_j(ω^r) + β δ^j ω^r + γ)`

No constraint at all is imposed on rows `u..n-1` by (P4), and (P1)-(P3) only read `z` at rows 0
and `u`.

### 1.2 "Evaluations at x" form, as the Lean function computes it

`Permutation.expressions` (`formal/Midfall/Reference/Exec/Permutation.lean:375-422`), port of
`permutation::expressions` (`proofs/src/plonk/permutation.rs:187-282`). Inputs: per set `a` the
three scalars `zx_a` (`permutationProductEval`), `zw_a` (`permutationProductNextEval`), `zl_a`
(`permutationProductLastEval`, absent for the last set); the sigma evaluations `se_j`
(`common.permutationEvals`); the column evaluations `ce_j` (looked up in
`adviceEvals`/`fixedEvals`/`instanceEvals` by `columnEval`, Lean `:321-331`, Rust `:244-253`,
`:264-273`); `l0, lLast, lBlind, beta, gamma, x, delta`.

| # | expression (Lean term) | Lean | Rust |
|---|---|---|---|
| guard | `chunkLen := csDegree - 2`; panic if `chunkLen = 0` | `:382-385` | `:202`, `:237` (`chunks(0)` panics) |
| E1 | `l0 * (1 - zx_0)` (if `sets` non-empty) | `:388-390` | `:206-209` |
| E2 | `((zx_{K-1} * zx_{K-1}) - zx_{K-1}) * lLast` (if `sets` non-empty) | `:392-395` | `:212-215` |
| E3_a, `a = 1..K-1` | `(zx_a - zl_{a-1}) * l0` | `:398-401` | `:218-229` |
| E4_a, `a = 0..K-1` | `(left_a - right_a) * (1 - (lLast + lBlind))` | `:405-421` | `:235-281` |
| | `left_a = zw_a * ∏_{j∈C_a} (ce_j + beta * se_j + gamma)` | `:410-413` | `:241-258` |
| | `right_a = zx_a * ∏_{i<|C_a|} (ce_{aℓ+i} + (beta*x)*delta^(aℓ)*delta^i + gamma)` | `:415-420` | `:260-277` |
| order | `first ++ last ++ middle ++ products` = `[E1, E2, E3_1..E3_{K-1}, E4_0..E4_{K-1}]` | `:422` | chain order `:203-281` |

So the permutation block has `2K + 1` values for `K ≥ 1` and none for `K = 0`.

The Lagrange values (`lagrangeTriple`, `formal/Midfall/Reference/Exec/Verifier.lean:296-308`, port
of `proofs/src/plonk/mod.rs:509-515`): rotations `-(b+1), …, 0`, `lEvals = lIRange x xn rotations`
(`Exec/Domain.lean:256-263`, Rust `poly/domain.rs:448-473`), and
`lLast = lEvals[0]` (rotation `-(b+1)`, i.e. row `u`), `lBlind = Σ lEvals[1..b]` (rotations
`-b..-1`, i.e. rows `u+1..n-1`), `l0 = lEvals[b+1]` (rotation 0). Entry of rotation `i`:
`(xn - 1) * barycentricWeight * (x - ρ_i)⁻¹ * ρ_i` with `ρ_i = rotateOmega 1 i`
(`Exec/Domain.lean:235-240`, Rust `domain.rs:410-418`), which is `L_{i mod n}(x)` when
`ω` has order `n`, `omegaInv = ω⁻¹`, `barycentricWeight = n⁻¹`, `xn = x^n` and `x^n ≠ 1`.
(`xn` is `x^(n-1) * x`, `Exec/Verifier.lean:897-898`, Rust `verifier.rs:326-327`.) At `x^n = 1`
the function returns 0 for every entry (inverse of 0 is 0); the existing development excludes
that event (`EvalChallengeInDomain`).

Opening points (`Evaluated.queries`, Lean `Exec/Permutation.lean:266-291`, Rust
`permutation/verifier.rs:144-182`): `z_a` at `x` and at `rotateOmega x next = x·ω`; for every set
but the last also at `xLast = rotateOmega x (-(b+1)) = x·omegaInv^(b+1)` (Lean `:272-273`, Rust
`:152`). Sigma polynomials at `x` (`CommonEvaluated.queries`, Lean `:303-309`, Rust `:185-198`).
The read schedule: one product commitment per chunk after `beta`, `gamma`
(Lean `Exec/Verifier.lean:238-244`, Rust `verifier.rs:167-181`); sigma evaluations
(`Exec/Verifier.lean:965`, Rust `verifier.rs:414`); then per set `zx, zw` and, except for the last,
`zl` (`Exec/Permutation.lean:226-244`, Rust `permutation/verifier.rs:93-141`).

Under those readings, with `zx_a = z_a(x)`, `zw_a = z_a(ωx)`, `zl_a = z_a(ω^u x)`,
`ce_j = p_j(x)`, `se_j = s_j(x)`: `E1 = P1(x)`, `E2 = P2(x)`, `E3_a = P3_a(x)`, `E4_a = P4_a(x)`.

### 1.3 Existing closed form in the repository

* `PermArg`, `PermArg.setVal`, `permBoundary`, `permLinks`, `permVals`
  (`formal/Midfall/Proofs/Algebra/Stages/QuotientFamilies.lean:54-107`) and `permArgOf` (`:114`).
* `perm_expressions` (`formal/Midfall/Proofs/Algebra/Stages/Quotient/PermRef.lean:158-165`):

  ```lean
  theorem perm_expressions {a : IdIn (Fr q)} {cs : ConstraintSystem (Fr q)} {deg : ℕ} {delta : Fr q}
      (h0 : 0 < deg - 2) (hc : ∀ c ∈ cs.permutation.columns.toList,
        ∃ v, Permutation.columnEval cs c a.advice a.fixed a.inst = .ok v)
      (hs : a.sigma.size = cs.permutation.columns.size)
      (hm : a.sets.size = (cs.permutation.columns.size + (deg - 2) - 1) / (deg - 2))
      (hl : ∀ s x, s + 1 < a.sets.size → a.sets[s]? = some x →
        x.permutationProductLastEval.isSome) :
      Permutation.expressions cs deg a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst a.l0 a.lLast a.lBlind
        a.beta a.gamma a.x delta = .ok (permVals (permArgOf a cs deg delta)).toArray
  ```
  It is over any prime field and has no hypothesis from the Solidity generator. Its five
  hypotheses are exactly the shape conditions of §3.1.
* `Entry.lIRange_eq` and `Entry.lagrangeTriple_eq`
  (`formal/Midfall/Proofs/Algebra/Stages/Entry/Lagrange.lean:92`, `:172`), `lagValueT`
  (`formal/Midfall/Proofs/Algebra/Stages/Early.lean:136`:
  `(x ^ 2 ^ k - 1) * ((2 ^ k : ℕ) : F)⁻¹ * ((x - w)⁻¹ * w)`), `batchInvert_eq`
  (`formal/Midfall/Proofs/Algebra/Field/Interpolation.lean:74`), `powVartime_eq`, `rotate_zpow`,
  `domainOk_facts` (`formal/Midfall/Proofs/Domain.lean:54`, `:104`, `:78`).

### 1.4 Order in the y-combination

`partiallyEvaluateIdentities` (`formal/Midfall/Reference/Exec/Verifier.lean:334-400`, Rust
`mod.rs:488-608`) builds, per proof, `gateTerms ++ perm ++ lookupTerms ++ trashTerms`
(Lean `:386`; Rust: the gates, then the three `.chain`s at `mod.rs:552` (permutation), `:570`
(lookups), `:590` (trash)) and concatenates the proofs. Every permutation value is tagged `none`
(no simple selector; Lean `:386`, Rust `mod.rs:568`).

`computeLinearizationCommitment` (`formal/Midfall/Reference/Exec/Linearization.lean:108-111`, Rust
`linearization/verifier.rs:74-78`) walks the list **in reverse**, starting from `y^0`: with the
whole list `E_0, …, E_{M-1}`, the weight of `E_i` is `y^(M-1-i)`. (The Rust doc comment at
`linearization/verifier.rs:14` writes the powers the other way round; the code is as stated here.)

For one proof with `G` gate polynomials before the block and `T` values after it (lookups and
trash), the permutation values have the weights

```
E1      : y^(T + 2K)
E2      : y^(T + 2K - 1)
E3_a    : y^(T + 2K - 1 - a)        (a = 1..K-1)
E4_a    : y^(T + K - 1 - a)         (a = 0..K-1)
```

All of them go to the constant side: `expected_eval -= eval` (Lean `Linearization.lean:125`, Rust
`linearization/verifier.rs:90-92`).

---

## 2. The combinatorial statement

### 2.1 Cells and rows

* **Columns**: exactly the columns in `cs.permutation.columns` (those on which
  `enable_equality` was called, in first-call order; `circuit.rs:1886-1890`,
  `permutation.rs:81-85`). A column can be advice (any phase), fixed, or instance
  (`Any`, Lean `Exec/Circuit.lean:224-228`). `enable_constant` adds a fixed column
  (`circuit.rs:1878-1883`).
* **Rows**: the usable rows `0 ≤ r < u = n - b - 1`. Keygen refuses a copy that touches any other
  row: `keygen.rs:150` (`if !self.usable_rows.contains(&left_row) || … → not_enough_rows_available`)
  with `usable_rows: 0..n - (b+1)` (`keygen.rs:262`, `:317`).
  - Row `u` (where `l_last = 1`) is **not** a copy row: the product rule is off there
    (`act(ω^u) = 0`), and it carries the end value of `z`.
  - The blinding rows `u+1..n-1` are **not** copy rows: the product rule is off, the prover puts
    random values there (`permutation/prover.rs:155-157` for `z`; advice columns likewise).
  - The last usable row `u - 1` **is** a copy row: (H4) at `r = u-1` relates `z(ω^{u-1})` and
    `z(ω^u)` through the cells of row `u-1`.

So the set of cells is `Cells = {0..m-1} × {0..u-1}`, `|Cells| = N = m·u`.

### 2.2 The relation

Let `v : Cells → F` be the witness table restricted to the permutation columns and usable rows:
`v(j, r) = p_j(ω^r)` = the value in row `r` of the column `cs.permutation.columns[j]`
(advice value, fixed value, or instance value; an instance column of a non-committed instance is
the public-input vector padded with zeros).

Circuit side: a set `E ⊆ Cells × Cells` of copy constraints (the calls of `copy`).

> **CopySatisfied(E, v)** :⟺ `∀ (c, c') ∈ E, v(c) = v(c')`.

Key side: keygen turns `E` into a permutation `τ` of all `m × n` cells whose cycles are the
classes of the equivalence generated by `E` (`permutation/keygen.rs:51-106`, union by size, and the
swap at `:101-103`); `τ` is the identity outside `Cells` because no copy touches those rows. The
sigma polynomials are the interpolations `s_j(ω^r) = δ^{j'}·ω^{r'}` where `(j', r') = τ(j, r)`
(`permutation/keygen.rs:228-241`: `*p = deltaomega[permuted_i][permuted_j]` at `:237`; with
`deltaomega[i][j] = δ^i ω^j` built at `:201-226`).

Equivalent forms (to prove once, purely combinatorial):

```
CopySatisfied(E, v)  ⟺  v constant on every cycle of τ|Cells  ⟺  v ∘ τ = v on Cells.
```

Recommended shape for the spec: the circuit carries the copy constraints (as `E`, or directly as
`τ : Equiv.Perm (Fin m × Fin u)`); `KeyOf circuit vk` says that sigma commitment `j` is the
commitment of a polynomial `s_j` with `s_j(ω^r) = δ^{(τ(j,r)).1} ω^{(τ(j,r)).2}` for all
`r < u`. Nothing is needed about `s_j` on rows `≥ u` for soundness (Rust's keys have the identity
label there).

What the relation does **not** say: anything about cells of columns outside the permutation, about
rows `≥ u`, or about a column that is in the permutation but for which `E` has no pair (its cells
are fixed points of `τ`).

---

## 3. Conditions that soundness needs

### 3.1 Shape conditions on the key (else the Reference computes something else)

| condition | why | where it shows |
|---|---|---|
| `0 < vk.csDegree - 2` | else `expressions` and `readProductCommitments` return `Fault.panic` (Rust `chunks(0)`); `csDegree = 1` differs between Rust release (wraps) and the port | Lean `Exec/Permutation.lean:194-195`, `:384-385`; docstring `:176-184` |
| `vk.permutation.commitments.size = vk.cs.permutation.columns.size` | the number of product identities is `min sets.size (min (chunks of columns) (chunks of sigma evals))` and, inside a chunk, the left product is over `zip cols permEvals`. With fewer sigma commitments than columns, whole product identities disappear, or a left product has fewer factors than the right one. **With zero sigma commitments no copy constraint is enforced at all.** | Lean `Exec/Permutation.lean:403-404`, `:411`; Rust `permutation.rs:236-240`, `:242-255`. Already a conjunct of `CountsAgree` (`formal/Midfall/Spec/Schedule.lean:214-217`) |
| every permutation column has a query at rotation 0 in its own query list (`PermutationRead`) | else `getAnyQueryIndex` panics | Lean `Exec/Circuit.lean:1313-1318`; `formal/Midfall/Spec/Supported.lean:203-205`; Rust `circuit.rs:1888` adds the query |
| the three evaluation arrays are long enough at those indices | else `atIndex` panics | Lean `Exec/Permutation.lean:326-331` |
| **no permutation column is a simple-selector fixed column** | `readFixedEvals` puts the constant 1 in the slot of a simple selector (`Exec/Verifier.lean:737-751`, Rust `verifier.rs:396-412`: `if vk.cs.has_simple_selector_col(col.index()) { fixed_evals.insert(idx, F::ONE) }`); the permutation values are tagged `none`, so the 1 would be used as if it were the column's evaluation, and the argument would then speak of the constant column 1, not of the committed one | cannot happen for a Rust-built circuit (a selector's fixed column is created after configuration); has to be a hypothesis on a key taken as given |
| `vk.cs.blindingFactors = .ok b` and `b + 1 < n` | `b + 1 < n` makes the rotations `-(b+1)..0` distinct rows, so `lLast = L_u(x)`, `lBlind = Σ_{r>u} L_r(x)`, `l0 = L_0(x)` with `u ≥ 1`. For `b + 1 = n`: `L_u = L_0`, `act ≡ 0`, nothing enforced. For `b + 1 > n` the Lagrange values repeat and `1 - (lLast + lBlind)` is not an indicator. Rust's keygen requires `n ≥ b + 3` (`minimum_rows`, `circuit.rs:2517-2525`; checked `keygen.rs:253`), the verifier does not check it. | Lean `Exec/Verifier.lean:296-308` |
| `sets.size = K` and every set but the last has its third evaluation | true by construction in `Reference.verify` (`readProductCommitments` reads `K`, `Committed.evaluate` builds them) | Lean `Exec/Permutation.lean:189-199`, `:226-244` |
| one proof (`numProofs = 1`), or the bound is multiplied by the number of proofs | `beta`, `gamma` are shared by all proofs of a batch | Lean `Exec/Verifier.lean:238-244` |

### 3.2 Algebraic conditions

1. **`ω` has order exactly `n`** (`IsPrimitiveRoot ω n`), `omegaInv = ω⁻¹`,
   `barycentricWeight = (n : F)⁻¹`, `n = 2^k`. The Reference does not check them (the key's domain
   is taken as given, `Exec/Domain.lean:38-42`); `Supported.domain`
   (`formal/Midfall/Spec/Supported.lean:327-329`) states them with `orderExactly`
   (`formal/Midfall/Spec/Assumptions/TwoAdicity.lean:98`).
2. **`δ` separates the cosets**: `δ ≠ 0` and `δ^(i·n) ≠ 1` for `0 < i < m`. This is necessary and
   sufficient (given 1) for the labels `(j, r) ↦ δ^j ω^r` to be injective on
   `{0..m-1} × {0..n-1}`, i.e. for the cosets `H, δH, …, δ^{m-1}H` to be pairwise disjoint.
   Proof: if `δ^j ω^r = δ^{j'} ω^{r'}` with `j ≥ j'`, then `δ^{j-j'} = ω^{r'-r} ∈ H`, so
   `δ^{(j-j')n} = 1`, so `j = j'`, then `ω^r = ω^{r'}` and `r = r'`. Conversely if
   `δ^{i n} = 1` with `0 < i < m` then `δ^i ∈ H` (the `n`-th roots of unity are the powers of
   `ω`), say `δ^i = ω^t`, and cells `(i, 0)` and `(0, t)` share a label.
   A convenient sufficient condition: `Nat.Coprime (orderOf δ) n` and `m ≤ orderOf δ`.
   * Rust: `DELTA` is the generator of the subgroup of odd order `t`, `q - 1 = 2^S · t`
     (`ff::PrimeField::DELTA`); for BLS12-381's scalar field
     `frDelta = 7^(2^32)` (`TwoAdicity.lean:387-391`, `frDelta_eq`). The halo2 book states the
     same requirement: at most `T` equality columns.
   * **Verified numerically in this session (Python, not Lean)**:
     `r - 1 = 2^32 · 3 · 11 · 19 · 10177 · 125527 · 859267 · 906349² · 2508409 · 2529403 · 52437899 · 254760293²`,
     all eleven primes are prime, `7^(2^32) mod r = 0x08634d0a…189d7 = frDelta`, and the order of
     `frDelta` is exactly `rOddPart` (223 bits, odd). Hence `gcd(orderOf δ, 2^k) = 1` and
     `m ≤ orderOf δ` for every possible `m`.
   * In Lean: `frDelta ^ rOddPart = 1` follows from `frDelta_eq`, `r_sub_one_eq`
     (`TwoAdicity.lean:323`) and `ZMod.pow_card_sub_one_eq_one`; so `orderOf frDelta ∣ rOddPart`,
     which is odd (`rOddPart_odd`, `:326`), giving coprimality with `2^k` without any
     factorisation. A lower bound `m ≤ orderOf frDelta` needs one more fact, e.g.
     `frDelta ^ (rOddPart / 254760293) ≠ 1` (by `decide`) and `Nat.Prime 254760293` (by
     `norm_num`), which gives `254760293 ∣ orderOf frDelta`, hence `m < 2^27` suffices.
     Nothing of this exists in the tree yet (grep for `frDelta`: only `frDelta_eq`,
     `frDelta_nat`, and uses).
   * `RustConstants.delta : E.delta = frDelta` (`formal/Midfall/Spec/Input.lean:348-353`) is the
     existing hypothesis that ties the parameter to Rust's value.
3. **`β`, `γ` are sampled after the column polynomials are fixed and before the `z_a`.**
   Transcript order (Lean `Exec/Verifier.lean:174-268`, Rust `verifier.rs:70-215`): key hash,
   committed instances, public inputs, advice commitments phase by phase (with the phase
   challenges), `theta`, lookup multiplicities, **`beta`, `gamma`**, permutation product
   commitments, lookup commitments, trash challenge, trash commitments, `y`. Fixed columns and
   sigma polynomials are in the key, which is absorbed first. So all `p_j` and `s_j` are
   determined before `(β, γ)`; the `z_a` after. `beta` is also the LogUp challenge; this does
   not hurt (union bound over the two arguments' bad sets).
   The two challenges are squeezed consecutively with nothing absorbed in between
   (`tmSqueezeChallenge`, `Exec/Transcript.lean:208-212`). Each is a full field element:
   `Transcript.squeezeChallenge` (`Exec/Transcript.lean:166-169`) reduces the 256-bit digest
   modulo the field order (`frOfDigest`, `formal/Midfall/Reference/Common/Codec.lean:61`), and
   `squeeze` replaces the state by the digest (`Exec/Transcript.lean:157-159`), so `γ`'s digest
   is the hash of `β`'s digest. The truncation of challenges that I saw concerns the KZG
   multi-open only (`Exec/Kzg/MultiOpen.lean:186`, `truncatedPowers`); `β`, `γ` are not
   truncated. So the challenge set is all of `F`, **but the distribution is not uniform**:
   `2^256 / r ≈ 2.208` (computed here), a residue has 2 or 3 digests, so for a uniform digest
   each field element has probability at most `3 / 2^256 ≈ 1.359 / r`. With independent uniform
   digests, `Pr[(β,γ) ∈ Bad] ≤ |Bad| · (3/2^256)² ≤ (2N-1)·r·9/2^512 ≈ 1.846·(2N-1)/r`.
   This is why §5 states the lemma as a count over an arbitrary finite set and as one bad
   polynomial: the Fiat–Shamir layer then applies whatever distribution bound it has.
4. **Degree bounds are not needed by the permutation lemma.** The implication "identities on
   `H` ⇒ copy constraints" only uses the values of `p_j`, `s_j`, `z_a` on `H`. Degrees matter in
   the quotient/vanishing step (total degree of the `y`-combination against the challenge set of
   `x`): with all committed polynomials of degree `< n`, (P4) has degree `≤ d(n-1)`.
5. **Chunk length against the degree**: any `ℓ ≥ 1` is sound; `ℓ = d - 2` is what keeps (P4)
   within degree `d(n-1)`. Soundness does not depend on `d` being the true degree of the
   constraint system, only on verifier and key agreeing on `ℓ` (they both read `vk.csDegree`).

### 3.3 Degenerate cases

* **One chunk (`m ≤ ℓ`, `K = 1`)**: values `[E1, E2, E4_0]`; no link, no third evaluation, `z_0`
  opened at `x` and `ωx` only (Lean KAT `expressions_kats_ok`, `Exec/Permutation.lean:612-619`).
  The proof of §4 is the case with no (H3).
* **No permutation column (`m = 0`)**: `K = 0`, no commitment read, `sets = #[]`, `expressions`
  returns `#[]` (provided `ℓ > 0`), no query. The relation has no cell; `CopySatisfied` is
  trivially true. The lemma must not be stated so that this case needs a `z`.
* **`u = 0`** is excluded by `b + 1 < n`.
* **A column listed twice** cannot occur for a Rust-built key (`add_column` deduplicates,
  `permutation.rs:81-85`); the proof does not need distinct columns (cells are indexed by the
  position `j` in the list, labels by `δ^j`).

---

## 4. Paper-level soundness proof

Sources: GWC19 = Gabizon, Williamson, Ciobotaru, *PLONK*, ePrint 2019/953, Section 5
("Polynomial protocols for identifying permutations") and its subsection 5.1 on "extended"
permutations across several polynomials; halo2 book, "Permutation argument"
(`https://zcash.github.io/halo2/design/proving-system/permutation.html`), sections "Argument
specification", "Zero-knowledge adjustment", "Spanning a large number of columns".

**Caveat on citations.** I could read the halo2 book page (through a fetch tool that paraphrases).
I could **not** open the ePrint PDF in this session (HTTP 403). What I confirmed through a
secondary source (a blog walking through Section 5): the definition `g = σ(f)` iff
`g(𝐠^i) = f(𝐠^{σ(i)})`; the preprocessed `S_ID(𝐠^i) = i`, `S_σ(𝐠^i) = σ(i)`;
`f' = f + β S_ID + γ`, `g' = g + β S_σ + γ`; the checks `L_1(a)(Z(a) - 1) = 0` and
`Z(a) f'(a) = g'(a) Z(a·𝐠)` on `H`; Claim 5.1 (`L_i(a)(Z(a) - Z*(a)) = 0` on `H` iff
`Z(𝐠^i) = Z*(𝐠^i)`). The numbering of the soundness lemma and of its key claim differs between
revisions of the paper (older revisions: Lemma 5.2 and Claim 5.3 in Section 5; a later revision has
the claim as Claim A.1 in an appendix, according to a note I found). **Check the numbers against
the revision you cite.**

Setting: `Cells = Fin m × Fin u`, `v(j,r) = p_j(ω^r)`, `id(j,r) = δ^j ω^r`,
`sg(j,r) = s_j(ω^r)`. Hypotheses: §3.2 (1), (2); `sg = id ∘ τ` on `Cells` for a permutation `τ`
of `Cells` (from `KeyOf`).

Define, as polynomials in two variables `(β, γ)` and as their values:

```
B(β,γ) = ∏_{c ∈ Cells} (v(c) + β·id(c) + γ)        (identity side; "right" in the code)
A(β,γ) = ∏_{c ∈ Cells} (v(c) + β·sg(c) + γ)        (permuted side; "left" in the code)
```

### Step 1 — the identities on `H` give `e·A = B` with `e ∈ {0,1}` (deterministic)

For set `a` put `Q_a(r) = ∏_{j∈C_a}(v(j,r) + β sg(j,r) + γ)` and
`N_a(r) = ∏_{j∈C_a}(v(j,r) + β id(j,r) + γ)`. (H4) reads
`z_a(ω^{r+1}) Q_a(r) = z_a(ω^r) N_a(r)` for `r < u`.

*Claim 1a (telescoping, no division).* For `t ≤ u`:
`z_a(ω^t) · ∏_{r<t} Q_a(r) = z_a(ω^0) · ∏_{r<t} N_a(r)`.
Induction on `t`: `z_a(ω^{t+1}) ∏_{r≤t} Q_a(r) = (z_a(ω^{t+1}) Q_a(t)) ∏_{r<t} Q_a(r)
= z_a(ω^t) N_a(t) ∏_{r<t} Q_a(r) = N_a(t) · z_a(ω^0) ∏_{r<t} N_a(r)`.
(With `z_a(ω^0) = 1` this is `CyclicProduct.prefix_invariant` of ArkLib; the general start value
is a one-line generalisation.)

*Claim 1b (chaining).* For `a < K`:
`z_a(ω^u) · ∏_{a'≤a} ∏_{r<u} Q_{a'}(r) = ∏_{a'≤a} ∏_{r<u} N_{a'}(r)`.
Induction on `a`, with (H1) for `a = 0` and (H3) for the step:
`z_{a+1}(ω^u) Q̄_{a+1} · ∏_{a'≤a} Q̄_{a'} = z_{a+1}(ω^0) N̄_{a+1} ∏_{a'≤a} Q̄_{a'}
= z_a(ω^u) ∏_{a'≤a} Q̄_{a'} · N̄_{a+1} = ∏_{a'≤a+1} N̄_{a'}`.

Since the chunks partition the columns, with `e = z_{K-1}(ω^u)`: `e · A(β,γ) = B(β,γ)`, and by
(H2) `e ∈ {0,1}`. Therefore

> **(★)** `B(β,γ) = 0  ∨  A(β,γ) = B(β,γ)`,  i.e.  `B(β,γ) · (B(β,γ) - A(β,γ)) = 0`.

*References.* GWC19 §5: the same telescoping, but cyclic over all of `H` with `Z(𝐠·𝐠^n) = Z(𝐠)`
closing the product, which yields `A = B` directly. halo2 book, "Zero-knowledge adjustment": the
product rule gated by `1 - (q_last + q_blind)`, the start rule, and the rule
`q_last · (Z^2 - Z) = 0`; "Spanning a large number of columns": the link rule
`ℓ_0 · (Z_{P,a}(X) - Z_{P,a-1}(ω^u X)) = 0`.

*Differences in this fork / halo2 relative to GWC19.* (i) non-cyclic product on rows `0..u-1`
only; (ii) end value in `{0,1}` instead of forced return to 1; (iii) `K` products linked at row
`u`; (iv) labels `δ^j ω^r` instead of integers `(j-1)n + i` (GWC19 §5.1) or cosets `k_1 H, k_2 H`
(GWC19's final protocol). Relative to the halo2 book the fork's code has the same four rule
families; I did not find a difference in the identities (I could not diff against upstream
source here). What is fork-specific is how the values are consumed: through a linearization
commitment (`linearization/verifier.rs`) and KZG, and the simple-selector substitution in
`fixed_evals`.

### Step 2 — (★) fails for most `(β, γ)` unless `v ∘ τ = v` (probabilistic)

View `A`, `B` as elements of `F[β, γ]`.

*Claim 2a.* `B ≠ 0` as a polynomial, total degree `N`. (Product of `N` non-zero affine forms,
each with coefficient 1 at `γ`; `F[β,γ]` is a domain.) For each fixed `β` the univariate
`B(β, ·)` is monic of degree `N`, so it has at most `N` roots `γ`.

*Claim 2b.* `B - A` has total degree `≤ N - 1`. (The top homogeneous parts are
`∏_c (β·id(c) + γ)` and `∏_c (β·id(τ c) + γ)`, equal because `τ` permutes `Cells`.)
ArkLib: `PermutationFingerprint.totalDegree_polynomial_le`.

*Claim 2c.* If `v ∘ τ ≠ v` then `B - A ≠ 0` as a polynomial. Proof (unique factorisation, as in
GWC19's key claim): suppose `A = B`. Fix a cell `t`. Substitute `γ := -(v(t) + β·id(t))`; then
the factor of `t` in `B` vanishes, so `A` vanishes identically in `β`, so some factor of `A`
vanishes identically in `β`: there is `c` with `v(c) + β·id(τ c) - v(t) - β·id(t) = 0` in
`F[β]`. The coefficient of `β` gives `id(τ c) = id(t)`, hence `τ c = t` by injectivity of the
labels; the constant coefficient gives `v(c) = v(t)`, i.e. `v(τ⁻¹ t) = v(t)`. As `t` was
arbitrary, `v ∘ τ = v`. ArkLib: `PermutationFingerprint.invariant_of_polynomial_eq_zero`,
`polynomial_ne_zero` (exactly this proof).

So if `CopySatisfied` fails, `P_bad := B · (B - A)` is a **non-zero polynomial of total degree
`≤ 2N - 1`**, and by (★) every `(β,γ)` for which some `z_0..z_{K-1}` satisfy (H1)-(H4) is a zero
of `P_bad`.

*Error terms, as counts.* For every finite `S ⊆ F`:

```
#{(β,γ) ∈ S×S : B(β,γ) = 0}            ≤ N · |S|            (Claim 2a, per β)
#{(β,γ) ∈ S×S : A(β,γ) = B(β,γ)}       ≤ (N - 1) · |S|      (Schwartz–Zippel, Claims 2b, 2c)
#{(β,γ) ∈ S×S : ∃ z, (H1)–(H4)}        ≤ (2N - 1) · |S|     if ¬CopySatisfied
```

i.e. probability `≤ (2·m·u - 1)/|S|` for `(β, γ)` uniform on `S × S`, and `(2mu - 1)/|F|` for
the full field. For `P` proofs sharing `(β,γ)`: the bad polynomial is the product over the
proofs with a false copy claim, degree `≤ P(2N-1)`. For a non-uniform challenge distribution
(hash output reduced mod `r`), the single-polynomial form is the right interface: any
Schwartz–Zippel variant applies to `P_bad`.

*Both bad events are real.* `A = B` is Plonk's event. `B = 0`: if some identity-side factor
vanishes at row `r₀` of set `a₀`, the prover follows the honest recurrence up to that row, gets
`z_{a₀}(ω^{r₀+1}) = 0` (taking 0 when the other side's factor is 0 too is allowed), keeps 0 from
there on (every later (H4) reads `0 = 0`, every later (H3) copies 0) and ends with `e = 0`, which
(H2) accepts, whatever `v` is, provided the permuted-side factors before `(a₀, r₀)` are
non-zero. So the factor 2 in the bound is not an artefact of the proof. GWC19's bound has only the
first event; the halo2 book does not state an error bound.

*References.* GWC19 §5, soundness lemma and its claim (product equality in `β, γ` with
non-negligible probability implies `b_i = a_{σ(i)}`, by Schwartz–Zippel and unique
factorisation); §5.1 for several polynomials. halo2 book, "Argument specification": the
compression `value + β·label` and the randomiser `γ`; no proof there.

### Step 3 — `v ∘ τ = v` gives the copy constraints (deterministic)

`v ∘ τ = v` ⟹ `v` is constant on each orbit of `τ` (`Equiv.Perm.SameCycle`) ⟹ for every
`(c, c') ∈ E`, `v(c) = v(c')`, because keygen's `τ` has `c`, `c'` in one cycle. The converse also
holds if the cycles of `τ` are exactly the classes generated by `E`.

halo2 book, "Constructing the permutation" (the union algorithm with `mapping`, `aux`, `sizes`);
Rust `permutation/keygen.rs:51-106`.

### Statement

> Let the conditions of §3 hold, `sg = id ∘ τ` on `Cells`, and `¬ CopySatisfied`. Then for every
> finite `S ⊆ F`, the number of `(β,γ) ∈ S²` for which there exist `z_0, …, z_{K-1}` with
> (P1)–(P4) vanishing on `H` is at most `(2·m·u - 1)·|S|`.

### Converse direction (for verifier-side completeness)

Three separate facts; only (C1) and (C2) are needed by the decided "verifier-side completeness"
(for any polynomials satisfying the identities with correct openings, every check passes); (C3)
is what shows that hypothesis is satisfiable.

* **(C1) Evaluation bridge.** If the scalars given to `Permutation.expressions` are the
  evaluations of polynomials (`zx_a = z_a(x)`, `zw_a = z_a(ωx)`, `zl_a = z_a(ω^u x)`,
  `ce_j = p_j(x)`, `se_j = s_j(x)`, `l0 = L_0(x)`, `lLast = L_u(x)`, `lBlind = Σ_{r>u} L_r(x)`),
  then the function succeeds and returns `[P1(x), P2(x), P3_1(x).., P4_0(x)..]`. From
  `perm_expressions` + `Entry.lagrangeTriple_eq` + `Polynomial.eval_prod`.
* **(C2) Divisibility.** (P1)–(P4) vanish on `H` ⟺ each is `(X^n - 1)·q` for a polynomial `q`
  (so that a quotient exists and the `y`-combination at `x` equals `h(x)(x^n - 1)`).
  `Polynomial.X_pow_sub_one_eq_prod` + roots; belongs to the vanishing-argument lemma shared by
  all arguments.
* **(C3) Existence of the products (not perfect).** If `v ∘ τ = v` and no permuted-side factor
  vanishes on a usable cell (`v(c) + β·sg(c) + γ ≠ 0` for all `c`), then
  `z_a(ω^t) := ∏_{a'<a} N̄_{a'}/Q̄_{a'} · ∏_{r<t} N_a(r)/Q_a(r)` for `t ≤ u` (any values on rows
  `> u`) satisfies (H1)–(H4) with end value 1 (`A = B` by `Equiv.prod_comp`). The excluded set
  has at most `N·|S|` pairs in `S²`.
  **This is not perfectly complete**, contrary to the wording of the Rust comment
  (`permutation.rs:73-74`) and of the halo2 book: if a permuted-side factor vanishes at step
  `t₀` (in the order: sets, then rows) while no identity-side factor vanishes at a step
  `≤ t₀`, then `z ≠ 0` before `t₀` and (H4) at `t₀` reads `0 = z·N ≠ 0`; no `z` exists. The
  `z^2 = z` rule rescues only the cases where an identity-side zero comes first (or at the same
  step). Rust's prover (`permutation/prover.rs:111-152`, `batch_invert` leaves 0 at 0) has the
  same gap. Irrelevant for the decided scope (prover-side completeness is out), but the
  non-vacuity lemma must carry the non-zero hypothesis.

---

## 5. Proposed Lean 4 statements

None of this was compiled (the rules of this research forbid builds). Every Mathlib, ArkLib and
repository name used is real and was checked by `grep` (list in §6); the `sorry`s stand for the
proof sketches in the comments. Suggested home: `formal/Midfall/Security/Permutation/*.lean`
(the directory name is a suggestion).

Design choices, in one place:

* **Counts, not probabilities, at the bottom.** The lemma is a bound on a `Finset.card` over
  `S ×ˢ S` for an arbitrary finite `S`. The repository already states rarity this way
  (`formal/Midfall/Proofs/Rarity.lean`: `card_roots_le` `:81`, `card_filter_exists_le` `:87`,
  `a2_count` `:108`). The probability forms (uniform over `F`, ArkLib's `Pr{…}[…]`) are
  corollaries. This matters here because a challenge is `frOfDigest`, a 256-bit digest reduced
  mod `r` (`formal/Midfall/Reference/Common/Codec.lean:61`): it is not uniform on `F`
  (`2^256 / r ≈ 2.208`, so a residue has 2 or 3 preimages; computed in this session).
* **One bad polynomial.** The bad set is the zero set of `badPoly v ι τ`, a non-zero polynomial of
  total degree `≤ 2N - 1` that depends only on data fixed before `(β, γ)`. This is the interface a
  Fiat–Shamir / round-by-round layer wants.
* **Three layers**: rows (pure algebra over a field, no polynomial), polynomials on the domain,
  Reference scalars. The first is where the mathematics is; the other two are bridges.
* **Cells are `Fin m × Fin u`**, so `Fintype`, `DecidableEq` and big products are free, and
  ArkLib's `PermutationFingerprint` applies with `U := Fin m × Fin u`.

### 5.1 Cells and labels

```lean
import Mathlib
import ArkLib.Data.Polynomial.PermutationFingerprint
import ArkLib.Data.Polynomial.AffineFactorBadChallenge
import ArkLib.Data.Finset.CyclicProduct

namespace Midfall.Security.Permutation

open Finset Polynomial
open scoped BigOperators

variable {F : Type} [Field F] [DecidableEq F]

/-- **A cell of the permutation argument**: the position `j < m` of a column in
    `cs.permutation.columns`, and a usable row `r < u` (`u = n - (b + 1)`). The row `u` and the
    blinding rows are not cells: no copy constraint can touch them (`plonk/keygen.rs:150`). -/
abbrev Cell (m u : ℕ) : Type := Fin m × Fin u

/-- **The label of a cell**, `δ^j · ω^r`: the value the identity side of the argument gives the
    cell (`permutation.rs:260-277`), and the value a sigma polynomial takes on a cell that is
    mapped to it (`permutation/keygen.rs:228-241`). -/
def cellLabel (δ ω : F) {m u : ℕ} (c : Cell m u) : F := δ ^ (c.1 : ℕ) * ω ^ (c.2 : ℕ)

/-- **What the labels need** so that different cells have different labels. In words: `ω`
    generates a group of `n` rows, and no power `δ^i` with `0 < i < m` lies in that group. Both
    are necessary: at `δ = 1` and `m = 2` the cells `(0, r)` and `(1, r)` share a label, and the
    argument proves nothing about them. -/
structure LabelsOk (n m u : ℕ) (ω δ : F) : Prop where
  /-- `ω` has order exactly `n`. -/
  omega : IsPrimitiveRoot ω n
  /-- The usable rows are rows of the domain. -/
  rows : u ≤ n
  /-- `δ` is not zero (else every cell of a column `j ≥ 1` has the label 0). -/
  delta_ne_zero : δ ≠ 0
  /-- The cosets `δ^i · H`, `i < m`, are pairwise disjoint. -/
  cosets : ∀ i, 0 < i → i < m → δ ^ (i * n) ≠ 1

/-- **Different cells have different labels.**
    Proof: let `δ^j ω^r = δ^j' ω^r'` with `j ≤ j'` (`wlog`). Cancel `δ^j` (`delta_ne_zero`,
    `mul_left_cancel₀`): `ω^r = δ^(j'-j) ω^r'`. Raise to the power `n`
    (`IsPrimitiveRoot.pow_eq_one`, `mul_pow`, `← pow_mul`): `δ^((j'-j)·n) = 1`. By `cosets`,
    `j' - j = 0`. Then `ω^r = ω^r'` and `IsPrimitiveRoot.pow_inj` (`r, r' < u ≤ n`). -/
theorem cellLabel_injective {n m u : ℕ} {ω δ : F} (h : LabelsOk n m u ω δ) :
    Function.Injective (cellLabel δ ω : Cell m u → F) := by
  sorry

/-- The labels as an embedding, the form ArkLib's `PermutationFingerprint` takes. -/
def cellEmb {n m u : ℕ} {ω δ : F} (h : LabelsOk n m u ω δ) : Cell m u ↪ F :=
  ⟨cellLabel δ ω, cellLabel_injective h⟩

/-- **A sufficient condition that is easy to check**: the order of `δ` is coprime to `n` and at
    least `m`.
    Proof: `δ^(i·n) = 1` gives `orderOf δ ∣ i * n` (`orderOf_dvd_of_pow_eq_one`), hence
    `orderOf δ ∣ i` (`Nat.Coprime.dvd_of_dvd_mul_right`), hence `orderOf δ ≤ i < m`
    (`Nat.le_of_dvd`), against `hm`. -/
theorem LabelsOk.of_coprime {n m u : ℕ} {ω δ : F} (hω : IsPrimitiveRoot ω n) (hu : u ≤ n)
    (hδ : δ ≠ 0) (hco : Nat.Coprime (orderOf δ) n) (hm : m ≤ orderOf δ) :
    LabelsOk n m u ω δ := by
  sorry

/-- **Rust's `DELTA` separates the cosets** of every power-of-two domain, for fewer than
    `254760293` columns (a prime factor of `r - 1`, about `2^27.9`).
    Proof: `frDelta ^ rOddPart = 1` from `frDelta_eq`, `r_sub_one_eq` and
    `ZMod.pow_card_sub_one_eq_one`; so `orderOf frDelta ∣ rOddPart`, which is odd
    (`rOddPart_odd`), so it is coprime to `2^k`. And `frDelta ^ (rOddPart / 254760293) ≠ 1`
    (`decide +kernel`, one modular exponentiation) with `Nat.Prime 254760293` (`norm_num`) gives
    `254760293 ∣ orderOf frDelta`. Then `LabelsOk.of_coprime`.
    (Numerically the order is exactly `rOddPart`; proving that needs all eleven prime factors
    and is not needed.) -/
theorem frDelta_labelsOk {k m u : ℕ} {ω : Fr r} (hω : IsPrimitiveRoot ω (2 ^ k))
    (hu : u ≤ 2 ^ k) (hm : m ≤ 254760293) : LabelsOk (2 ^ k) m u ω frDelta := by
  sorry

/-- The repository's `orderExactly` (`Spec/Assumptions/TwoAdicity.lean:98`) is Mathlib's
    primitive root. Proof: `IsPrimitiveRoot.iff`. -/
theorem orderExactly.isPrimitiveRoot {x : F} {n : ℕ} (h : orderExactly x n) :
    IsPrimitiveRoot x n :=
  (IsPrimitiveRoot.iff h.1).mpr h.2
```

### 5.2 The relation on witness tables

```lean
/-- **The copy constraints hold** for the table `v`: the two cells of each constraint carry the
    same value. `E` is the list of the circuit's copy constraints (the calls of
    `Assignment::copy`, `plonk/keygen.rs:143-155`); `v (j, r)` is the value in row `r` of the
    `j`-th permutation column, whatever its kind (advice, fixed, instance). -/
def CopySatisfied {m u : ℕ} (E : List (Cell m u × Cell m u)) (v : Cell m u → F) : Prop :=
  ∀ e ∈ E, v e.1 = v e.2

/-- **The key's permutation joins the cells of each constraint** (they are in one cycle). This is
    the half of "the key was made from the circuit" that soundness uses; it is a conjunct of
    `KeyOf`. -/
def Joins {m u : ℕ} (τ : Equiv.Perm (Cell m u)) (E : List (Cell m u × Cell m u)) : Prop :=
  ∀ e ∈ E, τ.SameCycle e.1 e.2

/-- **The key's permutation joins nothing else**: a cell and its image are related by the
    equivalence the constraints generate. Used only in the completeness direction. -/
def JoinsOnly {m u : ℕ} (τ : Equiv.Perm (Cell m u)) (E : List (Cell m u × Cell m u)) : Prop :=
  ∀ c, Relation.EqvGen (fun a b => (a, b) ∈ E) c (τ c)

/-- A table that `τ` leaves unchanged is constant on each cycle of `τ`.
    Proof: `h` is `∃ i : ℤ, (τ ^ i) c = c'` (definition of `Equiv.Perm.SameCycle`). From
    `v ∘ τ = v` get `v ∘ τ⁻¹ = v`, then `v ((τ ^ i) c) = v c` by `Int.induction_on` with
    `zpow_add_one`, `zpow_sub_one`. -/
theorem apply_eq_of_sameCycle {U : Type*} {τ : Equiv.Perm U} {v : U → F} (hv : v ∘ τ = v)
    {c c' : U} (h : τ.SameCycle c c') : v c = v c' := by
  sorry

/-- **From the algebraic conclusion to the relation** (Step 3 of §4). -/
theorem copySatisfied_of_invariant {m u : ℕ} {τ : Equiv.Perm (Cell m u)}
    {E : List (Cell m u × Cell m u)} {v : Cell m u → F} (hτ : Joins τ E) (hv : v ∘ τ = v) :
    CopySatisfied E v :=
  fun e he => apply_eq_of_sameCycle hv (hτ e he)

/-- **The converse**, for the completeness direction.
    Proof: `fun a b => v a = v b` is an equivalence that contains the constraints, so it contains
    their `Relation.EqvGen` (induction on `EqvGen`, or `Equivalence.eqvGen_iff` after
    `Relation.EqvGen.mono`); apply at `c`, `τ c`; `funext`. -/
theorem invariant_of_copySatisfied {m u : ℕ} {τ : Equiv.Perm (Cell m u)}
    {E : List (Cell m u × Cell m u)} {v : Cell m u → F} (hτ : JoinsOnly τ E)
    (h : CopySatisfied E v) : v ∘ τ = v := by
  sorry
```

### 5.3 The identities on the rows, and Step 1

```lean
/-- **The columns of set `a`**: positions `a·ℓ ≤ j < (a+1)·ℓ` (`Vec::chunks(ℓ)`,
    `permutation.rs:237-238`; Lean `chunkOf`, `Exec/Permutation.lean:170-171`). -/
def chunk (ℓ m a : ℕ) : Finset (Fin m) := Finset.univ.filter fun j => (j : ℕ) / ℓ = a

/-- **The identities of the permutation argument, read on the rows** ((H1)-(H4) of §1.1).
    `v`: the column values on the cells; `sg`: the sigma polynomials' values on the cells; `lab`:
    the cells' own labels; `Z a t`: the value of the `a`-th product on row `t ≤ u`.
    The products need no value on a row `> u`, and the columns none on a row `≥ u`. -/
structure RowIdentities (ℓ m u K : ℕ) (v sg lab : Cell m u → F) (β γ : F) (Z : ℕ → ℕ → F) :
    Prop where
  /-- `l_0 · (1 - z_0)`: the first product starts at 1. -/
  start : 0 < K → Z 0 0 = 1
  /-- `l_last · (z² - z)`: the last product ends at 0 or 1. -/
  last : 0 < K → Z (K - 1) u * Z (K - 1) u = Z (K - 1) u
  /-- `l_0 · (z_a - z_{a-1}(ω^u ·))`: each product starts where the one before it ends. -/
  link : ∀ a, 0 < a → a < K → Z a 0 = Z (a - 1) u
  /-- The product rule on a usable row. -/
  step : ∀ a, a < K → ∀ r (hr : r < u),
    Z a (r + 1) * ∏ j ∈ chunk ℓ m a, (v (j, ⟨r, hr⟩) + β * sg (j, ⟨r, hr⟩) + γ) =
      Z a r * ∏ j ∈ chunk ℓ m a, (v (j, ⟨r, hr⟩) + β * lab (j, ⟨r, hr⟩) + γ)

/-- ArkLib's `CyclicProduct.prefix_invariant` with any start value (ArkLib's has `z 0 = 1`).
    Proof: the same induction (`Finset.prod_range_succ`, `ac_rfl`). No division: it holds when
    factors or values are zero. -/
theorem prefix_invariant' {R : Type*} [CommMonoid R] (N Q z : ℕ → R) (n : ℕ)
    (hstep : ∀ i < n, z (i + 1) * Q i = z i * N i) {i : ℕ} (hi : i ≤ n) :
    z i * ∏ j ∈ Finset.range i, Q j = z 0 * ∏ j ∈ Finset.range i, N j := by
  sorry

/-- **Step 1: the end value times the permuted product is the identity product.**
    Proof: by induction on `a < K`, with `prefix_invariant'` inside a set, `start` for `a = 0`
    and `link` between sets:
    `Z a u * ∏ c with c.1 / ℓ ≤ a, (v c + β sg c + γ) = ∏ c with c.1 / ℓ ≤ a, (v c + β lab c + γ)`.
    At `a = K - 1` the filter is everything, because `j < m ≤ K * ℓ` gives `j / ℓ < K`
    (`Nat.div_lt_of_lt_mul`). The products over cells are cut by
    `Fintype.prod_prod_type`, `Finset.prod_comm`, `Finset.prod_fiberwise_of_maps_to` and
    `Fin.prod_univ_eq_prod_range`. -/
theorem RowIdentities.telescope {ℓ m u K : ℕ} {v sg lab : Cell m u → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (hK0 : 0 < K)
    (h : RowIdentities ℓ m u K v sg lab β γ Z) :
    Z (K - 1) u * ∏ c, (v c + β * sg c + γ) = ∏ c, (v c + β * lab c + γ) := by
  sorry

/-- **(★): the identity product is zero, or the two products are equal.** Also true without any
    column (`K = 0` forces `m = 0`, both products are empty).
    Proof: `K = 0`: `Cell 0 u` is empty (`Finset.univ_eq_empty`), `Or.inr rfl`. Else, with
    `e := Z (K-1) u`: `last` gives `e * (e - 1) = 0`, so `e = 0 ∨ e = 1` (`mul_eq_zero`,
    `sub_eq_zero`); rewrite `telescope`. -/
theorem RowIdentities.zero_or_eq {ℓ m u K : ℕ} {v sg lab : Cell m u → F} {β γ : F}
    {Z : ℕ → ℕ → F} (hK : m ≤ K * ℓ) (h : RowIdentities ℓ m u K v sg lab β γ Z) :
    ∏ c, (v c + β * lab c + γ) = 0 ∨
      ∏ c, (v c + β * sg c + γ) = ∏ c, (v c + β * lab c + γ) := by
  sorry

/-- (★) in ArkLib's vocabulary: a factor of the identity side vanishes
    (`AffineFactorBadChallenge.BadChallenge`), or the labelled fingerprint vanishes
    (`PermutationFingerprint.fingerprint`).
    Proof: `zero_or_eq`; `Finset.prod_eq_zero_iff` for the left case; `sub_eq_zero` and the
    definition of `fingerprint` for the right one. -/
theorem RowIdentities.bad_or_fingerprint {ℓ m u K : ℕ} {v : Cell m u → F} {β γ : F}
    {Z : ℕ → ℕ → F} (ι : Cell m u ↪ F) (τ : Equiv.Perm (Cell m u)) (hK : m ≤ K * ℓ)
    (h : RowIdentities ℓ m u K v (fun c => ι (τ c)) ι β γ Z) :
    AffineFactorBadChallenge.BadChallenge v ι β γ ∨
      PermutationFingerprint.fingerprint v ι τ β γ = 0 := by
  sorry
```

Note the hypothesis on the number of sets is only `m ≤ K * ℓ` (the sets cover the columns);
`K = ⌈m/ℓ⌉` (`Permutation.numChunksOf`) is one such `K`. `0 < ℓ` is implied when `m > 0`.

### 5.4 Step 2: the bad polynomial and the count

```lean
section Count
variable {U : Type} [Fintype U] [DecidableEq U]

/-- **The polynomial of the bad challenges**, in `(β, γ) = (X 0, X 1)`: the identity-side
    product times the fingerprint polynomial. Its coefficients depend only on the table, the
    labels and the permutation, all fixed before the challenges. -/
noncomputable def badPoly (v : U → F) (ι : U ↪ F) (τ : Equiv.Perm U) : MvPolynomial (Fin 2) F :=
  (∏ c, (MvPolynomial.C (v c) + MvPolynomial.X 0 * MvPolynomial.C (ι c) + MvPolynomial.X 1)) *
    PermutationFingerprint.polynomial v ι τ

/-- Its value at a pair of challenges. Proof: `map_mul`, `map_prod`,
    `PermutationFingerprint.eval_polynomial`, `simp`. -/
theorem eval_badPoly (v : U → F) (ι : U ↪ F) (τ : Equiv.Perm U) (r : Fin 2 → F) :
    MvPolynomial.eval r (badPoly v ι τ) =
      (∏ c, (v c + r 0 * ι c + r 1)) * PermutationFingerprint.fingerprint v ι τ (r 0) (r 1) := by
  sorry

/-- **It is not the zero polynomial when the table is not invariant.**
    Proof: `mul_ne_zero`. First factor: `Finset.prod_ne_zero_iff`, and a factor is not zero
    because its value at `(0, 1 - v c)` is 1. Second factor:
    `PermutationFingerprint.polynomial_ne_zero`. -/
theorem badPoly_ne_zero {v : U → F} {ι : U ↪ F} {τ : Equiv.Perm U} (hv : v ∘ τ ≠ v) :
    badPoly v ι τ ≠ 0 := by
  sorry

/-- **Its total degree is at most `2N - 1`.** (At `N = 0` both sides are 0.)
    Proof: `MvPolynomial.totalDegree_mul`; the product has degree `≤ N`
    (`MvPolynomial.totalDegree_finsetProd`, each factor `≤ 1` by `totalDegree_add`,
    `totalDegree_C`, `totalDegree_X`, `totalDegree_mul`); the fingerprint has degree `≤ N - 1`
    (`PermutationFingerprint.totalDegree_polynomial_le`). -/
theorem totalDegree_badPoly_le (v : U → F) (ι : U ↪ F) (τ : Equiv.Perm U) :
    (badPoly v ι τ).totalDegree ≤ 2 * Fintype.card U - 1 := by
  sorry

open Classical in
/-- **The count of bad challenges** in `S × S`, for any finite set `S` of field elements.
    Proof: `MvPolynomial.schwartz_zippel_totalDegree (badPoly_ne_zero hv) S` with `n = 2`
    reads `#{f ∈ piFinset fun _ ↦ S | eval f p = 0} / #S ^ 2 ≤ p.totalDegree / #S`; clear the
    denominators (trivial if `S = ∅`); move from `Fin 2 → F` to `F × F` along `finTwoArrowEquiv`
    (`Finset.card_bij`); `eval_badPoly`, `mul_eq_zero`, `Finset.prod_eq_zero_iff`. -/
theorem card_bad_pairs_le {v : U → F} {ι : U ↪ F} {τ : Equiv.Perm U} (hv : v ∘ τ ≠ v)
    (S : Finset F) :
    #{p ∈ S ×ˢ S | AffineFactorBadChallenge.BadChallenge v ι p.1 p.2 ∨
        PermutationFingerprint.fingerprint v ι τ p.1 p.2 = 0} ≤
      (2 * Fintype.card U - 1) * #S := by
  sorry

end Count
```

Probability corollary in ArkLib's notation, for the uniform challenge on all of `F`
(one line from two existing sorry-free ArkLib lemmas, by the union bound `prEvent_or_le`, which
VCVio uses in `VCVio/Schemes/PointerChainPuzzle/Bad.lean:833`):

```lean
open scoped ProbabilityTheory NNReal ENNReal in
/-- A uniform pair of challenges is bad with probability at most `(2N - 1)/|F|`.
    Proof: `prEvent_or_le`, then `AffineFactorBadChallenge.prob_badChallenge_le` (`N/|F|`) and
    `PermutationFingerprint.prob_fingerprint_eq_zero_le` (`(N-1)/|F|`); `N ≥ 1` since `hv`. -/
theorem prob_bad_pair_le {U : Type} [Fintype U] [DecidableEq U] [Fintype F] [SampleableType F]
    {v : U → F} {ι : U ↪ F} {τ : Equiv.Perm U} (hv : v ∘ τ ≠ v) :
    Pr{let r ← $ᵗ (F × F)}[AffineFactorBadChallenge.BadChallenge v ι r.1 r.2 ∨
        PermutationFingerprint.fingerprint v ι τ r.1 r.2 = 0] ≤
      (((2 * Fintype.card U - 1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0) := by
  sorry
```

### 5.5 The soundness lemma

```lean
open Classical in
/-- **Soundness of the permutation argument, on the rows.**

    In words: fix the columns' values `v`, and a key whose sigma polynomials take the value
    `label (τ c)` on each usable cell `c`, where the permutation `τ` joins the cells of each copy
    constraint. If some copy constraint is false, then among the pairs `(β, γ)` of a finite set
    `S`, at most `(2·m·u - 1)·|S|` admit products `Z` that satisfy the four families of
    identities on the rows.

    Not vacuous: `exists_rowIdentities` (§5.7) gives `Z` for a satisfied relation, and
    `rowIdentities_of_zero_first_row` shows the left-hand set is not empty in general.

    Proof:
    1. `hv` with `copySatisfied_of_invariant hτ` (contrapositive) gives `v ∘ τ ≠ v`.
    2. By `RowIdentities.bad_or_fingerprint (cellEmb hlab) τ hK`, the set on the left is
       contained in the set of `card_bad_pairs_le` (`Finset.card_le_card`,
       `Finset.monotone_filter_right`).
    3. `card_bad_pairs_le`, and `Fintype.card (Cell m u) = m * u` (`Fintype.card_prod`,
       `Fintype.card_fin`). -/
theorem perm_sound_rows {n m u ℓ K : ℕ} {ω δ : F} (hlab : LabelsOk n m u ω δ)
    (hK : m ≤ K * ℓ) (τ : Equiv.Perm (Cell m u)) (E : List (Cell m u × Cell m u))
    (hτ : Joins τ E) (v : Cell m u → F) (hv : ¬ CopySatisfied E v) (S : Finset F) :
    #{p ∈ S ×ˢ S | ∃ Z : ℕ → ℕ → F,
        RowIdentities ℓ m u K v (fun c => cellLabel δ ω (τ c)) (cellLabel δ ω) p.1 p.2 Z} ≤
      (2 * (m * u) - 1) * #S := by
  sorry
```

Knowledge-soundness reading: the extractor has nothing to do for this argument. The witness is
the table of column values, extracted (in the AGM) from the advice commitments before `β, γ`;
the lemma says that if that table violates a copy constraint, the prover passes with few
challenges. This is exactly the shape of ArkLib's
`Plonk.GrandProduct.oracleVerifier_rbrKnowledgeSoundnessWith`
(`L/ArkLib/ArkLib/ProofSystem/Plonk/GrandProduct/Security.lean:69-97`): extractor
`extractIn _ w := w`, knowledge state after the challenge "`∃ Z`, the output relation holds",
round error `(3n - 1)/|F|`. For this fork the same construction gives round error
`(2·m·u - 1)/|F|` for the challenge round `(β, γ)`, with `relIn` the copy relation and state
function `∃ Z, RowIdentities …`.

### 5.6 The polynomial-side predicate, and the two bridges

```lean
/-- **The polynomials of the argument**: the permutation columns, the sigma polynomials, and the
    products (indexed by `ℕ`; only `z a` for `a < K` is used). -/
structure PermPolys (F : Type) [Field F] (m : ℕ) where
  col : Fin m → F[X]
  sigma : Fin m → F[X]
  z : ℕ → F[X]

/-- The Lagrange polynomial of row `r` on the domain of `ω`: 1 at `ω^r`, 0 at the other rows.
    (Shared with the lookup and trash arguments; belongs in a common file.) -/
noncomputable def lag (ω : F) (n r : ℕ) : F[X] :=
  Lagrange.basis (Finset.range n) (fun i => ω ^ i) r

/-- `1 - (l_last + l_blind)`: 1 on the usable rows, 0 on row `u` and the blinding rows. -/
noncomputable def lActive (ω : F) (n u : ℕ) : F[X] :=
  1 - (lag ω n u + ∑ r ∈ Finset.Ico (u + 1) n, lag ω n r)

section Identities
variable {m : ℕ} (ω δ : F) (n b ℓ K : ℕ) (β γ : F) (P : PermPolys F m)

/-- (P1) `l_0 · (1 - z_0)` (`permutation.rs:206-209`). -/
noncomputable def idStart : F[X] := lag ω n 0 * (1 - P.z 0)

/-- (P2) `(z² - z) · l_last` for the last product (`permutation.rs:212-215`). -/
noncomputable def idLast : F[X] :=
  (P.z (K - 1) * P.z (K - 1) - P.z (K - 1)) * lag ω n (n - (b + 1))

/-- (P3) `(z_a - z_{a-1}(ω^{-(b+1)} X)) · l_0` (`permutation.rs:218-229`; the point is
    `rotate_omega(x, -(b+1))`, `permutation/verifier.rs:152`). -/
noncomputable def idLink (a : ℕ) : F[X] :=
  (P.z a - (P.z (a - 1)).comp (C (ω⁻¹ ^ (b + 1)) * X)) * lag ω n 0

/-- (P4) the product rule of set `a` (`permutation.rs:235-281`). -/
noncomputable def idProduct (a : ℕ) : F[X] :=
  ((P.z a).comp (C ω * X) * ∏ j ∈ chunk ℓ m a, (P.col j + C β * P.sigma j + C γ) -
      P.z a * ∏ j ∈ chunk ℓ m a, (P.col j + C (β * δ ^ (j : ℕ)) * X + C γ)) *
    lActive ω n (n - (b + 1))

/-- **The identity polynomials of the permutation argument, in the order the verifier folds
    them** (`Exec/Permutation.lean:422`): start, end, the links, the product rules. None when
    there is no product. -/
noncomputable def permIdentities : List F[X] :=
  if K = 0 then [] else
    [idStart ω n P, idLast ω n b K P] ++
      (List.range (K - 1)).map (fun i => idLink ω n b P (i + 1)) ++
      (List.range K).map (idProduct ω δ n b ℓ β γ P)

end Identities

/-- A polynomial vanishes on the rows. (Equivalent to `X ^ n - 1 ∣ q` when `ω` has order `n`:
    `Polynomial.X_pow_sub_one_eq_prod`, `Polynomial.pairwise_coprime_X_sub_C`,
    `Finset.prod_dvd_of_coprime`, `Polynomial.dvd_iff_isRoot`. That equivalence belongs to the
    vanishing argument, shared by all arguments.) -/
def VanishesOnDomain (ω : F) (n : ℕ) (q : F[X]) : Prop := ∀ r < n, q.eval (ω ^ r) = 0

/-- **Bridge 1: the polynomial identities on the domain are the row identities.** An
    equivalence, so it serves both directions.
    Proof: evaluate each identity at each `ω^r`, `r < n`. `Lagrange.eval_basis_self` and
    `Lagrange.eval_basis_of_ne` with `IsPrimitiveRoot.injOn_pow` (or `pow_inj`) give
    `lag`'s values, hence `lActive` is 1 for `r < u` and 0 for `u ≤ r < n`.
    `Polynomial.eval_comp`: `(z.comp (C ω * X)).eval (ω^r) = z.eval (ω^(r+1))`, and
    `(z.comp (C (ω⁻¹^(b+1)) * X)).eval 1 = z.eval (ω^u)` because `ω^u · ω^(b+1) = ω^n = 1`.
    `Polynomial.eval_prod` for the products. `hb` gives `0 < u < n`, so the rows `0` and `u`
    are different. -/
theorem vanishes_iff_rowIdentities {m n b ℓ K : ℕ} {ω δ β γ : F} (hω : IsPrimitiveRoot ω n)
    (hb : b + 1 < n) (P : PermPolys F m) :
    (∀ q ∈ permIdentities ω δ n b ℓ K β γ P, VanishesOnDomain ω n q) ↔
      RowIdentities ℓ m (n - (b + 1)) K
        (fun c => (P.col c.1).eval (ω ^ (c.2 : ℕ)))
        (fun c => (P.sigma c.1).eval (ω ^ (c.2 : ℕ)))
        (cellLabel δ ω) β γ (fun a t => (P.z a).eval (ω ^ t)) := by
  sorry

open Classical in
/-- **Soundness of the permutation argument, on polynomials** (the form the polynomial-IOP layer
    uses). The columns and the sigma polynomials are fixed; the products are chosen after the
    challenges. `hσ` is the conjunct of `KeyOf` for the permutation.
    Proof: `vanishes_iff_rowIdentities`, rewrite the sigma values with `hσ`, `perm_sound_rows`. -/
theorem perm_sound_polys {n m b ℓ K : ℕ} {ω δ : F} (hb : b + 1 < n)
    (hlab : LabelsOk n m (n - (b + 1)) ω δ) (hK : m ≤ K * ℓ)
    (col sigma : Fin m → F[X]) (τ : Equiv.Perm (Cell m (n - (b + 1))))
    (hσ : ∀ c : Cell m (n - (b + 1)), (sigma c.1).eval (ω ^ (c.2 : ℕ)) = cellLabel δ ω (τ c))
    (E : List (Cell m (n - (b + 1)) × Cell m (n - (b + 1)))) (hτ : Joins τ E)
    (hv : ¬ CopySatisfied E (fun c => (col c.1).eval (ω ^ (c.2 : ℕ)))) (S : Finset F) :
    #{p ∈ S ×ˢ S | ∃ z : ℕ → F[X],
        ∀ q ∈ permIdentities ω δ n b ℓ K p.1 p.2 ⟨col, sigma, z⟩, VanishesOnDomain ω n q} ≤
      (2 * (m * (n - (b + 1))) - 1) * #S := by
  sorry
```

Bridge 2, to the executable function. `IdIn`, `permArgOf`, `permVals` are the repository's
(`Proofs/Algebra/Stages/Quotient.lean:78`, `Stages/QuotientFamilies.lean:54-114`); the field
names of `SetEvaluated` are `permutationProductEval`, `permutationProductNextEval`,
`permutationProductLastEval` (`Exec/Permutation.lean:103-122`).

```lean
/-- **Bridge 2: on openings of polynomials, `Permutation.expressions` returns the values at `x`
    of the identity polynomials, in order.**
    Hypotheses: the shape conditions of `perm_expressions`
    (`Proofs/Algebra/Stages/Quotient/PermRef.lean:158`); every scalar is the stated evaluation.
    Proof: `perm_expressions` turns the left side into `permVals (permArgOf a cs deg δ)`; unfold
    `permBoundary`, `permLinks`, `PermArg.setVal`, and compare term by term with
    `permIdentities … |>.map (·.eval x)` using `Polynomial.eval_mul`, `eval_sub`, `eval_add`,
    `eval_prod`, `eval_comp`, `eval_C`, `eval_X` (`ring` closes each term). -/
theorem expressions_eq_eval {q : ℕ} [Fact (Nat.Prime q)] {cs : ConstraintSystem (Fr q)}
    {deg n b K : ℕ} {ω δ : Fr q} (a : IdIn (Fr q))
    (P : PermPolys (Fr q) cs.permutation.columns.size)
    (h0 : 0 < deg - 2)
    (hK : K = Permutation.numChunksOf cs.permutation.columns.size (deg - 2))
    (hcol : ∀ j : Fin cs.permutation.columns.size,
      Permutation.columnEval cs cs.permutation.columns[j] a.advice a.fixed a.inst =
        .ok ((P.col j).eval a.x))
    (hsig : a.sigma = Array.ofFn fun j => (P.sigma j).eval a.x)
    (hsets : a.sets = Array.ofFn (n := K) fun s =>
      { permutationProductEval := (P.z s).eval a.x
        permutationProductNextEval := (P.z s).eval (ω * a.x)
        permutationProductLastEval :=
          if (s : ℕ) + 1 < K then some ((P.z s).eval (ω⁻¹ ^ (b + 1) * a.x)) else none })
    (hl0 : a.l0 = (lag ω n 0).eval a.x)
    (hlLast : a.lLast = (lag ω n (n - (b + 1))).eval a.x)
    (hlBlind : a.lBlind = ∑ r ∈ Finset.Ico (n - b) n, (lag ω n r).eval a.x) :
    Permutation.expressions cs deg a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst
        a.l0 a.lLast a.lBlind a.beta a.gamma a.x δ =
      .ok ((permIdentities ω δ n b (deg - 2) K a.beta a.gamma P).map (·.eval a.x)).toArray := by
  sorry
```

The three Lagrange hypotheses are discharged once for the whole verifier by a lemma of the shape
"`lagrangeTriple` returns `⟨L_u(x), Σ_{r>u} L_r(x), L_0(x)⟩` when `x^n ≠ 1`", from
`Entry.lagrangeTriple_eq` (`Proofs/Algebra/Stages/Entry/Lagrange.lean:172`) and the closed form

```lean
/-- The Lagrange polynomial of a root of unity, away from the domain:
    `L_r(x) = (x^n - 1) · n⁻¹ · ω^r / (x - ω^r)` — the repository's `lagValueT k x (ω^r)`
    (`Proofs/Algebra/Stages/Early.lean:136`).
    Proof: `(X^n - 1) = (X - C (ω^r)) * g` with `g = Σ_{i<n} C (ω^(r(n-1-i))) * X^i`
    (`Polynomial.eval_geom_sum`-style computation, or `mul_geom_sum`); `g.eval (ω^r) = n·ω^(-r)`;
    so `C (ω^r / n) * g` has degree `< n` and agrees with `Lagrange.basis` on the `n` nodes:
    `Polynomial.eq_of_degrees_lt_of_eval_finset_eq`. -/
theorem lag_eval {ω : F} {n r : ℕ} (hω : IsPrimitiveRoot ω n) (hr : r < n) (hn : (n : F) ≠ 0)
    {x : F} (hx : x ^ n ≠ 1) :
    (lag ω n r).eval x = (x ^ n - 1) * (n : F)⁻¹ * ((x - ω ^ r)⁻¹ * ω ^ r) := by
  sorry
```

(I did not find this closed form in Mathlib; it has to be proved once. An alternative that avoids
`Lagrange.basis` is to *define* `lag` as `C (ω^r / n) * g` and prove its values on the nodes.)

### 5.7 The completeness direction

"Verifier-side completeness" (decision 3) for this block is `expressions_eq_eval` together with
the `←` direction of `vanishes_iff_rowIdentities` and the divisibility remark at
`VanishesOnDomain`: if the polynomials satisfy the identities and the scalars are their openings,
the block's values are the evaluations of multiples of `X^n - 1`. Two more lemmas make sure the
hypothesis "polynomials satisfying the identities" is not empty, and say exactly when.

```lean
/-- **The products exist when the relation holds and no permuted-side factor vanishes.** They end
    at 1.
    Proof: define `Z` by recursion: `Z 0 0 = 1`, `Z (a+1) 0 = Z a u`,
    `Z a (t+1) = Z a t * N a t / Q a t` (`N`, `Q` the two products of `step`; ArkLib's
    `CyclicProduct.ratioPrefix` is this recursion for one set). `step` holds by
    `div_mul_cancel₀` since `Q a t ≠ 0` (`Finset.prod_ne_zero_iff`, `hgood`). The end value is
    `B / A` by `RowIdentities.telescope`, and `A = B` by
    `PermutationFingerprint.products_eq_of_invariant` (`Equiv.prod_comp`), `A ≠ 0`.
    The hypothesis `hgood` cannot be dropped: see (C3) of §4. -/
theorem exists_rowIdentities {ℓ m u K : ℕ} {v : Cell m u → F} {β γ : F} (ι : Cell m u ↪ F)
    (τ : Equiv.Perm (Cell m u)) (hK : m ≤ K * ℓ) (hv : v ∘ τ = v)
    (hgood : ¬ AffineFactorBadChallenge.BadChallenge v (fun c => ι (τ c)) β γ) :
    ∃ Z : ℕ → ℕ → F, RowIdentities ℓ m u K v (fun c => ι (τ c)) ι β γ Z ∧
      (0 < K → Z (K - 1) u = 1) := by
  sorry

/-- Row values are the values of polynomials of degree `< n`.
    Proof: `Lagrange.interpolate (Finset.range n) (fun i => ω ^ i) (fun t => Z a t)`,
    `Lagrange.eval_interpolate_at_node`, `Lagrange.degree_interpolate_lt`. -/
theorem exists_polys_of_rows {n u : ℕ} {ω : F} (hω : IsPrimitiveRoot ω n) (hu : u < n)
    (Z : ℕ → ℕ → F) :
    ∃ z : ℕ → F[X], (∀ a, (z a).degree < n) ∧ ∀ a, ∀ t ≤ u, (z a).eval (ω ^ t) = Z a t := by
  sorry

/-- **The second term of the bound is not slack**: whatever the table and the sigma values, if
    one identity-side factor of the first row of the first set vanishes, the products "1 on the
    first row of the first set, 0 everywhere else" satisfy every identity. So for every table
    and every `β` there is a `γ` that lets a false copy claim through.
    Proof: `start`: `rfl`. `last`: `0 * 0 = 0` since `u ≠ 0`. `link`: both sides 0. `step` at
    `(0, 0)`: the right product has the zero factor (`Finset.prod_eq_zero hj h0`), the left side
    has `Z 0 1 = 0`. Other steps: `0 = 0`. -/
theorem rowIdentities_of_zero_first_row {ℓ m u K : ℕ} {v sg lab : Cell m u → F} {β γ : F}
    (hu : 0 < u) (j₀ : Fin m) (hj : j₀ ∈ chunk ℓ m 0)
    (h0 : v (j₀, ⟨0, hu⟩) + β * lab (j₀, ⟨0, hu⟩) + γ = 0) :
    RowIdentities ℓ m u K v sg lab β γ (fun a t => if a = 0 ∧ t = 0 then 1 else 0) := by
  sorry
```

### 5.8 What `KeyOf` and the well-formedness predicate must contain for this argument

```lean
/-- The part of `KeyOf circuit vk` that the permutation argument uses (sketch; `commit` is the
    KZG commitment of the layer below, `colPoly` the circuit's column polynomials). -/
structure KeyOfPermutation … : Prop where
  /-- One sigma commitment per permutation column (`CountsAgree`, `Spec/Schedule.lean:216`). -/
  count : vk.permutation.commitments.size = vk.cs.permutation.columns.size
  /-- Each is the commitment of a polynomial of degree `< n` … -/
  sigma_commit : ∀ j, vk.permutation.commitments[j] = commit (sigma j) ∧ (sigma j).degree < n
  /-- … that carries the permuted labels on the usable rows. -/
  sigma_rows : ∀ c : Cell m u, (sigma c.1).eval (ω ^ (c.2 : ℕ)) = cellLabel δ ω (τ c)
  /-- The permutation joins the circuit's copy constraints. -/
  joins : Joins τ circuit.copies
  /-- (completeness direction only) and nothing else. -/
  joinsOnly : JoinsOnly τ circuit.copies
```

plus, in the well-formedness predicate of the verifying key (all decidable, all already present
in some form in `Supported`, `formal/Midfall/Spec/Supported.lean:297-397`): `0 < vk.csDegree - 2`;
`PermutationRead vk.cs`; `vk.cs.blindingFactors = .ok b ∧ b + 1 < 2 ^ vk.domain.k`; the domain
facts (`domainOk_facts`); `LabelsOk` for `delta` (from `RustConstants.delta` and
`frDelta_labelsOk`); and the new condition "no permutation column is the fixed column of a simple
selector" (§3.1).

## 6. Mathlib / ArkLib / repository facts

All names below were found by `grep` at the pinned revisions (`formal/lakefile`: mathlib
`fc4f59e5…`, ArkLib `608f550b…`, Lean v4.36.0). Paths are under `L/mathlib/Mathlib/` unless
said otherwise. "Found" means the declaration is there with that name; I did not elaborate any
statement.

### 6.1 Mathlib

Roots of unity, orders

| name | file:line | used for |
|---|---|---|
| `IsPrimitiveRoot` (structure: `pow_eq_one`, `dvd_of_pow_eq_one`) | `RingTheory/RootsOfUnity/PrimitiveRoots.lean:63-65` | `ω` |
| `IsPrimitiveRoot.mk_of_lt` | `…/PrimitiveRoots.lean:107` | from `orderExactly` |
| `IsPrimitiveRoot.iff (hk : 0 < k) : IsPrimitiveRoot ζ k ↔ ζ ^ k = 1 ∧ ∀ l, 0 < l → l < k → ζ ^ l ≠ 1` | `…/PrimitiveRoots.lean:220` | `orderExactly.isPrimitiveRoot` (same shape as `orderExactly`) |
| `IsPrimitiveRoot.pow_eq_one_iff_dvd` | `…:122` | |
| `IsPrimitiveRoot.pow_ne_one_of_pos_of_lt` | `…:132` | |
| `IsPrimitiveRoot.pow_inj (h) ⦃i j⦄ (hi : i < k) (hj : j < k) (H : ζ ^ i = ζ ^ j) : i = j` | `…:138` | rows distinct |
| `IsPrimitiveRoot.injOn_pow` | `…:270` | `Set.InjOn` for `Lagrange.eval_basis_self` |
| `IsPrimitiveRoot.eq_orderOf` | `…:217` | |
| `IsPrimitiveRoot.zpow_eq_one_iff_dvd` | `…:355` | `ω^{-(b+1)} = ω^u` |
| `IsPrimitiveRoot.eq_pow_of_pow_eq_one` | `…:572` | converse of label injectivity (`δ^i ∈ H`) |
| `IsPrimitiveRoot.card_nthRootsFinset` | `…:695` | |
| `Polynomial.X_pow_sub_one_eq_prod (hpos : 0 < n) (h : IsPrimitiveRoot ζ n) : X ^ n - 1 = ∏ ζ ∈ nthRootsFinset n (1 : R), (X - C ζ)` | `RingTheory/Polynomial/Cyclotomic/Basic.lean:118` | vanishing ⇔ divisibility |
| `orderOf_dvd_of_pow_eq_one` | `GroupTheory/OrderOfElement.lean:270` | `LabelsOk.of_coprime` |
| `orderOf_dvd_iff_pow_eq_one` | `…/OrderOfElement.lean:274` | |
| `orderOf_eq_iff` | `…/OrderOfElement.lean:226` | |
| `pow_eq_pow_iff_modEq` | `…/OrderOfElement.lean:600` | |
| `ZMod.pow_card_sub_one_eq_one` | `FieldTheory/Finite/Basic.lean:579` | `frDelta ^ rOddPart = 1` |
| `ZMod.orderOf_dvd_card_sub_one` | `FieldTheory/Finite/Basic.lean:593` | |
| `Nat.Coprime.dvd_of_dvd_mul_right (H1 : Coprime k n) (H2 : k ∣ m * n) : k ∣ m` | Lean core, `Init/Data/Nat/Coprime.lean:38` (toolchain v4.36.0) | `LabelsOk.of_coprime` |

Schwartz–Zippel and multivariate degrees

| name | file:line |
|---|---|
| `MvPolynomial.schwartz_zippel_totalDegree {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) : #{f ∈ piFinset fun _ ↦ S | eval f p = 0} / (#S ^ n : ℚ≥0) ≤ p.totalDegree / #S` (`R` a commutative domain with decidable equality) | `Algebra/MvPolynomial/SchwartzZippel.lean:192` |
| `MvPolynomial.schwartz_zippel_sup_sum`, `schwartz_zippel_sum_degreeOf` (sharper, per-variable sets) | `…/SchwartzZippel.lean:72`, `:179` |
| `MvPolynomial.totalDegree_C`, `totalDegree_X`, `totalDegree_add`, `totalDegree_mul` | `Algebra/MvPolynomial/Degrees.lean:456`, `:468`, `:473`, `:502` |
| `MvPolynomial.totalDegree_finsetProd` (note the spelling; there is no `totalDegree_finset_prod`) | `…/Degrees.lean:540` |
| `MvPolynomial.totalDegree_multiset_prod` | `…/Degrees.lean:536` |
| `MvPolynomial.totalDegree_sub`, `totalDegree_sub_C_le` | `Algebra/MvPolynomial/CommRing.lean:218`, `:225` |
| `MvPolynomial.totalDegree_mul_of_isDomain` | `Algebra/MvPolynomial/NoZeroDivisors.lean:77` |
| `MvPolynomial.eval_prod` | `Algebra/MvPolynomial/Eval.lean:298` |
| `Fintype.piFinset` | `Data/Fintype/Pi.lean:31` |
| `Fintype.card_piFinset` | `Data/Fintype/BigOperators.lean:126` |
| `finTwoArrowEquiv (α) : (Fin 2 → α) ≃ α × α` | `Logic/Equiv/Fin/Basic.lean:50` |

Univariate polynomials

| name | file:line |
|---|---|
| `Polynomial.eval_prod` | `Algebra/Polynomial/Eval/Defs.lean:670` |
| `Polynomial.eval_comp` | `Algebra/Polynomial/Eval/Defs.lean:625` |
| `Polynomial.eval_geom_sum` | `Algebra/Polynomial/Eval/Defs.lean:698` |
| `Polynomial.card_roots'`, `card_roots_sub_C` | `Algebra/Polynomial/Roots.lean:77`, `:82` |
| `Polynomial.dvd_iff_isRoot : X - C a ∣ p ↔ IsRoot p a` | `Algebra/Polynomial/Div.lean:627` |
| `Polynomial.pairwise_coprime_X_sub_C` | `Algebra/Polynomial/RingDivision.lean:302` |
| `Finset.prod_dvd_of_coprime` | `RingTheory/Coprime/Lemmas.lean:101` |
| `Polynomial.natDegree_prod_le`, `natDegree_mul_le`, `natDegree_sub_le`, `natDegree_comp_le` | `Algebra/Polynomial/BigOperators.lean:137`, `Degree/Defs.lean:466`, `:530`, `Degree/Lemmas.lean:33` |
| `Polynomial.natDegree_X_add_C`, `monic_X_add_C`, `monic_prod_of_monic` | `Degree/Operations.lean:609`, `Monic.lean:84`, `:291` |
| `Lagrange.basis (s : Finset ι) (v : ι → F) (i : ι) : F[X]` | `LinearAlgebra/Lagrange.lean:198` |
| `Lagrange.eval_basis_self (hvs : Set.InjOn v s) (hi : i ∈ s)`, `eval_basis_of_ne (hij : i ≠ j) (hj : j ∈ s)` | `…/Lagrange.lean:226`, `:235` |
| `Lagrange.interpolate`, `eval_interpolate_at_node`, `degree_interpolate_lt`, `eq_interpolate_of_eval_eq` | `…/Lagrange.lean:298`, `:318`, `:335`, `:366` |
| `Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero`, `eq_of_degrees_lt_of_eval_finset_eq` | `…/Lagrange.lean:47`, `:64` |
| `geom_sum_mul (x) (n) : (∑ i ∈ range n, x ^ i) * (x - 1) = x ^ n - 1`, `Commute.mul_geom_sum₂` | `Algebra/Ring/GeomSum.lean:233`, `:195` |

Big operators, finite sets

| name | file:line |
|---|---|
| `Finset.prod_range_succ`, `prod_range_succ_comm` | `Algebra/BigOperators/Group/Finset/Basic.lean:560`, `:555` |
| `Finset.prod_mul_distrib` | `…/Finset/Basic.lean:310` |
| `Finset.prod_fiberwise_of_maps_to`, `prod_fiberwise_eq_prod_filter` | `…/Finset/Basic.lean:264`, `:248` |
| `Finset.prod_comp` | `…/Finset/Basic.lean:730` |
| `Equiv.prod_comp (e : ι ≃ κ) (g : κ → M) : ∏ i, g (e i) = ∏ i, g i` | `Algebra/BigOperators/Group/Finset/Defs.lean:743` |
| `Finset.prod_equiv`, `Fintype.prod_equiv`, `Finset.prod_bij` | `…/Finset/Defs.lean:537`, `:735`, `:457` |
| `Finset.prod_product`, `prod_comm`, `prod_finset_product` | `Algebra/BigOperators/Group/Finset/Sigma.lean:79`, `:120`, `:50` |
| `Fintype.prod_prod_type` | `Data/Fintype/BigOperators.lean:276` |
| `Fin.prod_univ_eq_prod_range`, `Finset.prod_range` | `Data/Fintype/BigOperators.lean:229`, `Algebra/BigOperators/Fin.lean:39` |
| `Finset.prod_eq_zero_iff`, `prod_ne_zero_iff`, `prod_eq_zero` | `Algebra/BigOperators/GroupWithZero/Finset.lean:57`, `:63`, `:33` |
| `Finset.card_product` | `Data/Finset/Prod.lean:141` |
| `Finset.card_le_card`, `card_filter_le`, `card_image_le`, `card_bij`, `card_union_le`, `card_le_card_of_injOn` | `Data/Finset/Card.lean:66`, `:278`, `:233`, `:356`, `:590`, `:430` |
| `Finset.filter_or`, `monotone_filter_right`, `filter_subset_filter` | `Data/Finset/Basic.lean:379`, `Data/Finset/Filter.lean:191`, `:185` |
| `Finset.card_biUnion_le` | `Algebra/BigOperators/Group/Finset/Basic.lean:1008` |
| `Finset.univ_eq_empty` | `Data/Finset/BooleanAlgebra.lean:75` |
| `Fintype.card_prod`, `Fintype.card_fin` | `Data/Fintype/Prod.lean:55`, `Data/Fintype/Card.lean:496` |
| `Nat.div_lt_of_lt_mul {m n k} (h : m < n * k) : m / n < k` | Lean core, `Init/Data/Nat/Mod.lean:50` |

Permutations, relations, groups

| name | file:line |
|---|---|
| `Equiv.Perm.SameCycle (f) (x y) : Prop := ∃ i : ℤ, (f ^ i) x = y` | `GroupTheory/Perm/Cycle/Basic.lean:53` |
| `SameCycle.refl`, `.symm`, `.trans`, `sameCycle_apply_left`, `sameCycle_apply_right`, `sameCycle_zpow_left`, `sameCycle_zpow_right` | `…/Cycle/Basic.lean:57`, `:66`, `:73`, `:114`, `:119`, `:131`, `:135` |
| `SameCycle.exists_pow_eq'`, `SameCycle.exists_pow_eq` (natural-number powers on a finite type) | `…/Cycle/Basic.lean:183`, `…/Cycle/Factors.lean:318` |
| `Equiv.Perm.subtypePerm` | `Algebra/Group/End.lean:366` |
| `Relation.EqvGen` (constructors `rel`, `refl`, `symm`, `trans`), `Relation.EqvGen.mono`, `Equivalence.eqvGen_iff` | `Logic/Relation.lean:405`, `:828`, `:1000` |
| `Int.induction_on` | `Data/Int/Init.lean:75` |
| `zpow_add_one`, `zpow_sub_one` | `Algebra/Group/Basic.lean:809`, `:818` |
| `mul_left_cancel₀`, `div_mul_cancel₀` | `Algebra/GroupWithZero/Defs.lean:56`, `Algebra/GroupWithZero/Units/Basic.lean:339` |

Not in Mathlib as far as I could find: the closed form of the Lagrange basis on a group of roots
of unity (`lag_eval` of §5.6), and "vanishes on the `n`-th roots of unity ⇔ divisible by
`X^n - 1`" as one lemma (it is assembled from the four names given at `VanishesOnDomain`).

### 6.2 ArkLib (`L/ArkLib/ArkLib/`), pinned revision

Each file listed has no occurrence of the string `sorry` (`grep -c sorry` = 0). I could not run
`#print axioms`, so **the absence of `sorry` in the transitive closure is not checked** for the
probability statements (they depend on VCVio's `Pr{…}[…]`, `SampleableType`); the purely
algebraic ones import only Mathlib-level material.

| name | file | statement (as in the file) |
|---|---|---|
| `PermutationFingerprint.fingerprint` | `Data/Polynomial/PermutationFingerprint.lean` | `(W : U → R) (ι : U ↪ R) (σ : Equiv.Perm U) (β γ : R) : R := (∏ u, (W u + β * ι u + γ)) - ∏ u, (W u + β * ι (σ u) + γ)` |
| `PermutationFingerprint.polynomial` | same | the same expression in `MvPolynomial (Fin 2) R`, `β = X 0`, `γ = X 1` |
| `PermutationFingerprint.eval_polynomial` | same | `eval r (polynomial W ι σ) = fingerprint W ι σ (r 0) (r 1)` |
| `PermutationFingerprint.products_eq_of_invariant` | same, `:50` | `(hW : W ∘ σ = W) (β γ) : (∏ u, (W u + β * ι u + γ)) = ∏ u, (W u + β * ι (σ u) + γ)` |
| `PermutationFingerprint.fingerprint_eq_zero` | same, `:58` | completeness of the fingerprint |
| `PermutationFingerprint.totalDegree_polynomial_le` | same | `(polynomial W ι σ).totalDegree ≤ Fintype.card U - 1` |
| `PermutationFingerprint.invariant_of_polynomial_eq_zero` | same | `(h : polynomial W ι σ = 0) : W ∘ σ = W` (over a field) |
| `PermutationFingerprint.polynomial_ne_zero` | same | `(hW : W ∘ σ ≠ W) : polynomial W ι σ ≠ 0` |
| `PermutationFingerprint.invariant_iff_fingerprint_eq_zero` | same | `W ∘ σ = W ↔ ∀ β γ, fingerprint W ι σ β γ = 0` |
| `PermutationFingerprint.prob_fingerprint_eq_zero_le` | same | `Pr{let r ← $ᵗ (F × F)}[fingerprint W ι σ r.1 r.2 = 0] ≤ ((Fintype.card U - 1 : ℕ) : ℝ≥0) / Fintype.card F` |
| `totalDegree_prod_add_C_sub_prod_le`, `totalDegree_sub_permuted_prod_le` | `Data/Polynomial/PermutationFingerprintDegree.lean` | the degree drop of the difference of two products with the same top part |
| `AffineFactorBadChallenge.BadChallenge` | `Data/Polynomial/AffineFactorBadChallenge.lean` | `(W label : U → F) (β γ : F) : Prop := ∃ u, W u + β * label u + γ = 0` |
| `AffineFactorBadChallenge.factor_eq_zero_iff`, `existsUnique_bad_gamma` | same | one bad `γ` per factor and `β` |
| `AffineFactorBadChallenge.prob_badChallenge_le` | same, `:65` | `Pr{let r ← $ᵗ (F × F)}[BadChallenge W label r.1 r.2] ≤ ((Fintype.card U : ℕ) : ℝ≥0) / Fintype.card F` |
| `CyclicProduct.prefix_invariant` | `Data/Finset/CyclicProduct.lean` | `(N Q z : ℕ → R) (n : ℕ) (h0 : z 0 = 1) (hstep : ∀ i < n, z (i + 1) * Q i = z i * N i) {i : ℕ} (hi : i ≤ n) : z i * (∏ j ∈ Finset.range i, Q j) = ∏ j ∈ Finset.range i, N j` (`R` a commutative monoid) |
| `CyclicProduct.products_eq` | same | needs `z n = 1`: the cyclic case, **not** this fork's |
| `CyclicProduct.ratioPrefix`, `ratioPrefix_recurrence`, `ratioPrefix_end` | same | the honest products of one set (for `exists_rowIdentities`) |

Fit of ArkLib's own Plonk grand product (`ProofSystem/Plonk/GrandProduct/{Data,Reduction,Completeness,Security}.lean`,
`Accumulator/Basic.lean`, `Relation/PermutationFingerprint.lean`, `Encoding/Domain.lean`,
`ConstraintSystem/Plonk.lean`): it is GWC19's argument for three wires — cyclic over the whole
domain (`Z(1) = 1`, `Z(ωx)·Q(x) = Z(x)·N(x)` on all of `H`), labels with two coset shifts
(`CosetLabels`), no blinding rows, one product, error `(3n - 1)/|F|`
(`Plonk.GrandProduct.oracleVerifier_rbrKnowledgeSoundnessWith`, `GrandProduct/Security.lean:69-97`;
`oracleVerifier_rbrKnowledgeSoundness`, `:100-105`). Not reusable as it is: this fork needs
(a) `m` columns with labels `δ^j ω^r`, (b) products over `u < n` rows with the `{0,1}` end,
(c) several linked products, (d) the extra bad event. **Reusable as a template**: the round-by-round
structure (extractor `extractIn _ w := w`; knowledge state "∃ accumulator, output relation";
the challenge-round bound by `prEvent_mono` into the fingerprint bound).

VCVio: `prEvent_or_le` (`L/VCVio/VCVio/EvalDist/ProbabilityBounds.lean:68`),
`SampleableType.prEvent_uniformSample` (`L/VCVio/VCVio/OracleComp/Constructions/SampleableType/Measure.lean:89`),
`prEvent_eval_eq_zero_univ_le_div` (`L/VCVio/VCVio/OracleComp/Constructions/SampleableType/SchwartzZippel.lean:62`:
a non-zero `MvPolynomial ι F` of total degree `≤ d` vanishes at a uniform point with probability
`≤ d / Fintype.card F`; file has no `sorry`). With `badPoly` this last one gives the uniform
probability bound in one step.

### 6.3 Already in `W/formal/Midfall`

| name | file:line | what it gives |
|---|---|---|
| `Permutation.expressions`, `columnEval`, `numChunksOf`, `chunkOf`, `readProductCommitments`, `VerifyingKey.evaluate`, `Committed.evaluate`, `Evaluated.queries`, `CommonEvaluated.queries` | `Reference/Exec/Permutation.lean:375`, `:321`, `:167`, `:170`, `:189`, `:210`, `:226`, `:266`, `:303` | the object |
| `perm_expressions` | `Proofs/Algebra/Stages/Quotient/PermRef.lean:158` | `expressions = .ok (permVals (permArgOf …)).toArray` under the shape conditions |
| `perm_left`, `perm_right`, `perm_ends`, `columnEval_right`, `columnEval_eq`, `perm_ok`, `permVals_eq` | same file (`columnEval_eq` `:305`, `perm_ok` `:353`, `permVals_eq` `:369`) | pieces of it |
| `PermArg`, `PermArg.cols`, `PermArg.setVal`, `permBoundary`, `permLinks`, `permVals`, `permArgOf` | `Proofs/Algebra/Stages/QuotientFamilies.lean:54`, `:82`, `:88`, `:94`, `:102`, `:107`, `:114` | the closed form of the block's values |
| `IdIn`, `permIds`, `identsT` | `Proofs/Algebra/Stages/Quotient.lean:78`, `:184`, `:230` | all identities' values, with the block in place |
| `Entry.lIRange_eq`, `Entry.lagrangeTriple_eq` | `Proofs/Algebra/Stages/Entry/Lagrange.lean:92`, `:172` | `lagrangeTriple = .ok ⟨v 0, Σ_{j<bf} v (1+j), v (bf+1)⟩`, `v e = lagValueT k x (rowRootT ω ωInv (bf+1) e)` |
| `rowRootT`, `lagValueT` | `Proofs/Algebra/Stages/Early.lean:132`, `:136` | `ωInv^l · ω^e`; `(x^(2^k) - 1)·(2^k)⁻¹·((x - w)⁻¹·w)` |
| `powVartime_eq`, `domainOk_facts`, `domainOk_inv`, `rotate_zpow`, `rotate_inj`, `rotPoint_mul`, `rotPoint_inj` | `Proofs/Domain.lean:54`, `:78`, `:97`, `:104`, `:119`, `:142`, `:149` | `powVartime` is `^`; the domain's three facts; `rotateOmega 1 i = ω ^ i` |
| `orderExactly` and `.pow_eq_one`, `.pow_ne_one`, `.dvd_of_pow_eq_one`, `.pow_eq_one_iff`, `.pow_mod`, `.pow_inj_on`; `orderExactly_twoPow` | `Spec/Assumptions/TwoAdicity.lean:98`, `:116`, `:128`, `:133`, `:141`, `:171` | exact order without units |
| `rOddPart`, `r_sub_one_eq : r - 1 = 2^32 * rOddPart`, `rOddPart_odd`, `frRootOfUnity`, `frDelta`, `frDelta_eq : frDelta = 7 ^ 2 ^ 32` | same file `:319`, `:323`, `:326`, `:381`, `:387`, `:391` | Rust's constants |
| `frDelta_nat` | `Proofs/Algebra/Stages/Quotient/PermSizes.lean:51` | the generator's number is the field's `δ` |
| `RustConstants` (`delta : E.delta = frDelta`) | `Spec/Input.lean:348-353` | ties the parameter to Rust |
| `PermutationRead` | `Spec/Supported.lean:203` | every permutation column queried at rotation 0 |
| `Schedule.permSets`, `CountsAgree` (second conjunct: `vk.permutation.commitments.size = vk.cs.permutation.columns.size`) | `Spec/Schedule.lean:72`, `:214-217` | the number of products; the count condition |
| `Supported` (`domain`, `permutation`, `degree`, `blinding`) | `Spec/Supported.lean:297-397` (`:327-329`, `:335`, `:337`, `:342`) | the supported class already assumes most of §3.1 |
| `card_roots_le`, `card_filter_exists_le`, `a2_count`, `a1_x_count` | `Proofs/Rarity.lean:81`, `:87`, `:108`, `:137` | the repository's style of counting bad challenges |
| `batchInvert_eq` | `Proofs/Algebra/Field/Interpolation.lean:74` | `batchInvert` is pointwise inverse (used by `lIRange`) |

Missing in the tree (to write): `orderExactly → IsPrimitiveRoot`; any fact on the order of
`frDelta`; label injectivity; everything of §5.3–§5.7; a predicate excluding simple-selector
columns from the permutation; and `Polynomial`-level objects for the committed columns (the
existing development works on evaluations at `x` only — `grep` finds `Polynomial`/`F[X]` in
`Proofs/Rarity.lean`, `Proofs/Algebra/Field/Interpolation.lean`, `Proofs/Algebra/Field/SetValue.lean`).

---

## 7. "The permutation argument with logup"

**The permutation argument of this fork does not use LogUp or any logarithmic-derivative form.
It is the classical multiplicative grand product of halo2.** Evidence from the code:

* The identities are products: `left *= eval + beta * permutation_eval + gamma`,
  `right *= eval + current_delta + gamma`, `(left - right) * (1 - (l_last + l_blind))`
  (`proofs/src/plonk/permutation.rs:241-279`; Lean `Exec/Permutation.lean:405-421`), with the
  start `l_0·(1 - z)` and the end `l_last·(z² - z)` (`permutation.rs:206-215`).
* The prover builds a running product `z[row] = z[row-1] * modified_values[row-1]`
  (`proofs/src/plonk/permutation/prover.rs:148-152`) of numerators over batch-inverted
  denominators (`:106`, `:112`, `:129`). There is no multiplicity column, no helper (inverse)
  column, no running *sum*.
* The proof carries, for the permutation, only the commitments of the products `z_a` and their
  openings at `x`, `ωx`, `ω^u x` (`permutation/verifier.rs:27-61`, `:93-141`), and the key the
  sigma commitments.
* `grep -i "logup\|log-derivative\|logarithmic\|multiplicit"` over `permutation.rs` and
  `permutation/*.rs` finds nothing (the only hit of a wider pattern is the import of
  `utils::helpers`); `grep -i permutation` over `plonk/logup.rs` and `plonk/logup/` finds nothing.
* `proofs/CHANGELOG.md:46`: "Changed lookup argument to logup" (#153); `:48`, `:49`, `:24`, `:25`
  are about the lookup argument too. No entry changes the permutation argument.

What the two arguments share, and what "with logup" can sensibly mean for the specification:

1. **The challenge `beta`.** `beta` is squeezed once (`plonk/verifier.rs:167`, Lean
   `Exec/Verifier.lean:238`) and used by the permutation argument (as the label multiplier) and
   by LogUp: `Logup.expressions ev l0 lLast lBlind theta beta …`
   (`formal/Midfall/Reference/Exec/Logup.lean:255-256`; call at `Exec/Verifier.lean:377`).
   `gamma` is used by the permutation argument only. `theta` by LogUp only. In the soundness
   proof this is a union bound over two bad sets in the same challenge round; the bad sets are
   zero sets of polynomials in `(β, γ)` and in `β` (and `θ`) respectively, each determined by the
   transcript before `beta`. One point to check with the LogUp agent: the LogUp multiplicities
   are committed **before** `beta` (`verifier.rs:155-164`, then `:167`), as its soundness needs.
2. **The Lagrange triple** `l_0, l_last, l_blind` and the active-rows factor
   `1 - (l_last + l_blind)` (`Logup.lean:261`), computed once (`lagrangeTriple`).
3. **The blinding count**: lookups add to `blinding_factors` (`circuit.rs:2472-2513`), which
   moves `u` and therefore the last row of the permutation argument.
4. **The order in the transcript and in the `y`-combination**: permutation products are
   committed before the LogUp helper/accumulator commitments (`verifier.rs:176-181`, then the
   lookups), and the permutation block precedes the lookup block in the list of identities
   (`mod.rs:552`, `:570`).

So the user's phrase "the permutation argument with logup" should be read as two arguments:
the permutation argument (grand product, this report) and the lookup argument (LogUp, another
report). If a logarithmic-derivative permutation argument was intended, it is not what the code
does, and the Reference cannot be proved to implement one.

---

## 8. What I could not verify

* **GWC19 itself**: the ePrint PDF could not be opened in this session (HTTP 403; a mirror gave
  404). Section title, Claim 5.1, the definitions `S_ID`, `S_σ`, `f'`, `g'`, and the two checks
  are confirmed through a secondary source only. The numbers of the soundness lemma and of its
  key claim (Lemma 5.2 / Claim 5.3 in older revisions, a "Claim A.1" in an appendix according to
  one note) and the content of §5.1 (labels `(j-1)·n + i`) are from memory. The proof in §4 is
  self-contained and does not depend on them.
* **halo2 book**: read through a tool that paraphrases; the formulas quoted in §4 were
  re-queried once for the numerator/denominator orientation (identity labels in the numerator
  `δ^i ω^j`, sigma values in the denominator). The book gives no `m = d - 2` formula and no
  soundness error; both come from the code and from §4.
* **Upstream diff**: I did not compare this fork's `permutation*.rs` with upstream halo2 source.
  "No difference in the identities" is relative to the book.
* **Nothing was compiled.** The Lean of §5 is a sketch; the names are real, the elaboration
  details (implicit arguments, `DecidablePred` instances for `Finset.filter` over `∃ Z`,
  universe of `U` in ArkLib's `BadChallenge` which is `Type`, not `Type*`) will need care.
* **`sorry`-freeness of ArkLib's closure**: checked per file by `grep` only.
* **Order of `frDelta`**: checked numerically (Python), not in Lean.
* **Simple selectors in the permutation**: the substitution of 1 is read in both Rust
  (`verifier.rs:396-412`) and Lean (`Exec/Verifier.lean:737-751`). That a Rust-built circuit can
  never put such a column in the permutation is my reading of how selectors become fixed columns
  (after `configure`); I did not trace `compress_selectors` in this fork to confirm it.
* **Multi-proof batches**: the factor "number of proofs" in the error (§3.1, §4) is by the
  union bound; I did not write that proof out.
* `Exec/VerifyingKey.lean` was not opened; the field names used (`domain`, `cs`, `csDegree`,
  `permutation.commitments`, `fixedCommitments`) are those used by the files I did read.
