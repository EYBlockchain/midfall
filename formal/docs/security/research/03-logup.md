# 03 - The LogUp lookup argument of the Reference verifier (selector-extended, univariate, running sum)

Research report. Working tree `W = /Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`
(commit 41295e8a), libraries `L = W/formal/.lake/packages`. Nothing in `W` or `L` was modified; no build was run.

STATUS OF THIS FILE: complete (sections 0-8). Section 5 is Lean that was NOT compiled (no build was allowed).

Conventions used below.

* `n = 2^k` is the domain size, `H = {ω^i : 0 ≤ i < n}`, `bf = cs.blinding_factors()`,
  `u = n - bf - 1` (Rust calls it `usable_rows`, `proofs/src/plonk/logup/prover.rs:138`; the prover's debug
  assertion uses the same `u`, `prover.rs:262`). Rows `0 .. u-1` are the **active rows**, row `u` is the
  **last row** (`l_last`), rows `u+1 .. n-1` are the **blinding rows** (`l_blind`).
* One lookup argument (`LogupBatchedArgument`, `W/formal/Midfall/Reference/Exec/Circuit.lean:924-932`,
  Rust `proofs/src/plonk/logup.rs:171-176`) has a selector expression `S`, `K` *parallel lookups*
  (`inputExpressions.size`), each a tuple of `w` expressions (`inputExpressions[j][k]`, `j < K`, `k < w`;
  the *lookup width*), and `w` table expressions (`tableExpressions[k]`).
* For an expression `e`, `ê(X)` is the polynomial obtained by replacing a query `(column c, rotation r)` by
  `c(ω^r X)` and a challenge by its value. `⟦e⟧(i)` is its value on row `i`, i.e. `ê(ω^i)`, i.e. the
  expression evaluated on the cells `c[(i + r) mod n]`.
* "What I could not verify" is collected in section 8.

---

## 0. Executive findings (decision-relevant)

1. **The verifier enforces three kinds of identity per lookup argument** (section 1): a boundary identity
   `(l_0 + l_last)·Z`, one helper identity per chunk `h_c·∏(f_j+β) − Σ_j ∏_{k≠j}(f_k+β)` (NOT gated by
   `l_active`: it must hold on all `n` rows), and one accumulator identity
   `((Z(ωX) − Z − s·Σ_c h_c)(t+β) + m)·(1 − l_last − l_blind)`. They enter the `y`-combination in exactly
   that order, per lookup, after the gates and the permutation and before the trash argument.
2. **Soundness needs two hypotheses that the verifier does not check and that must appear in the
   statement**: (a) the lookup selector is **boolean on the active rows** (true for keys produced by keygen,
   because the selector is a complex selector turned into a 0/1 fixed column; it must be a clause of
   `KeyOf circuit vk` or of a circuit well-formedness predicate; with a non-boolean selector the argument
   proves only a weighted-sum statement and membership can be cancelled); (b) the **characteristic bound**
   `u·K < char F` (number of selected lookups below the characteristic), so that a count of occurrences
   cannot vanish in `F`.
3. **Poles are real bad challenges, not a formality.** The identities are multiplied out, so nothing is
   undefined, but at `β = −t(ω^i)` (active row `i`) the accumulator identity degenerates to `m(ω^i) = 0` and
   leaves `Z(ω^{i+1}) − Z(ω^i)` free; and at `β = −f_j(ω^i)` with two equal inputs in the same chunk on the
   same row the helper identity degenerates to `0 = 0` and leaves `h_c(ω^i)` free. Both let a prover close
   the running sum for a false statement. The bad-`β` set is therefore *poles ∪ roots of the numerator*,
   of size at most `2·u·(K+1) − 1` (section 4).
4. **Explicit error** (counted as bad challenges, valid for any challenge distribution): bad `θ`:
   at most `(w−1)·u`; bad `β` (given `θ` good and `m` fixed): at most `2·u·(K+1) − 1`. Per lookup argument;
   union over arguments.
5. **Verifier-side completeness has an unavoidable exclusion**: the Rust/Lean verifier computes the partial
   products as `product * f.invert().unwrap()` (`logup.rs:460`, `Logup.lean:286-288`) and **panics when some
   `f_j(x) + β = 0` at the evaluation point `x`**, even though the polynomial identity is satisfied there.
   So "identities hold and openings are correct ⟹ all checks pass" is false as stated; it holds under
   `∀ j, f_j(x) + β ≠ 0`. The project already names this event (`LookupZeroDenominator`, A1,
   `W/formal/Midfall/Spec/Exclusions.lean:711`).
6. **The proof does not need `RatFunc`, partial fractions or a logarithmic derivative.** A purely polynomial
   route (the numerator polynomial `N(X) = Σ c_k ∏_{v ≠ a_k}(X + v)`, evaluated at `−v`) gives the bad-`β`
   count directly from `Polynomial.card_roots'` and `Lagrange.nodal` facts that are in the pinned Mathlib.
   Estimated 250-400 lines for the algebraic core, no upstream dependency.
7. **An upstream formalisation of the LogUp algebra exists but is not in the pin.** ArkLib PR #1334
   ("add lookups by logarithmic derivatives (LogUp)", merged 2026-11-22, merge commit `1270d95`) proves
   Haböck's set-inclusion lemma over `RatFunc` without `sorry`. The pinned ArkLib (`608f550b`, 2026-11-18)
   predates it by four days and contains only the 32-line `Lookup.relation`. It is the rational-function
   statement only: no evaluation/bad-challenge count, no selector, no running sum, no protocol.
8. **The relation is "tuple in table" before compression**; the compression costs the `θ` term in (4) and
   nothing else. Tables have no table selector: every active row of the table expression is a table entry,
   including the padding that keygen writes (`fill_from_row`).
9. **The refinement of `Logup.expressions` is already proved in the project** (found late, see 5.8):
   `lookup_run` / `lookup_ok` (`W/formal/Midfall/Proofs/Algebra/Stages/QuotientV/Lookup.lean:369`, `:407`,
   no `sorry`) say that `Logup.expressions` returns the inversion-free list `lookupVals`
   (`…/Stages/Quotient.lean:203`) or the panic at `logup.rs:460`, exactly when a denominator is zero
   (`ZeroDen`). The security layer therefore needs only `lookupVals = identity polynomials evaluated at x`.
10. **A machine-checked LogUp soundness argument of the same shape exists for a STARK AIR** (StarkWare's
    S-two, Lean 4, arXiv 2606.04311, section 5): bad sets as `Finset`s with cardinality bounds, a
    characteristic hypothesis on the number of uses, and the one-violation trick that keeps the tuple
    compression bound linear. Not reusable as a dependency; it validates the design of sections 4-5.

---

## 1. The polynomial identities the verifier enforces

### 1.1 Objects

For one lookup argument, after chunking (1.4), with `C` chunks `J_0, …, J_{C−1}` partitioning `{0,…,K−1}`:

| object | who fixes it, when (transcript order) | degree / kind |
|---|---|---|
| `ê_{j,k}`, `t̂_k`, `Ŝ` | columns: fixed (key), instance (statement), advice (proof, all phases), challenges of the phases | before `θ` |
| `θ` | squeezed after all advice phases: Rust `proofs/src/plonk/verifier.rs:150`, Lean `Exec/Verifier.lean:226` | challenge |
| `m(X)` multiplicity | one commitment per argument (shared by the chunks), read after `θ`: `verifier.rs:155-164`, `logup/verifier.rs:51-70`, Lean `Verifier.lean:229-235`, `Logup.readMultiplicities` `Logup.lean:151-154` | committed, before `β` |
| `β` (then `γ`) | `verifier.rs:167`, `:172`; Lean `Verifier.lean:238-239` | challenge |
| `h_c(X)`, `c < C`, helpers | read after the permutation products: `verifier.rs:185-192`, `logup/verifier.rs:72-110`; Lean `Verifier.lean:249-254`, `CommittedMultiplicities.readCommitment` `Logup.lean:165-170` | committed, after `β` |
| `Z(X)` accumulator | read right after the `C` helpers (same call) | committed, after `β` |
| trash challenge, trash commitments, `y`, quotient, `x` | `verifier.rs:194`, `:215`, `:304` | later |
| evaluations `m(x)`, `h_0(x) … h_{C−1}(x)`, `Z(x)`, `Z(ωx)` | read in this order: `logup/verifier.rs:113-168`; Lean `Committed.evaluate` `Logup.lean:180-189` | `C + 3` scalars |

Compression with `θ` (Horner, first component gets the highest power):
`fold(0, |acc, e| acc·θ + e)`, Rust `logup.rs:435-439`, Lean `Logup.lean:268-271`:

```
f_j(X) := Σ_{k<w} θ^{w−1−k} · ê_{j,k}(X)        (j < K)          compressed input j
t(X)   := Σ_{k<w} θ^{w−1−k} · t̂_k(X)                              compressed table
s(X)   := Ŝ(X)                                                     selector
```

Lagrange values at `x` (Rust `proofs/src/plonk/mod.rs:509-515`, Lean `lagrangeTriple`
`Exec/Verifier.lean:296-308`; `l_i_range` over rotations `−(bf+1) ..= 0`,
`proofs/src/poly/domain.rs:448-473`, Lean `EvaluationDomain.lIRange` `Exec/Domain.lean:256-263`):

```
l_last(X)  := L_u(X)                 (rotation −(bf+1), i.e. row n−bf−1 = u)     l_evals[0]
l_blind(X) := Σ_{i=u+1}^{n−1} L_i(X) (rotations −bf .. −1)                        Σ l_evals[1 .. bf]
l_0(X)     := L_0(X)                                                              l_evals[bf+1]
l_active(X) := 1 − l_last(X) − l_blind(X)      Rust logup.rs:415, Lean Logup.lean:261
```

where `L_i` is the Lagrange basis polynomial of `H` at `ω^i`. (`lIRange` computes
`ω^r (x^n − 1)/(n (x − ω^r))` with a batch inversion; it returns `0` instead of `1` if `x = ω^r`, which is
the existing exclusion `EvalChallengeInDomain`.)

### 1.2 The identities, standard notation

For each lookup argument, in this order:

```
(B)    I_bdry(X)   := (l_0(X) + l_last(X)) · Z(X)

(H_c)  I_help,c(X) := h_c(X) · ∏_{j∈J_c} (f_j(X) + β)  −  Σ_{j∈J_c} ∏_{k∈J_c, k≠j} (f_k(X) + β)      c = 0 … C−1

(A)    I_acc(X)    := [ (Z(ωX) − Z(X) − s(X)·Σ_{c<C} h_c(X)) · (t(X) + β) + m(X) ] · l_active(X)
```

Each must vanish on `H` (they are summands of the `y`-combination that must equal `(X^n − 1)·quotient`).

Row reading (what "vanishes on `H`" means, with `Z_i := Z(ω^i)` etc.):

```
(B)    Z_0 = 0   and   Z_u = 0                                   (l_0 + l_last is 1 on rows 0 and u, 0 elsewhere; u ≥ 1)
(H_c)  for ALL rows i < n:   h_{c,i} · ∏_{j∈J_c}(f_{i,j}+β) = Σ_{j∈J_c} ∏_{k≠j}(f_{i,k}+β)
(A)    for rows i < u:       (Z_{i+1} − Z_i − s_i·Σ_c h_{c,i}) · (t_i + β) + m_i = 0
```

Note the asymmetry: (H_c) carries no `l_active` factor (Rust `logup.rs:465`, prover
`proofs/src/plonk/evaluation.rs:573-574`), so it constrains the blinding rows too; (A) is gated
(`logup.rs:476`, `evaluation.rs:581-587`). Only rows `i < u` of (H_c) are used by soundness.

Degrees (in units of `n − 1`, with `D_in` the maximal degree of an input expression, `Expression.degree`
`Circuit.lean:543-553`): `deg I_help,c ≤ 1 + |J_c|·D_in`, `deg I_acc ≤ 2 + deg S + max_k deg t̂_k`
(this is what `degree_batched_argument` computes, `logup.rs:241-270`, Lean `Circuit.lean:973-980`),
`deg I_bdry ≤ 2`.

### 1.3 The "evaluations at x" form, as the Lean function computes it

`Logup.expressions` (`W/formal/Midfall/Reference/Exec/Logup.lean:255-296`; Rust `Evaluated::expressions`,
`proofs/src/plonk/logup.rs:400-482`). Inputs: the four evaluation fields of `Logup.Evals`
(`Logup.lean:91-95`; Rust `logup.rs:374-380`), `l0 lLast lBlind theta beta`, the chunked argument, and the
advice / fixed / instance evaluation arrays and the challenge array.

| step | formula | Lean | Rust |
|---|---|---|---|
| active rows | `activeRows := 1 − (lLast + lBlind)` | `Logup.lean:261` | `logup.rs:415` |
| leaf evaluation | `Expression.evaluate (evalCallbacks ae fe ie ch) e`; fixed/advice/instance leaf = `evals[query.index]`, challenge leaf = `challenges[c.index]`; a virtual selector leaf panics | `Logup.lean:132-144`, `:264-266` | `logup.rs:416-434` (panic `:422`) |
| compression | `compress es := (es.map eval).foldl (fun acc v => acc * theta + v) 0` | `Logup.lean:268-271` | `logup.rs:435-439` |
| table | `t_x := compress tableExpressions` | `Logup.lean:273` | `logup.rs:441` |
| selector | `s_x := eval selector` (through `swapRemove0`) | `Logup.lean:275` | `logup.rs:442-443` |
| **(B)** | `boundary := (l0 + lLast) * Z_x` | `Logup.lean:277` | `logup.rs:445` |
| per chunk `c`, zipped with `helperEvals` | `d_j := compress input_j + beta` (`j ∈ J_c`) | `Logup.lean:283-284` | `logup.rs:453-454` |
| | `P_c := ∏_j d_j` | `Logup.lean:285` | `logup.rs:457` |
| | `partial_j := P_c * d_j⁻¹`, **panic if `d_j = 0`** | `Logup.lean:286-288` | `logup.rs:458-461` (`:460`) |
| | `sum_c := Σ_j partial_j` | `Logup.lean:289` | `logup.rs:462` |
| | `sumHelpers += h_{c,x}` | `Logup.lean:290` | `logup.rs:464` |
| **(H_c)** | `helper_c := h_{c,x} * P_c − sum_c` | `Logup.lean:291` | `logup.rs:465` |
| **(A)** | `diff := (Z_{ωx} − Z_x − s_x * sumHelpers) * (t_x + beta) + m_x`; `acc := diff * activeRows` | `Logup.lean:293-295` | `logup.rs:471-477` |
| output | `#[boundary] ++ helperConstraints ++ #[acc]` (so `C + 2` values) | `Logup.lean:296` | `logup.rs:479-481` |

When no `d_j` is zero, `partial_j = ∏_{k≠j} d_k`, so `helper_c = I_help,c(x)`; this is already proved in the
project as `rustPartials_cases` (`W/formal/Midfall/Proofs/ZeroSafe/Bridges.lean:106-131`) and
`lookupExpressionsVia_cases` (`Bridges.lean:135-144`), with `lookupExpressionsVia` in
`W/formal/Midfall/Reference/ZeroSafe.lean:112`. When some `d_j = 0` the function returns
`.error (Fault.panic "proofs/src/plonk/logup.rs:460")` (known-answer check `expressionsPanic_kats_ok`,
`Logup.lean:420-423`).

The prover's quotient evaluator computes the same three identities with true partial products (no inversion):
`proofs/src/plonk/evaluation.rs:286-297` (partial products), `:538-539` (B), `:572-574` (H_c),
`:579-587` (A).

Truncating zips (rule R3 of the port): `inputExpressionChunks.zip helperEvals` (`Logup.lean:279`,
`logup.rs:448-451`) and `lookupEvals.zip chunked` (`Verifier.lean:375`, `mod.rs:571-572`). On the `verify`
path the lengths agree: `Committed.evaluate` reads exactly `coms.helperPolys.size` helper evaluations
(`Logup.lean:182-184`) and `readCommitment` read exactly `chunked.numChunks` helper commitments
(`Verifier.lean:252`). A security proof needs this shape lemma once; I did not find it stated in exactly
this form (related: `reads_logupEvaluate`, `W/formal/Midfall/Proofs/Algebra/Schedule/Walk.lean:290`;
`lookupEvals_length`, `Proofs/Coverage/Sections/Counts.lean:92`).

### 1.4 Chunks

`chunk_by_degree(cs_degree)` (`logup.rs:326-338`; Lean `LogupBatchedArgument.chunkByDegree`
`Circuit.lean:1016-1021`), called with `vk.cs_degree` at three places that must agree
(`verifier.rs:161`, `:188`, `mod.rs:572`; Lean `Verifier.lean:232`, `:374`):

```
maxDegree    := nextPowerOfTwo(csDegree − 1) + 1                       logup.rs:224,  Circuit.lean:955
lookupDegree := max over all input expressions of Expression.degree    logup.rs:227-232, Circuit.lean:957
                (1 if there is no input expression; PANIC logup.rs:237 if it is 0)
nb           := (maxDegree − 1) / lookupDegree                         logup.rs:237,  Circuit.lean:961
chunks       := inputExpressions.chunks(nb)     (PANIC logup.rs:329 if nb = 0)        Circuit.lean:1019, rustChunks :905-912
C            := ⌈K / nb⌉                                                logup.rs:316-319, Circuit.lean:994-999
```

So the chunks are consecutive blocks of `nb` parallel lookups (the last may be shorter), each block gets one
helper polynomial, and the helper identity of a block has degree `1 + nb·lookupDegree ≤ maxDegree`.
Facts already proved: `chunkByDegree_mem` (the chunks contain exactly the inputs,
`W/formal/Midfall/Proofs/Quotient/Chunks.lean:112`), `chunkByDegree_ok` (number of chunks is `numChunks`,
no chunk is empty, `Chunks.lean:129`). The security proof needs slightly more: the concatenation of the
chunks is the input array (a multiset statement, because the count of occurrences matters), which follows
from the same induction as `rustChunks_mem` (`Chunks.lean:76`); small.

The selector, the table, `m` and `Z` are shared by the chunks of one argument; each `BatchedArgument` (each
call of `lookup` / `batched_lookup` / `lookup_any` / `batch_lookup_any`,
`proofs/src/plonk/circuit.rs:1899-2007`) has its own `m`, helpers and `Z`.

### 1.5 Order in the y-combination

`partiallyEvaluateIdentities` (`Exec/Verifier.lean:334-400`; Rust `mod.rs:488-608`) returns, per proof, the
list

```
[ gate polynomials (gate order, then polynomial order) ]
++ [ permutation identities ]
++ [ for each lookup ℓ in cs.lookups order:  I_bdry^ℓ(x), I_help,0^ℓ(x), …, I_help,C_ℓ−1^ℓ(x), I_acc^ℓ(x) ]
++ [ trash identities ]
```

(`Verifier.lean:386`), every lookup term tagged `none` (fully evaluated; `Verifier.lean:379`, `mod.rs:588`).
`computeLinearizationCommitment` (`Exec/Linearization.lean:88-133`; Rust
`proofs/src/plonk/linearization/verifier.rs:45-104`) walks the list **reversed** and multiplies the running
power by `y` (`Linearization.lean:108-111`, Rust `:75`): with `M` expressions `E_0 … E_{M−1}` the
coefficient of `E_i` is `y^{M−1−i}`, i.e. the combination is the Horner value
`(((E_0·y + E_1)·y + E_2)… )`. The `none` bucket is subtracted from the expected evaluation
(`Linearization.lean:125`). Within one lookup the powers are therefore, from high to low: boundary,
helper 0, …, helper `C−1`, accumulator. The prover's evaluator uses the same Horner order
(`evaluation.rs:539`, `:573`, `:581`: `value = value * y + term`).

---

## 2. The relation the argument is meant to enforce

### 2.1 Predicate on witness tables

Let the witness tables be the cell values of all columns on all `n` rows (advice, fixed, instance) and the
phase challenges. For a `LogupBatchedArgument` `L` define, for a row `i`:

```
sel(i)       := ⟦L.selector⟧(i)                                      ∈ F
input(i, j)  := ( ⟦L.inputExpressions[j][k]⟧(i) )_{k<w}             ∈ F^w      (j < K)
table(i)     := ( ⟦L.tableExpressions[k]⟧(i) )_{k<w}                ∈ F^w
```

**`LookupSatisfied u L`**:

```
∀ i < u,  sel(i) ≠ 0  →  ∀ j < K,  ∃ i' < u,  input(i, j) = table(i')            (equality of w-tuples)
```

In words: on every active row where the selector is on, each of the `K` input tuples equals the table tuple
of some active row.

* **Rows.** Inputs: active rows `i < u` with the selector non-zero. Table: all active rows `i' < u`. The
  last row `u` and the blinding rows are on neither side (the prover also counts only the first
  `usable_rows` rows on both sides, `prover.rs:399`, `:410`, and fills `m` with random values on the others,
  `prover.rs:445`).
* **Selector semantics.** The module comment says "when `s(X) = 0` at a row, that row's input values are
  ignored; when `s(X) = 1`, the row is active" (`logup.rs:52-55`). The identities multiply the helper sum by
  `s`, so what is actually proved is a *weighted* statement (4.4); it is the membership statement above
  exactly when `sel(i) ∈ {0, 1}` for `i < u`. After keygen the selector is either `Constant(1)` (no selector,
  `logup.rs:303`) or a fixed-column query at rotation 0 whose column holds `0/1`
  (`directly_convert_selectors_to_fixed`, `circuit.rs:2160-2202`: `if *b { F::ONE } else { F::ZERO }`), and it
  must be a complex selector (`replace_selectors(…, true)`, `circuit.rs:2249-2252`, assertion `:2216`). The
  Reference `ConstraintSystem` does not carry this: `LogupBatchedArgument.selector` is an arbitrary
  `Expression`. **Booleanity must be a hypothesis** (a clause of `KeyOf circuit vk` / circuit
  well-formedness).
* **No table selector.** Every active row of the table expressions is a table entry. For `lookup` /
  `batched_lookup` the table expressions are fixed-column queries at rotation 0 of `TableColumn`s
  (`circuit.rs:1925`), which keygen pads from the first unused row to the end of the usable rows with the
  default value (`fill_from_row`, `proofs/src/plonk/keygen.rs:157-170`; callers
  `proofs/src/circuit/floor_planner/single_pass.rs:179`, `v1.rs:330`), so the padding only duplicates an
  existing entry (hence the "normalised multiplicities"). For `lookup_any` / `batch_lookup_any` the table
  expressions are arbitrary (they may read advice, instance, challenges and rotations,
  `circuit.rs:1973-2007`), and the table is whatever those expressions evaluate to on the active rows. The
  relation above covers both.
* **Rotations.** An expression on an active row may read a cell of a non-active row (rotation). The
  relation is stated on the full `n`-row tables, as the row reading of the polynomial identities requires.
* **Multi-phase.** Input and table expressions may contain `Expression.challenge` (`Logup.lean:140`,
  `logup.rs:426`). The phase challenges are squeezed before `θ` (`verifier.rs:134` precedes `:150`), so
  `input` and `table` are fixed before `θ`; the relation is parametrised by the challenge values, as the
  general (challenge-dependent) relation of decision 5 requires.

### 2.2 Tuples, and what the compression costs

The relation is **"tuple in table" before compression**. The protocol works with the compressed values
`f_{i,j} = ⟨input(i,j)⟩_θ` and `t_{i'} = ⟨table(i')⟩_θ`, where `⟨a⟩_θ := Σ_k a_k θ^{w−1−k}`.

* Tuple membership implies compressed membership for every `θ` (the compression is a function). No cost in
  the completeness direction.
* Compressed membership implies tuple membership except when `θ` is a root of one of the non-zero
  polynomials `Σ_k (a_k − b_k) Y^{w−1−k}` (degree ≤ `w − 1`) for an input tuple `a` outside the table and a
  table tuple `b`. For the soundness statement one violating input tuple `a*` is enough, so the bad set has
  size at most `(w − 1)·|{table tuples}| ≤ (w − 1)·u` (linear in `u`, not quadratic; section 4.2). For
  `w = 1` the cost is zero and `θ` is not used at all.

---

## 3. Soundness conditions and subtleties

### 3.1 Characteristic bound

Multiplicities and the "number of occurrences" live in `F`. The partial-fraction step concludes that for a
value `v` outside the table the coefficient of `1/(X + v)` on the input side,

```
c_v = Σ_{(i,j) : i<u, f_{i,j} = v} s_i       (= #{(i,j) : i<u, s_i = 1, f_{i,j} = v} · 1_F  for a boolean selector)
```

is zero **in `F`**. To conclude that the count is zero as a natural number one needs
`count < char F` (or `char F = 0`). The count is at most `u·K` (active rows times parallel lookups of this
argument), so the hypothesis is

```
u · K < p        (p = char F; for one argument; K = L.inputExpressions.size, all chunks together)
```

A sharper sufficient condition is `(#selected rows)·K < p`, or `maxCount < p` where `maxCount` is the largest
number of selected occurrences of a single compressed value. Without the bound the argument is unsound:
`p` selected copies of one value outside the table contribute `p·1/(X+v) = 0` (this is the counterexample
formalised upstream as `logDerivSum_replicate_eq_nil_and_not_subset`, section 7). For BLS12-381,
`p ≈ 2^255`, `n ≤ 2^32` (two-adicity 32, `Domain.lean:105-107`), so the bound holds for any realistic `K`;
it must nevertheless be a hypothesis of the lemma (discharged once from `n ≤ 2^S` and a bound on `K`).
No bound is needed on the table side: `m` is an arbitrary element of `F` per row and the proof never
interprets it as a count.

(The honest prover needs a second, weaker, characteristic fact for the normalised multiplicities: the number
of occurrences of a value in the table, at most `u`, must be invertible in `F`; `prover.rs:421-432`. This is
prover-side and matters only for the satisfiability lemma of 4.6.)

### 3.2 Poles

Nothing in the identities is a fraction, so "β equal to minus a value" is not undefined; it makes a row
identity degenerate:

* **Table pole** `β = −t_i`, `i < u`. Row `i` of (A) becomes `m_i = 0`. If the prover committed `m_i = 0`
  on that row, `Z_{i+1} − Z_i` is unconstrained and the running sum can be closed for any inputs.
* **Input pole, single.** `β = −f_{i,j}` for exactly one `j` in its chunk on row `i`. Row `i` of (H_c)
  becomes `0 = ∏_{k≠j}(f_{i,k}+β) ≠ 0`: unsatisfiable, the prover loses. Harmless for soundness.
* **Input pole, repeated.** `β = −f_{i,j} = −f_{i,j'}` for two inputs `j ≠ j'` of the same chunk on the same
  row (two parallel lookups of the same value on one row, which is common, e.g. two equal range-checked
  limbs). Row `i` of (H_c) becomes `0 = 0`: `h_{c,i}` is unconstrained, and with `s_i ≠ 0` the running sum
  can be closed for any inputs.
* **The verifier's own pole** `f_j(x) + β = 0` at the evaluation point: the Rust panics (`logup.rs:460`).
  A panic is a rejection, so this does not affect soundness; it is a completeness defect (0.5).
  `t(x) + β = 0` at `x` is harmless (multiplied, never inverted).

Because the adversary chooses the inputs, the table (for `lookup_any`) and `m` before `β`, all poles on
active rows must be counted as bad challenges: at most `|V_f ∪ V_t| ≤ u·K + u` values, where
`V_f = {f_{i,j} : i<u, s_i ≠ 0}` and `V_t = {t_i : i<u}`. Only rows `i < u` matter, and for inputs only rows
with `s_i ≠ 0` (elsewhere `h` is multiplied by `0` or the row is not in the sum).

### 3.3 Normalised multiplicities

For a table value that occurs `c` times on the active rows and is looked up `k` times, the honest prover puts
`k/c` on each of the `c` rows (`compute_multiplicities`, `prover.rs:385-449`; module comment
`logup.rs:45-48`). Soundness is indifferent to this: `m` is universally quantified. It matters for
(prover-side) completeness and for the satisfiability lemma, and needs `c ≠ 0` in `F`.
Haböck's paper also uses a normalised multiplicity function (my recollection of the paper:
`m(x) = m_f(t(x)) / m_t(t(x))`; not re-verified, see section 8).

### 3.4 Zero-selector rows

On an active row with `s_i = 0` the inputs are unconstrained and the row contributes `−m_i/(t_i+β)` only.
(H_c) must still hold on that row (and on the blinding rows), but its `h` value is multiplied by `0` in (A)
or not used at all. This matters for completeness only: the honest `h` is `Σ_j 1/(f_{i,j}+β)` on **all**
`n` rows (`prover.rs:197-221`), which needs `β` to avoid the input values of all rows, including rows whose
inputs are blinding randomness.

### 3.5 Deviations from the paper (Haböck, ePrint 2022/1530) and from the module comment

1. **Univariate running sum instead of sumcheck.** The paper proves `Σ_x (…) = 0` over the Boolean
   hypercube with a sumcheck; here a committed accumulator `Z` with `Z_0 = Z_u = 0` telescopes over the
   active rows (module comment `logup.rs:69-94`). The boundary is one identity `(l_0 + l_last)·Z`, with no
   `l_last·(Z² − Z)` trick (not needed: the target value is `0`, not "`0` or `1`").
2. **Selector on the input side only** (`logup.rs:50-67`). Not in the paper. Needs booleanity (2.1).
3. **Identities multiplied out.** The paper's helper constraints are also polynomial (`h·∏ = Σ∏`), but the
   table side here is folded into the accumulator identity by multiplying with `(t + β)` instead of using a
   second helper for `m/(t+β)`. Consequence: the table poles of 3.2.
4. **Tuple lookups by `θ`-compression** (halo2 heritage), not in the paper (which batches several columns
   into one table, i.e. the "parallel lookups" dimension).
5. **The verifier evaluates `Σ_j ∏_{k≠j}` as `P·d_j⁻¹`** and panics on a zero factor (`logup.rs:460`); the
   prover's evaluator uses true partial products (`evaluation.rs:286-297`). The verifier is therefore
   strictly stricter than the identity. (The Solidity contract uses prefix/suffix products and does not
   panic; that difference is event A1 of the existing spec.)
6. **Module comment imprecisions** (documentation only): "we verify by checking `Z(ωⁿ) = 0`, where `n` is the
   index of the last relevant row" uses `n` for what is `u` here (`logup.rs:86-88`); "With boundary condition
   `Z(1) = 0`" is the `l_0` half of (B). The soundness sentence "Σ ≠ Σ w.o.p." (`logup.rs:39-41`) omits the
   characteristic bound, the booleanity of the selector and the pole cases.
7. **Sign convention.** Denominators are `f + β` and `t + β` (the paper's `X + a`); ArkLib's upstream
   `logDerivSum` uses `X − v`. Translate with `v ↦ −v`.
8. **Shared challenges.** `θ` and `β` are shared by all lookup arguments, and `β` (with `γ`) by the
   permutation argument. This is sound (union bound over the per-argument bad sets); each argument's `m` is
   committed before `β`.

### 3.6 Panic sites reachable from the lookup code (for the refinement theorem)

`logup.rs:237` (all input expressions of degree 0: division by zero in `nb`), `logup.rs:318`/`:329`
(`nb = 0`: input degree above `maxDegree − 1`), `logup.rs:422` (virtual selector left in an expression),
`logup.rs:423-426` (query index `none` or out of range, challenge index out of range), `logup.rs:443`
(cannot fire), `logup.rs:460` (zero denominator; the only proof-dependent one). All are `Fault.panic` in the
port. The first five depend only on the key, so a predicate on the key (the existing `Supported` /
`WellFormed` family, or `KeyOf`) excludes them; the last is the event of 0.5.


---

## 4. Paper-level soundness proof with explicit error terms

All errors are stated as **cardinalities of sets of bad challenges** in `F`. If a challenge is drawn from a
distribution on `F` whose largest point mass is `μ` (uniform on a challenge set `𝒞 ⊆ F`: `μ = 1/|𝒞|`), the
probability of hitting a bad set `B` is at most `μ·|B|`. Nothing below assumes `𝒞 = F`.

### 4.0 Setting (row level)

Fixed before `θ` (by the key, the statement, the advice commitments of all phases and the phase challenges):
`s : [0,u) → F`, input tuples `A_{i,j} ∈ F^w` (`i < u`, `j < K`), table tuples `T_i ∈ F^w` (`i < u`).
Hypotheses:

* (Bool) `s_i ∈ {0,1}` for `i < u`.
* (Char) `u·K < char F`, or `char F = 0`. (In Lean: `∀ k, 0 < k → k ≤ u·K → (k : F) ≠ 0`.)
* (Width) all input tuples and the table tuple have the same length `w`.
* (Part) the chunks `J_0 … J_{C−1}` partition `{0,…,K−1}`.
* `1 ≤ u < n`.

Then `θ`, then `m : [0,n) → F` (only `m_i`, `i < u`, matters), then `β`, then `h_c : [0,n) → F` and
`Z : [0,n) → F`. Write `f_{i,j} := ⟨A_{i,j}⟩_θ`, `t_i := ⟨T_i⟩_θ`.
Row identities (B), (H_c), (A) as in 1.2.

`Sel := {(i,j) : i < u, s_i = 1, j < K}`, `|Sel| ≤ u·K`.
`V_f := {f_{i,j} : (i,j) ∈ Sel}`, `V_t := {t_i : i < u}`, `V := V_f ∪ V_t`, `D := |V| ≤ |Sel| + u ≤ u·(K+1)`.

**Theorem (lookup soundness, row level).** Assume (Bool), (Char), (Width), (Part) and that
`LookupSatisfied` fails. Then there is a set `Bad_θ ⊆ F` with `|Bad_θ| ≤ (w−1)·u` such that for every
`θ ∉ Bad_θ` and every `m` there is a set `Bad_β(θ, m) ⊆ F` with `|Bad_β| ≤ 2D − 1 ≤ 2·u·(K+1) − 1` such that
for every `β ∉ Bad_β` no `(h_c)_c, Z` satisfy (B), (H_c) for all `c`, and (A).

This is exactly the shape a round-by-round (state-restoration) soundness argument consumes: the state
"relation violated" survives the `θ` round unless `θ ∈ Bad_θ`; after the prover's `m` it survives the `β`
round unless `β ∈ Bad_β`; after that no prover message `(h, Z)` makes the row identities true, so the
combined quotient identity is false as a polynomial identity and the `y`/`x` rounds (other reports) finish.

### 4.1 Step 0: one violation

`¬LookupSatisfied` gives `(i*, j*)` with `i* < u`, `s_{i*} ≠ 0` (so `s_{i*} = 1` by (Bool)), and
`a* := A_{i*,j*} ∉ {T_i : i < u}`.

### 4.2 Step 1: θ-compression (Schwartz-Zippel on tuples, univariate)

For `b ∈ F^w` let `P_b(Y) := Σ_{k<w} (a*_k − b_k)·Y^{w−1−k} ∈ F[Y]`. If `b ≠ a*` then `P_b ≠ 0` (its
coefficients are the differences) and `deg P_b ≤ w − 1`, so `P_b` has at most `w − 1` roots
(`Polynomial.card_roots'`). `⟨a*⟩_θ = ⟨b⟩_θ ⟺ P_b(θ) = 0`. Put

```
Bad_θ := ⋃_{b ∈ {T_i : i<u}} roots(P_b),          |Bad_θ| ≤ (w−1)·|{T_i : i<u}| ≤ (w−1)·u.
```

For `θ ∉ Bad_θ`: `v* := ⟨a*⟩_θ = f_{i*,j*} ∉ V_t`. (For `w = 1`: `Bad_θ = ∅`. For `w = 0` there is no
violation.) This is the only use of `θ` and of (Width). It is the one-variable case of Schwartz-Zippel; the
multivariate lemma (`MvPolynomial.schwartz_zippel_*`) is not needed.

Remark (why not a quadratic bound): asking that *no* input tuple outside the table collides with *any* table
tuple would cost `(w−1)·u·(u·K)` bad values. Soundness needs only one witness of the violation to survive.

### 4.3 Step 2: the helper identities force `h_c = Σ 1/(f_j + β)` on selected active rows

Let `β ∉ −V := {−v : v ∈ V}`. For `i < u` with `s_i = 1` and any chunk `c`: every factor `f_{i,j} + β`
(`j ∈ J_c`) is non-zero, so `Π_{c,i} := ∏_{j∈J_c}(f_{i,j}+β) ≠ 0` and row `i` of (H_c) gives

```
h_{c,i} = Σ_{j∈J_c} ∏_{k∈J_c,k≠j}(f_{i,k}+β) / Π_{c,i} = Σ_{j∈J_c} 1/(f_{i,j}+β).
```

By (Part), `Σ_c h_{c,i} = Σ_{j<K} 1/(f_{i,j}+β)`.

### 4.4 Step 3: the accumulator identity and the telescoping sum over the active rows

For `i < u`, `t_i + β ≠ 0` (as `β ∉ −V_t`), so row `i` of (A) gives

```
Z_{i+1} − Z_i = s_i·Σ_c h_{c,i} − m_i/(t_i+β)
              = [s_i = 1]·Σ_{j<K} 1/(f_{i,j}+β) − m_i/(t_i+β)          (Bool; for s_i = 0 the h-term is 0·h)
```

Rows `i = 0 … u−1` are consecutive and `u < n`, so no wrap-around occurs; summing and using (B)
(`Z_0 = 0 = Z_u`):

```
(★)    0 = Z_u − Z_0 = Σ_{(i,j)∈Sel} 1/(f_{i,j}+β) − Σ_{i<u} m_i/(t_i+β).
```

Without (Bool) the same computation gives the **weighted** identity
`0 = Σ_{i<u} s_i Σ_j 1/(f_{i,j}+β) − Σ_{i<u} m_i/(t_i+β)` (on rows with `s_i ≠ 0`), and the conclusion of
4.5 becomes: for every value `v` outside the table, `Σ_{(i,j): f_{i,j}=v} s_i = 0`. With `s_i = 1`,
`s_{i'} = −1` and the same out-of-table input on rows `i`, `i'` this holds, so membership is *not* implied:
(Bool) is necessary.

### 4.5 Step 4: the rational-function identity, in polynomial form, and partial-fraction uniqueness

Define the **numerator polynomial**

```
N(X) := Σ_{(i,j)∈Sel} ∏_{v∈V, v≠f_{i,j}} (X + v)  −  Σ_{i<u} m_i · ∏_{v∈V, v≠t_i} (X + v)      ∈ F[X].
```

(`N/∏_{v∈V}(X+v)` is the rational function `R(X) = Σ_{Sel} 1/(X+f_{i,j}) − Σ_{i<u} m_i/(X+t_i)`.)

(a) `deg N ≤ D − 1` (each product has `D − 1` linear factors; `D ≥ 1` because `u ≥ 1`).

(b) For `β ∉ −V`: multiplying (★) by `∏_{v∈V}(β+v) ≠ 0` gives `N(β) = 0`.

(c) **`N(−v*) ≠ 0`.** Evaluate at `X = −v*` (`v* ∈ V_f ⊆ V`). A product `∏_{v∈V, v≠a}(−v*+v)` contains the
factor `v = v*`, hence vanishes, unless `a = v*`. So

```
N(−v*) = ( #{(i,j) ∈ Sel : f_{i,j} = v*} − Σ_{i<u, t_i = v*} m_i ) · ∏_{v∈V, v≠v*} (v − v*)
       =   c* · ∏_{v∈V, v≠v*} (v − v*),              c* := #{(i,j) ∈ Sel : f_{i,j} = v*} ∈ ℕ,
```

because no `t_i` equals `v*` (4.2). `1 ≤ c* ≤ |Sel| ≤ u·K`, so `c*·1_F ≠ 0` by (Char); the product of
differences of distinct field elements is non-zero. Hence `N ≠ 0`.

This is the uniqueness of the partial-fraction decomposition (linear independence of the functions
`1/(X + v)`, `v ∈ V`) in evaluation form: the coefficient of `1/(X+v*)` is read off by evaluating the
numerator at the pole. In the paper it is the lemma on fractional decompositions that precedes the
set-inclusion lemma (Haböck, ePrint 2022/1530, section 3; set inclusion is **Lemma 5**; I recall the
uniqueness statement as Lemma 4 but could not re-read the PDF, see section 8), and (c) together with (Char)
is the "only if" direction of Lemma 5 ("Let `F` be a field of characteristic `p > N` … `{a_i} ⊆ {b_i}` iff
there are `m_i` with `Σ 1/(X + a_i) = Σ m_i/(X + b_i)` in `F(X)`"). The proof here never forms `F(X)`.

(d) Put

```
Bad_β := (−V) ∪ roots(N),            |Bad_β| ≤ D + (D − 1) = 2D − 1 ≤ 2·(|Sel| + u) − 1 ≤ 2·u·(K+1) − 1.
```

If `β ∉ Bad_β` and (B), (H_c), (A) held, (b) would give `N(β) = 0`, contradicting `β ∉ roots(N)`. ∎

Remarks on the constant.

* The factor 2 is the price of the poles (3.2): they are genuinely bad for this multiplied-out formulation,
  so they cannot be dropped; a finer count is `|V_t| + |{repeated-input pole values}| + (D − 1)`.
* The informal literature quotes `(n + m)/|F|` for LogUp with `n` lookups and `m` table entries (e.g.
  Soukhanov, "Logup*", May 2025, p. 2: "Soundness error of this argument is (n+m)/|F|"), which is the root
  count of the numerator of total degree `n + m` without merging equal values and without a separate pole
  term. Our `2D − 1` with `D ≤ uK + u` is the same order.
* Per verifier run with several lookup arguments `ℓ` (shared `θ`, `β`):
  `|Bad_θ| ≤ Σ_ℓ (w_ℓ − 1)·u` and `|Bad_β| ≤ Σ_ℓ (2·u·(K_ℓ+1) − 1)`, by the union bound over the arguments
  that are violated (one violated argument suffices for the soundness statement; the sum is what a uniform
  statement over all arguments costs).

### 4.6 Where this sits in the whole soundness proof (interfaces)

* From the algebraic extractor: the polynomials behind the advice, fixed and instance commitments give the
  tables (all `n` rows, by evaluation on `H`; no degree bound is used here); the polynomial behind the `m`
  commitment gives `m`; those behind the helper and accumulator commitments give `h_c`, `Z`.
* From the quotient/vanishing argument (other report): except for bad `y` and bad `x`, every identity of
  1.5 vanishes on `H`, i.e. (B), (H_c), (A) hold as row identities for the extracted `h_c`, `Z`.
  The lookup block contributes `C + 2` identities to the `y`-combination and the degree bound of 1.2.
* This section: if the extracted tables violate `LookupSatisfied`, that is impossible unless `θ ∈ Bad_θ` or
  `β ∈ Bad_β`.
* Fiat-Shamir order needed (and true, 1.1): tables before `θ`; `m` before `β`; `h_c`, `Z` after `β`.

### 4.7 The converse directions

**(i) Verifier-side completeness of the lookup block (no prover).** Let `Z, m, h_c ∈ F[X]` and the column
polynomials be arbitrary, let the evaluation arguments of `Logup.expressions` be the true values
(`accumulatorEval = Z(x)`, `accumulatorNextEval = Z(ωx)`, `multiplicitiesEval = m(x)`,
`helperEvals[c] = h_c(x)`, `evals[q.index] = column(ω^{rot}·x)`, `l0 = L_0(x)`, `lLast = L_u(x)`,
`lBlind = Σ_{i>u} L_i(x)`), and assume the key is well formed (no panic of 3.6 other than `:460`) and

```
(NZ)    ∀ c, ∀ j ∈ J_c :  f_j(x) + β ≠ 0.
```

Then `Logup.expressions … = .ok #[I_bdry(x), I_help,0(x), …, I_help,C−1(x), I_acc(x)]`. Consequently, if the
identities hold on `H` and the quotient is the true quotient, the lookup block contributes exactly what the
quotient check expects, and the check passes. Under `¬(NZ)` the function returns the panic `logup.rs:460`
and `verify` rejects: the completeness statement must carry (NZ) (or be stated for the zero-safe variant
`lookupExpressionsVia zeroSafePartials`, `W/formal/Midfall/Reference/ZeroSafe.lean:112`, together with
`lookupExpressionsVia_cases`). For fixed polynomials, (NZ) fails for at most `Σ_j deg(f_j + β) ≤ K·D_in·(n−1)`
values of `x` (when no `f_j + β` is the zero polynomial), which is the size of the excluded set if one
prefers a counting statement.

**(ii) Satisfiability of the identities (guards against vacuity; optional).** If `LookupSatisfied` holds and
`u < char F` (or `char F = 0`), then for every `θ` there is an `m`, independent of `β`, such that for every
`β` outside the poles of all `n` rows (`β ≠ −f_{i,j}` for all `i < n`, `j < K`; `β ≠ −t_i` for `i < u`)
there are `h_c`, `Z` satisfying (B), (H_c), (A):

```
m_i     := ( Σ_{(i',j) : i'<u, f_{i',j} = t_i} s_{i'} ) / #{i' < u : t_{i'} = t_i}        (i < u; anything for i ≥ u)
h_{c,i} := Σ_{j∈J_c} 1/(f_{i,j}+β)                                                       (all i < n)
Z_0 := 0,   Z_{i+1} := Z_i + s_i·Σ_c h_{c,i} − m_i/(t_i+β)   (i < u),   Z_i arbitrary for i > u.
```

`Z_u = Σ_{v} (c_v − d_v)/(v+β)` with `c_v = Σ_{f_{i,j}=v} s_i`, `d_v = Σ_{t_i=v} m_i`; for `v ∈ V_t`,
`d_v = c_v` by the normalisation (needs the table count invertible: `≤ u < char F`); for `v ∉ V_t`,
`c_v = 0` because every selected input is in the table. No booleanity is needed in this direction. This is
the honest prover's construction (`prover.rs:385-449`, `:197-256`) read as an existence statement; it shows
that the hypothesis "polynomials satisfying the identities" of (i) is satisfiable exactly for the relation
of section 2, so neither the soundness lemma nor the completeness lemma is vacuous.

---

## 5. Proposed Lean 4 statements (Mathlib style)

**Status: not compiled** (the rules of this research task forbid running `lake`). Names are proposals. Every
Mathlib name used in a proof sketch was checked by `grep` in `L/mathlib` (section 6). The layering is:

```
5.1 CountsInject           characteristic hypothesis
5.2 compress               θ-compression and its collision count           (uses only Polynomial.card_roots')
5.3 logNum, core           the algebraic core, evaluation form             (no RatFunc)
5.4 Rows, LookupSatisfied  relation side
5.5 RowIdentities          polynomial side, read on the rows
5.6 lookup_sound           soundness lemma with its error
5.7 identity polynomials   bridge rows <-> polynomials <-> Reference
5.8 lookupVals bridge      verifier-side completeness of the lookup block (on top of the EXISTING `lookup_run`)
5.9 satisfiability         non-vacuity
```

```lean
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Lagrange
-- 5.7-5.8 additionally: Midfall.Reference.Exec.Logup, Midfall.Reference.ZeroSafe

open Polynomial Finset

namespace Midfall.Security.Logup

variable {F : Type*} [Field F] [DecidableEq F]
```

### 5.1 The characteristic hypothesis

```lean
/-- **Counts up to `L` do not vanish in `F`.** None of `1, …, L` is zero in `F`.
    In words: a number of occurrences that is at most `L` is zero in the field only if it is zero.
    Holds for `L < p` when `F` has characteristic `p` (`CountsInject.of_lt`) and for every `L` in
    characteristic zero. (Upstream ArkLib calls the same notion `NatCastNeZeroUpTo`; it is not in the
    pinned revision.) -/
def CountsInject (F : Type*) [AddGroupWithOne F] (L : ℕ) : Prop :=
  ∀ k : ℕ, 0 < k → k ≤ L → (k : F) ≠ 0

/-- Strategy: `(k : F) = 0` gives `p ∣ k` (`CharP.cast_eq_zero_iff`), so `p ≤ k ≤ L < p`. -/
theorem CountsInject.of_lt (p : ℕ) [CharP F p] {L : ℕ} (h : L < p) : CountsInject F L := by
  intro k hk hkL hz
  have hdvd : p ∣ k := (CharP.cast_eq_zero_iff F p k).1 hz
  exact absurd (Nat.le_of_dvd hk hdvd) (by omega)

theorem CountsInject.mono {L L' : ℕ} (h : CountsInject F L) (hL : L' ≤ L) : CountsInject F L' :=
  fun k hk hk' => h k hk (hk'.trans hL)
```

### 5.2 θ-compression

```lean
/-- **θ-compression of a tuple**: `a₀·θ^(w-1) + a₁·θ^(w-2) + … + a_{w-1}`.
    This is `fold(F::ZERO, |acc, e| acc * theta + e)` (`logup.rs:435-439`, `Logup.lean:271`);
    see `compress_eq_foldl`. -/
def compress {w : ℕ} (θ : F) (a : Fin w → F) : F :=
  ∑ k : Fin w, a k * θ ^ (w - 1 - (k : ℕ))

/-- The compression as a polynomial in the challenge. -/
noncomputable def compressPoly {w : ℕ} (a : Fin w → F) : F[X] :=
  ∑ k : Fin w, C (a k) * X ^ (w - 1 - (k : ℕ))

/-- The definition agrees with the fold the verifier runs. Strategy: induction on `w` (`Fin.sum_univ_castSucc`,
    `List.ofFn_succ'`, `List.foldl_concat`). -/
theorem compress_eq_foldl {w : ℕ} (θ : F) (a : Fin w → F) :
    compress θ a = (List.ofFn a).foldl (fun acc v => acc * θ + v) 0 := by
  sorry -- sketch above

theorem eval_compressPoly {w : ℕ} (θ : F) (a : Fin w → F) :
    (compressPoly a).eval θ = compress θ a := by
  simp [compressPoly, compress, eval_finsetSum]

theorem natDegree_compressPoly_le {w : ℕ} (a : Fin w → F) :
    (compressPoly a).natDegree ≤ w - 1 := by
  sorry -- `natDegree_sum_le_of_forall_le`, each term `natDegree_C_mul_le` + `natDegree_X_pow_le`

/-- Different tuples give different polynomials: the coefficient of `X^(w-1-k)` is `a k`. -/
theorem compressPoly_injective {w : ℕ} :
    Function.Injective (compressPoly (F := F) (w := w)) := by
  sorry -- read `coeff (compressPoly a) (w-1-k) = a k`; the exponents `w-1-k` are distinct for `k < w`

/-- **Compression keeps one tuple out of a table, except for few θ.**
    In words: if the tuple `a` is none of the tuples `b i`, `i ∈ T`, then for all `θ` outside a set of at
    most `(w - 1) * #T` values the compressed `a` is none of the compressed `b i`.
    This is the whole cost of proving "tuple in table" through compressed values (section 4.2).
    Strategy: `Bad := T.biUnion fun i => (compressPoly a - compressPoly (b i)).roots.toFinset`; each summand
    is a non-zero polynomial (`compressPoly_injective`) of degree `≤ w - 1`
    (`natDegree_sub_le`, `natDegree_compressPoly_le`), so it has at most `w - 1` roots (`card_roots'`,
    `Multiset.toFinset_card_le`); `Finset.card_biUnion_le`. -/
theorem card_compress_collision_le {w : ℕ} {ι : Type*} (T : Finset ι) (b : ι → Fin w → F)
    (a : Fin w → F) (ha : ∀ i ∈ T, b i ≠ a) :
    ∃ Bad : Finset F, Bad.card ≤ (w - 1) * T.card ∧
      ∀ θ ∉ Bad, ∀ i ∈ T, compress θ (b i) ≠ compress θ a := by
  sorry
```

### 5.3 The algebraic core (evaluation form of partial-fraction uniqueness)

```lean
section Core
variable {ι κ : Type*}

/-- **Numerator of a sum of simple fractions.** For a finite set `V` of values containing all `a k`,
    `logNum V S a c = ∑ k ∈ S, c k * ∏ v ∈ V \ {a k}, (X + v)` is the numerator of
    `∑ k ∈ S, c k / (X + a k)` over the common denominator `∏ v ∈ V, (X + v)`. -/
noncomputable def logNum (V : Finset F) (S : Finset ι) (a c : ι → F) : F[X] :=
  ∑ k ∈ S, C (c k) * ∏ v ∈ V.erase (a k), (X + C v)

/-- The numerator has degree below the number of values. Strategy: each product has `#V - 1` monic linear
    factors (`natDegree_prod_le`, `natDegree_X_add_C`, `card_erase_of_mem`), then
    `natDegree_sum_le_of_forall_le`. -/
theorem natDegree_logNum_lt {V : Finset F} (hV : V.Nonempty) {S : Finset ι} {a : ι → F} (c : ι → F)
    (ha : ∀ k ∈ S, a k ∈ V) : (logNum V S a c).natDegree < V.card := by
  sorry

/-- **Reading a coefficient at its pole.** At `X = -v` every product that still contains the factor
    `X + v` vanishes; what is left is the net weight of `v` times a non-zero product of differences.
    Strategy: `eval_finsetSum`, `eval_mul`, `eval_prod`; for `a k ≠ v` use `prod_eq_zero` at `v`
    (`mem_erase`); for `a k = v` the product is `∏ w ∈ V.erase v, (w - v)`; `sum_filter`. -/
theorem eval_neg_logNum {V : Finset F} {S : Finset ι} {a : ι → F} (c : ι → F) {v : F} (hv : v ∈ V) :
    (logNum V S a c).eval (-v) = (∑ k ∈ S with a k = v, c k) * ∏ w ∈ V.erase v, (w - v) := by
  sorry

/-- **Away from the poles the numerator is the sum of fractions times the common denominator.**
    Strategy: `mul_prod_erase` gives `∏ v ∈ V, (β + v) = (β + a k) * ∏ v ∈ V.erase (a k), (β + v)`;
    `field_simp`. -/
theorem eval_logNum_of_ne {V : Finset F} {S : Finset ι} {a : ι → F} (c : ι → F) {β : F}
    (ha : ∀ k ∈ S, a k ∈ V) (hβ : ∀ v ∈ V, β + v ≠ 0) :
    (logNum V S a c).eval β = (∑ k ∈ S, c k / (β + a k)) * ∏ v ∈ V, (β + v) := by
  sorry

/-- **Uniqueness of partial fractions with simple poles, polynomial form** (the statement behind
    Haböck, ePrint 2022/1530, section 3: equal sums of fractions have equal multiplicity functions).
    In words: the numerator is the zero polynomial exactly when every value has net weight zero.
    Not needed for soundness (only `eval_neg_logNum` is); kept as the readable form of the core.
    Strategy: `→` by `eval_neg_logNum` and `prod_ne_zero_iff`; `←` by
    `Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero` on the `#V` points `-v`. -/
theorem logNum_eq_zero_iff {V : Finset F} {S : Finset ι} {a : ι → F} (c : ι → F)
    (ha : ∀ k ∈ S, a k ∈ V) :
    logNum V S a c = 0 ↔ ∀ v ∈ V, ∑ k ∈ S with a k = v, c k = 0 := by
  sorry

/-- **LogUp core, counting form.**
    Two families of weighted simple fractions, `c k / (X + a k)` for `k ∈ S` and `m k / (X + b k)` for
    `k ∈ T`. If their net weights differ at one value `v`, then outside a set of at most `2 * #V - 1`
    challenges (`V` the set of all values) the challenge `β` is not a pole and the two sums of fractions
    are different at `β`.
    The `2 * #V - 1` is `#V` poles plus at most `#V - 1` roots of the difference of the numerators.
    Strategy:
      `V := S.image a ∪ T.image b`, `N := logNum V S a c - logNum V T b m`.
      `v ∈ V`, else both net weights are empty sums.
      `N.eval (-v) ≠ 0` by `eval_neg_logNum` twice, `sub_mul`, `hv`, `prod_ne_zero_iff`, `ne_of_mem_erase`.
      `N.natDegree < #V` by `natDegree_sub_le` and `natDegree_logNum_lt`.
      `Bad := V.image (-·) ∪ N.roots.toFinset`; `card_union_le`, `card_image_le`,
      `Multiset.toFinset_card_le`, `card_roots'`.
      For `β ∉ Bad`: not a pole (`mem_image`); if the sums were equal, `eval_logNum_of_ne` twice gives
      `N.eval β = 0`, so `β ∈ N.roots` (`mem_roots`). -/
theorem card_bad_logSum_le (S : Finset ι) (T : Finset κ) (a c : ι → F) (b m : κ → F) (v : F)
    (hv : ∑ k ∈ S with a k = v, c k ≠ ∑ k ∈ T with b k = v, m k) :
    ∃ Bad : Finset F, Bad.card ≤ 2 * (S.image a ∪ T.image b).card - 1 ∧
      ∀ β ∉ Bad, (∀ k ∈ S, β + a k ≠ 0) ∧ (∀ k ∈ T, β + b k ≠ 0) ∧
        ∑ k ∈ S, c k / (β + a k) ≠ ∑ k ∈ T, m k / (β + b k) := by
  sorry

/-- **Set inclusion by logarithmic derivatives, evaluation form**
    (Haböck, ePrint 2022/1530, Lemma 5, the direction "equal sums ⟹ inclusion", with its error).
    In words: if some input value `f i₀` is not a table value, then whatever multiplicities `m` the
    prover picks, for all `β` outside a set of at most `2 * (#inputs + #table rows) - 1` values no
    denominator vanishes and `∑ 1/(β + f i) ≠ ∑ m k/(β + t k)`.
    Hypothesis `hchar`: the number of inputs is below the characteristic; without it the statement is
    false (`p` copies of one value outside the table).
    Strategy: `card_bad_logSum_le` with `S = univ`, `c = 1`, `v = f i₀`. The left net weight is
    `(#{i | f i = f i₀} : F)`, non-zero by `hchar` (the count is positive, `i₀` is in it, and at most
    `Fintype.card ι`); the right one is an empty sum. `card_union_le`, `card_image_le`. -/
theorem card_bad_logup_le_of_not_mem [Fintype ι] [Fintype κ] (f : ι → F) (t m : κ → F)
    (hchar : CountsInject F (Fintype.card ι)) (i₀ : ι) (hi₀ : ∀ k, t k ≠ f i₀) :
    ∃ Bad : Finset F, Bad.card ≤ 2 * (Fintype.card ι + Fintype.card κ) - 1 ∧
      ∀ β ∉ Bad, (∀ i, β + f i ≠ 0) ∧ (∀ k, β + t k ≠ 0) ∧
        ∑ i, (β + f i)⁻¹ ≠ ∑ k, m k / (β + t k) := by
  sorry

end Core
```

Sketch of the central proof, close to final form (to show the size):

```lean
-- inside card_bad_logSum_le
  classical
  set V := S.image a ∪ T.image b with hVdef
  have haV : ∀ k ∈ S, a k ∈ V := fun k hk => mem_union_left _ (mem_image_of_mem a hk)
  have hbV : ∀ k ∈ T, b k ∈ V := fun k hk => mem_union_right _ (mem_image_of_mem b hk)
  have hvV : v ∈ V := by
    by_contra hnot
    refine hv ?_
    rw [sum_eq_zero, sum_eq_zero]   -- both filters are empty: `a k = v` would put `v` in `V`
    all_goals sorry
  set N : F[X] := logNum V S a c - logNum V T b m with hN
  have hNv : N.eval (-v) ≠ 0 := by
    rw [hN, eval_sub, eval_neg_logNum c hvV, eval_neg_logNum m hvV, ← sub_mul]
    exact mul_ne_zero (sub_ne_zero.2 hv)
      (prod_ne_zero_iff.2 fun w hw => sub_ne_zero.2 (ne_of_mem_erase hw))
  have hN0 : N ≠ 0 := fun h => hNv (by rw [h, eval_zero])
  have hdeg : N.natDegree < V.card :=
    (natDegree_sub_le _ _).trans_lt
      (max_lt (natDegree_logNum_lt ⟨v, hvV⟩ c haV) (natDegree_logNum_lt ⟨v, hvV⟩ m hbV))
  refine ⟨V.image (fun w => -w) ∪ N.roots.toFinset, ?_, fun β hβ => ?_⟩
  · calc (V.image (fun w => -w) ∪ N.roots.toFinset).card
        ≤ (V.image fun w => -w).card + N.roots.toFinset.card := card_union_le _ _
      _ ≤ V.card + N.natDegree :=
          add_le_add card_image_le ((Multiset.toFinset_card_le _).trans (card_roots' N))
      _ ≤ 2 * V.card - 1 := by omega
  · have hpole : ∀ w ∈ V, β + w ≠ 0 := fun w hw h0 =>
      hβ (mem_union_left _ (mem_image.2 ⟨w, hw, by linear_combination -h0⟩))   -- -w = β
    refine ⟨fun k hk => hpole _ (haV k hk), fun k hk => hpole _ (hbV k hk), fun heq => ?_⟩
    have : N.eval β = 0 := by
      rw [hN, eval_sub, eval_logNum_of_ne c haV hpole, eval_logNum_of_ne m hbV hpole, heq, sub_self]
    exact hβ (mem_union_right _ (Multiset.mem_toFinset.2 ((mem_roots hN0).2 this)))
```

### 5.4 The relation side

```lean
/-- **Row values of one lookup argument**: the selector, the `K` input tuples and the table tuple, as
    functions of the row. `w` is the lookup width, `K` the number of parallel lookups, `n` the number of
    rows. For a `LogupBatchedArgument` these are the row values of `selector`, `inputExpressions[j][k]`
    and `tableExpressions[k]` under a full assignment of the columns and the phase challenges. -/
structure Rows (F : Type*) (n K w : ℕ) where
  sel   : Fin n → F
  input : Fin n → Fin K → Fin w → F
  table : Fin n → Fin w → F

variable {n K w : ℕ}

/-- **The lookup relation** ("tuple in table", before compression).
    In words: on every active row `i < u` whose selector is non-zero, each of the `K` input tuples is the
    table tuple of some active row.
    `u` is the number of active rows, `n - blinding_factors - 1`. The last row and the blinding rows are on
    neither side; there is no table selector: every active row of the table expressions is an entry. -/
def LookupSatisfied (u : ℕ) (R : Rows F n K w) : Prop :=
  ∀ i : Fin n, (i : ℕ) < u → R.sel i ≠ 0 →
    ∀ j : Fin K, ∃ i' : Fin n, (i' : ℕ) < u ∧ R.input i j = R.table i'

/-- **The selector is 0 or 1 on the active rows.** A fact about the key (keygen writes `0/1` into the
    fixed column of a complex selector, `circuit.rs:2160-2202`), not checked by the verifier.
    Soundness is false without it (section 4.4). To be a clause of `KeyOf circuit vk`. -/
def SelectorBoolean (u : ℕ) (R : Rows F n K w) : Prop :=
  ∀ i : Fin n, (i : ℕ) < u → R.sel i = 0 ∨ R.sel i = 1

/-- The relation is ArkLib's `Lookup.relation` (pinned revision,
    `ArkLib/ProofSystem/ConstraintSystem/Lookup.lean`) on the list of selected input tuples and the list
    of active table tuples. Stated so that the relation is tied to the library notion. -/
theorem lookupSatisfied_iff_arklib (u : ℕ) (R : Rows F n K w) :
    LookupSatisfied u R ↔
      (((List.finRange n).filter fun i => (i : ℕ) < u ∧ R.sel i ≠ 0).flatMap
          (fun i => (List.finRange K).map (R.input i)),
        ((List.finRange n).filter fun i => (i : ℕ) < u).map R.table)
        ∈ (Lookup.relation : Set (List (Fin w → F) × List (Fin w → F))) := by
  sorry -- unfold; `List.mem_flatMap`, `List.mem_filter`, `List.mem_map`
```

Bridge to the Reference types (depends on the row semantics of `Expression` that the circuit-relation
layer defines; `Assignment.evalRow asg i e` below stands for "the value of expression `e` on row `i`",
cells read at `(i + rotation) mod n`, challenges read from the assignment):

```lean
/-- All input tuples and the table tuple of a lookup have the same width `w`
    (true after `BatchedArgument::new`, `logup.rs:290-301`; not enforced by the Lean type). Needed: with
    ragged tuples the compression identifies `[0, a]` and `[a]` for every `θ`. -/
def WidthUniform (L : Midfall.Halo2.LogupBatchedArgument F) (w : ℕ) : Prop :=
  L.tableExpressions.size = w ∧ ∀ e ∈ L.inputExpressions, e.size = w

-- def rowsOf (asg : Assignment F n) (L : LogupBatchedArgument F) (hw : WidthUniform L w)
--     (hK : L.inputExpressions.size = K) : Rows F n K w := …
```

### 5.5 The polynomial side, read on the rows

```lean
/-- **The LogUp identities on the rows**, for compressed values: `s` selector, `f i j` compressed inputs,
    `t` compressed table, `m` multiplicities, `h c` helper of chunk `c`, `Z` accumulator. `chunk c` is the
    set of input indices of chunk `c`. This is what "the three identities of `Logup.expressions` vanish on
    the domain" says row by row (section 1.2):
    * `boundary_*`: `(l_0 + l_last) * Z` vanishes on the domain;
    * `helper`: on ALL rows (no `l_active` factor), `h * ∏ (f + β) = ∑ ∏_{k ≠ j} (f_k + β)`;
    * `accumulator`: on the active rows, `(Z(next) - Z - s * ∑ h) * (t + β) + m = 0`. -/
structure RowIdentities {C : ℕ} (u : ℕ) (hu : u < n)
    (s : Fin n → F) (f : Fin n → Fin K → F) (t m : Fin n → F) (β : F)
    (chunk : Fin C → Finset (Fin K)) (h : Fin C → Fin n → F) (Z : Fin n → F) : Prop where
  boundary_first : Z ⟨0, by omega⟩ = 0
  boundary_last : Z ⟨u, hu⟩ = 0
  helper : ∀ (c : Fin C) (i : Fin n),
    h c i * ∏ j ∈ chunk c, (f i j + β) = ∑ j ∈ chunk c, ∏ k ∈ (chunk c).erase j, (f i k + β)
  accumulator : ∀ (i : Fin n) (hi : (i : ℕ) < u),
    (Z ⟨i + 1, by omega⟩ - Z i - s i * ∑ c, h c i) * (t i + β) + m i = 0

/-- The chunks partition the inputs (true for `chunkByDegree`; from `rustChunks`). -/
def ChunksPartition {C : ℕ} (chunk : Fin C → Finset (Fin K)) : Prop :=
  ∀ j : Fin K, ∃! c : Fin C, j ∈ chunk c
```

### 5.6 The soundness lemma with its error

```lean
/-- **LogUp soundness on the rows, with explicit bad-challenge sets.**
    Hypotheses: the selector is boolean on the active rows; the number of selected lookups cannot reach
    the characteristic (`u * K` counts do not vanish); the chunks partition the inputs; the lookup
    relation FAILS.
    Conclusion, in the order of the transcript:
    * there is a set of at most `(w - 1) * u` bad `θ`;
    * for every other `θ` and every multiplicity column `m` (chosen by the prover knowing `θ`), there is a
      set of at most `2 * (u * (K + 1)) - 1` bad `β`;
    * for every other `β` there are NO helper columns `h` and accumulator column `Z` that satisfy the
      identities on the rows.
    In words: a prover whose tables violate the lookup relation can make the lookup identities hold on the
    domain only if `θ` or `β` falls in a small set fixed before that challenge is drawn.
    Not vacuous: `u ≥ 1` follows from the failure of the relation, so both bounds are honest numbers, and
    `rowIdentities_exists_of_lookupSatisfied` shows the identities are satisfiable when the relation holds.
    Strategy (section 4):
      1. `hviol` gives `i₀ < u`, `j₀` with `R.sel i₀ = 1` and `R.input i₀ j₀ ≠ R.table i'` for all
         active `i'`.
      2. `card_compress_collision_le` with `T := univ.filter (· < u)`, `b := R.table`,
         `a := R.input i₀ j₀` gives `BadTheta` (`card_filter_le`/`Fin` count `≤ u`).
      3. Fix `θ ∉ BadTheta` and `m`. Apply `card_bad_logup_le_of_not_mem` with
         `ι := {p : Fin n × Fin K // (p.1 : ℕ) < u ∧ R.sel p.1 = 1}` (card `≤ u * K`),
         `κ := {i : Fin n // (i : ℕ) < u}` (card `= u`), `f p := compress θ (R.input p.1.1 p.1.2)`,
         `t i := compress θ (R.table i)`, `m i := m i`. Gives `BadBeta`.
      4. Fix `β ∉ BadBeta` and suppose `RowIdentities`. On a selected active row all `f + β ≠ 0`, so
         `helper` gives `h c i = ∑ j ∈ chunk c, (f i j + β)⁻¹` (`mul_prod_erase`, `field_simp`), and
         `ChunksPartition` gives `∑ c, h c i = ∑ j, (f i j + β)⁻¹` (`sum_biUnion` / `sum_fiberwise`).
         `accumulator` and `t i + β ≠ 0` give the step
         `Z (i+1) - Z i = (if sel = 1 then ∑ j, (f i j + β)⁻¹ else 0) - m i / (t i + β)`.
         Induction on `i ≤ u` (or `Finset.sum_range_sub`) and the two boundary values give
         `∑ (selected) (β + f)⁻¹ = ∑ (active) m / (β + t)`, contradicting step 3. -/
theorem lookup_sound {C : ℕ} (u : ℕ) (hu : u < n) (R : Rows F n K w)
    (chunk : Fin C → Finset (Fin K)) (hchunk : ChunksPartition chunk)
    (hbool : SelectorBoolean u R)
    (hchar : CountsInject F (u * K))
    (hviol : ¬ LookupSatisfied u R) :
    ∃ BadTheta : Finset F, BadTheta.card ≤ (w - 1) * u ∧
      ∀ θ ∉ BadTheta, ∀ m : Fin n → F,
        ∃ BadBeta : Finset F, BadBeta.card ≤ 2 * (u * (K + 1)) - 1 ∧
          ∀ β ∉ BadBeta, ∀ (h : Fin C → Fin n → F) (Z : Fin n → F),
            ¬ RowIdentities u hu R.sel (fun i j => compress θ (R.input i j))
                (fun i => compress θ (R.table i)) m β chunk h Z := by
  sorry
```

Notes on the statement.

* The quantifier order `∃ BadTheta, ∀ θ ∉ …, ∀ m, ∃ BadBeta, ∀ β ∉ …, ∀ h Z` is the transcript order
  (1.1). `BadBeta` may depend on `θ` and `m`, not on `h`, `Z`. This is the form that a round-by-round
  soundness proof (ArkLib `Interaction/Core/Security/RoundByRound.lean`) consumes: the "doomed" predicate
  after the `θ` round is "the compressed violation survives", after the `β` round "the numerator does not
  vanish and `β` is no pole".
* `m`, `h`, `Z` are arbitrary functions on the rows: no degree bound, so the lemma applies to whatever
  polynomials the algebraic extractor returns, evaluated on the domain.
* A corollary for a whole constraint system takes the union of the bad sets over `cs.lookups`
  (`Finset.card_biUnion_le`).
* Variant without (Bool) (not recommended as the main statement): conclude
  `∀ v ∉ table values, ∑ (i,j) with f i j = v, sel i = 0`.

### 5.7 Identity polynomials and the bridge to the rows

```lean
/-- The three identity polynomials of one lookup argument (section 1.2). `ω` generates the domain;
    `l0`, `lLast`, `lActive` are the Lagrange combinations of section 1.1; `f j` are the compressed input
    polynomials, `t` the compressed table polynomial, `s` the selector polynomial. -/
noncomputable def idBoundary (l0 lLast Z : F[X]) : F[X] := (l0 + lLast) * Z

noncomputable def idHelper (hc : F[X]) (J : Finset (Fin K)) (f : Fin K → F[X]) (β : F) : F[X] :=
  hc * ∏ j ∈ J, (f j + C β) - ∑ j ∈ J, ∏ k ∈ J.erase j, (f k + C β)

noncomputable def idAccumulator (ω : F) (lActive Z m s t hsum : F[X]) (β : F) : F[X] :=
  ((Z.comp (C ω * X) - Z - s * hsum) * (t + C β) + m) * lActive

/-- **The identities vanish on the domain iff the row identities hold.**
    `rows P i := P.eval (ω ^ (i : ℕ))`. Hypotheses: `ω` is a primitive `n`-th root of unity; `l0`, `lLast`,
    `lActive` take the values `[i = 0]`, `[i = u]`, `[i < u]` on the domain (facts of the Lagrange layer,
    shared with the permutation and trash arguments).
    Strategy: evaluate; `eval_mul`, `eval_comp`, `eval_prod`, `eval_finsetSum`;
    `ω * ω ^ i = ω ^ (i + 1)`. -/
theorem rowIdentities_iff_eval_eq_zero … : RowIdentities u hu … ↔
    (∀ i : Fin n, (idBoundary l0 lLast Z).eval (ω ^ (i : ℕ)) = 0) ∧
    (∀ c (i : Fin n), (idHelper (hpoly c) (chunk c) f β).eval (ω ^ (i : ℕ)) = 0) ∧
    (∀ i : Fin n, (idAccumulator ω lActive Z m s t (∑ c, hpoly c) β).eval (ω ^ (i : ℕ)) = 0) := by
  sorry
```

(The compressed polynomials are `f j = ∑ k, C (θ ^ (w-1-k)) * ê_{j,k}`; that `(f j).eval (ω^i)` is
`compress θ` of the row values is the homomorphism property of expression evaluation, shared with the
gates.)

### 5.8 Verifier-side completeness of the lookup block

**The first half already exists in the project, proved and without `sorry`.**
`W/formal/Midfall/Proofs/Algebra/Stages/QuotientV/Lookup.lean` (423 lines, no `sorry`; `lookup_ok` and
`lookup_zeroSafe` are listed under `#print axioms` at `W/formal/Midfall/Proofs/Checks.lean:617-618`)
characterises `Logup.expressions` as an inversion-free list of values, or the panic:

```lean
-- W/formal/Midfall/Proofs/Algebra/Stages/QuotientV/Lookup.lean:369-377   (EXISTING, verbatim)
theorem lookup_run {ev : Logup.Evals (Fr q)} {l : LogupChunkedArgument (Fr q)}
    (hv : ∀ e, e = l.selector ∨ e ∈ l.tableExpressions ∨
        (∃ c ∈ l.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    match Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst
      a.chal with
    | .ok es => es.toList = lookupVals a ev l ∧ ¬ ZeroDen a ev l
    | .error e => e = .panic lookupInvertSite ∧ ZeroDen a ev l
```

with (`W/formal/Midfall/Proofs/Algebra/Stages/Quotient.lean`, verbatim):

```lean
-- :78   structure IdIn (F : Type)   -- advice fixed inst chal sigma sets lookups trash theta beta gamma tau x l0 lLast lBlind
-- :158  def exprT (e : Expression (Fr q)) : Fr q :=
--         okD 0 (Expression.evaluate (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e)
-- :163  def compT (c : Fr q) (es : Array (Expression (Fr q))) : Fr q :=
--         es.toList.foldl (fun s e => s * c + exprT a e) 0
-- :190  def othersSum {F : Type} [CommSemiring F] : List F → F
--         | [] => 0 | f :: fs => fs.prod + f * othersSum fs
-- :195  def densT (chunk : Array (Array (Expression (Fr q)))) : List (Fr q) :=
--         chunk.toList.map fun es => compT a a.theta es + a.beta
-- :203  def lookupVals (ev : Logup.Evals (Fr q)) (l : LogupChunkedArgument (Fr q)) : List (Fr q) :=
--         let pairs := l.inputExpressionChunks.toList.zip ev.helperEvals.toList
--         [(a.l0 + a.lLast) * ev.accumulatorEval] ++
--         pairs.map (fun c => c.2 * (densT a c.1).prod - othersSum (densT a c.1)) ++
--         [((ev.accumulatorNextEval - ev.accumulatorEval - exprT a l.selector * (pairs.map (·.2)).sum) *
--             (compT a a.theta l.tableExpressions + a.beta) + ev.multiplicitiesEval) *
--           (1 - (a.lLast + a.lBlind))]
```

and `ZeroDen` (`Lookup.lean:284`): some compressed input plus `beta` of some chunk that has a helper
evaluation is 0. Same file: `lookup_zeroSafe` (`:387`, the zero-safe verifier always returns `lookupVals`),
`lookupVia_run` (`:305`), `othersSum_inv` (`:104`: `c * othersSum fs = (fs.map fun f => c * fs.prod * f⁻¹).sum`
for non-zero `fs`), `sum_prod_erase` (`:188`), `compress_ok` (`:127`). The hypothesis `hv` is discharged for
planned keys by `lookups_lowered` (`QuotientV/Identities.lean:207`) with `evaluate_ok`
(`QuotientEval.lean:89`); the loop over the lookups is `partiallyVia_ok` (`Identities.lean:305`).

Consequences for the plan:

* `lookupVals` IS section 1.3 in Lean, in the multiplied-out form (`othersSum` is
  `Σ_j ∏_{k≠j}(f_k+β)`), so the security layer does **not** have to open `Logup.expressions` again.
* The panic is already isolated as the second branch with the exact event `ZeroDen`.
* `lookupVals` pairs chunks with helper evaluations by `zip`: with fewer helper evaluations than chunks,
  identities are silently dropped. The security layer must use the shape fact
  `ev.helperEvals.size = l.inputExpressionChunks.size` on the verify path (the reader reads `numChunks`
  evaluations, `Logup.lean:180-189`; I did not find this as a named lemma: section 8).

What remains to state is the second half, which ties `lookupVals` to polynomials:

```lean
/-- **`lookupVals` is the value at `x` of the three kinds of identity polynomial.**
    Hypotheses, all "the values in `a` and `ev` are the true values":
    * `hexpr`: for every expression `e` of the lookup, `exprT a e = (polyOf e).eval a.x`, where
      `polyOf e : F[X]` is `e` with each query `(column, rotation r)` replaced by `column.comp (C (ω^r) * X)`
      and each challenge by its constant (the homomorphism lemma of expression evaluation, shared with
      the gates);
    * `ev.accumulatorEval = Z.eval a.x`, `ev.accumulatorNextEval = Z.eval (ω * a.x)`,
      `ev.multiplicitiesEval = m.eval a.x`, `ev.helperEvals = Array.ofFn fun c => (hpoly c).eval a.x`;
    * `a.l0 = l0.eval a.x`, `a.lLast = lLast.eval a.x`, `1 - (a.lLast + a.lBlind) = lActive.eval a.x`.
    Conclusion: the list is `[idBoundary, idHelper 0, …, idHelper (C-1), idAccumulator]` evaluated at `a.x`.
    No prover, no hypothesis on `β`: the statement is about the inversion-free values.
    Strategy: `eval_mul`, `eval_sub`, `eval_add`, `eval_comp`, `eval_prod`, `eval_finsetSum`;
    `othersSum` of a list is `∑ j, ∏ k ≠ j` (`sum_prod_erase`, `Lookup.lean:188`); `compT` is `compress`
    (`compress_eq_foldl`). -/
theorem lookupVals_eq_eval_identities … :
    lookupVals a ev l =
      [(idBoundary l0 lLast Z).eval a.x]
        ++ List.ofFn (fun c : Fin C => (idHelper (hpoly c) (chunk c) f a.beta).eval a.x)
        ++ [(idAccumulator ω lActive Z m s t (∑ c, hpoly c) a.beta).eval a.x] := by
  sorry

/-- **Verifier-side completeness, lookup block** (corollary of `lookup_run` and the lemma above).
    If the values are the true values and no compressed input plus `β` vanishes at `x` (`¬ ZeroDen a ev l`),
    then `Logup.expressions … = .ok es` with `es.toList` the values at `x` of the identity polynomials, in
    order. If a denominator vanishes, the result is `.error (.panic lookupInvertSite)`: this exclusion
    cannot be removed for `Reference.verify` (it can for the zero-safe verifier, `lookup_zeroSafe`).
    Consequence for the global completeness theorem: if moreover the identity polynomials vanish on the
    domain, each is `(X^n - 1)` times a quotient, and the lookup block contributes to the `y`-combination
    exactly what the quotient check expects. -/
theorem lookup_block_complete … (hnz : ¬ ZeroDen a ev l) :
    ∃ es, Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta l a.advice a.fixed a.inst a.chal
        = .ok es ∧
      es.toList = [(idBoundary l0 lLast Z).eval a.x]
        ++ List.ofFn (fun c : Fin C => (idHelper (hpoly c) (chunk c) f a.beta).eval a.x)
        ++ [(idAccumulator ω lActive Z m s t (∑ c, hpoly c) a.beta).eval a.x] := by
  sorry -- `have := lookup_run hv; split at this` and `lookupVals_eq_eval_identities`
```

The same lemma `lookupVals_eq_eval_identities` serves **soundness**: there the extractor's polynomials give
the true values, `lookup_run` (first branch, since `verify` accepted) gives `es.toList = lookupVals a ev l`,
and the quotient argument turns "the combination of these values equals `h(x)·(x^n − 1)`" into "the
identity polynomials vanish on the domain" (`rowIdentities_iff_eval_eq_zero`, 5.7).

### 5.9 Satisfiability (non-vacuity; optional but recommended)

```lean
/-- **The identities can be satisfied exactly when the relation holds** (existence direction).
    If the lookup relation holds and counts up to `u` do not vanish in `F`, then for every `θ` there is a
    multiplicity column `m`, chosen before `β`, such that for every `β` that is no pole (no compressed
    input of any row and no compressed active table value equals `-β`) there are helper columns and an
    accumulator column satisfying the row identities.
    Purpose: shows that `lookup_sound` is not vacuous and that the hypothesis of the completeness lemma can
    be met; this is the honest prover's construction (`prover.rs:385-449`, `:197-256`) as an existence
    statement. No booleanity needed.
    Strategy: `m i := (∑ selected (i',j) with f i' j = t i, sel i') / #{i' < u | t i' = t i}`,
    `h c i := ∑ j ∈ chunk c, (f i j + β)⁻¹`, `Z` the running sum; `Z u = 0` by regrouping both sums by
    value (`sum_fiberwise`). -/
theorem rowIdentities_exists_of_lookupSatisfied {C : ℕ} (u : ℕ) (hu : u < n) (R : Rows F n K w)
    (chunk : Fin C → Finset (Fin K)) (hchunk : ChunksPartition chunk)
    (hchar : CountsInject F u) (hsat : LookupSatisfied u R) (θ : F) :
    ∃ m : Fin n → F, ∀ β : F,
      (∀ i j, compress θ (R.input i j) + β ≠ 0) →
      (∀ i : Fin n, (i : ℕ) < u → compress θ (R.table i) + β ≠ 0) →
      ∃ (h : Fin C → Fin n → F) (Z : Fin n → F),
        RowIdentities u hu R.sel (fun i j => compress θ (R.input i j))
          (fun i => compress θ (R.table i)) m β chunk h Z := by
  sorry

end Midfall.Security.Logup
```

### 5.10 Checks against vacuity of these statements

| statement | could it be vacuous? | guard |
|---|---|---|
| `lookup_sound` | hypotheses contradictory? | `hviol` is satisfiable (any table with an out-of-table selected input); `hbool`, `hchar`, `hchunk` are independent of it. Conclusion non-trivial: bounds are far below `|F|`. |
| `lookup_sound` | conclusion trivially true because `RowIdentities` is unsatisfiable? | `rowIdentities_exists_of_lookupSatisfied` (5.9) |
| `lookup_sound` | `BadBeta := univ` allowed? | no: `card ≤ 2u(K+1) − 1`; the global theorem must require this to be `< |challenge set|` |
| `card_bad_logSum_le` | `2 * #V - 1` underflow when `V = ∅`? | `hv` forces `v ∈ V` |
| `lookup_block_complete` | hypothesis `hv` of `lookup_run` unsatisfiable? | discharged for planned keys by `lookups_lowered` (`QuotientV/Identities.lean:207`); the known-answer check `expressionsKats_ok` (`Logup.lean:412`, `#guard` at `:457`) is a concrete instance of the `.ok` branch |
| `LookupSatisfied` | too weak (e.g. `u = 0`)? | the global statement must carry `1 ≤ u` (from `minimum_rows`, `circuit.rs:2517-2525`) |
| `SelectorBoolean` | hides an unsound verifier? | it is a hypothesis on the key; must be listed in TRUSTED-DEFINITIONS as part of `KeyOf` |

---

## 6. Mathlib facts needed (names verified by `grep` in `L/mathlib`)

Pinned Mathlib: commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (2026-11-16). Paths are relative to
`L/mathlib/Mathlib/`. "Verified" means: the declaration line was found by `grep` at the given line; I did not
elaborate any use of it (no build was allowed), so implicit-argument shapes are as read, not as checked.

### 6.1 Needed by the recommended route (polynomial numerator, no `RatFunc`)

| purpose | name | file:line |
|---|---|---|
| root count | `Polynomial.card_roots'` (`Multiset.card p.roots ≤ natDegree p`) | `Algebra/Polynomial/Roots.lean:77` |
| root count (degree form) | `Polynomial.card_roots` | `Algebra/Polynomial/Roots.lean:71` |
| membership in roots | `Polynomial.mem_roots` / `mem_roots'` | `Algebra/Polynomial/Roots.lean:107` / `:103` |
| multiset → finset size | `Multiset.toFinset_card_le` | `Data/Finset/Card.lean:192` |
| vanishing on `> deg` points | `Polynomial.eq_zero_of_degree_lt_of_eval_finset_eq_zero` | `LinearAlgebra/Lagrange.lean:47` |
| same, two polynomials | `Polynomial.eq_of_degree_sub_lt_of_eval_finset_eq` | `LinearAlgebra/Lagrange.lean:57` |
| evaluation of products / sums | `Polynomial.eval_prod`, `Polynomial.eval_finsetSum`, `Polynomial.eval_sub`, `Polynomial.eval_comp` | `Algebra/Polynomial/Eval/Defs.lean:670`, `:347`, `:761`, `:625` |
| degree of sums | `Polynomial.natDegree_sum_le`, `natDegree_sum_le_of_forall_le` | `Algebra/Polynomial/BigOperators.lean:61`, `:65` |
| degree of products | `Polynomial.natDegree_prod_le`, `natDegree_prod_of_monic` | `Algebra/Polynomial/BigOperators.lean:137`, `:217` |
| degree of linear factor | `Polynomial.natDegree_X_add_C`, `natDegree_X_sub_C` | `Algebra/Polynomial/Degree/Operations.lean:609`, `:760` |
| degree of `C a * p`, `p - q`, `X^n` | `Polynomial.natDegree_C_mul_le`, `natDegree_sub_le`, `natDegree_sub_le_of_le`, `natDegree_X_pow_le` | `Degree/Lemmas.lean:88`, `Degree/Defs.lean:530`, `:533`, `Degree/Operations.lean:530` |
| coefficient of `C x * X^k` | `Polynomial.coeff_C_mul_X_pow` | `Algebra/Polynomial/Coeff.lean:132` |
| product with one factor split off | `Finset.mul_prod_erase`, `Finset.prod_erase_mul` | `Algebra/BigOperators/Group/Finset/Basic.lean:773`, `:779` |
| product is zero / non-zero | `Finset.prod_eq_zero`, `Finset.prod_ne_zero_iff` | `Algebra/BigOperators/GroupWithZero/Finset.lean:33`, `:63` |
| erase | `Finset.ne_of_mem_erase`, `Finset.card_erase_of_mem` | `Data/Finset/Erase.lean:62`, `Data/Finset/Card.lean:152` |
| cardinalities | `Finset.card_image_le`, `Finset.card_union_le`, `Finset.card_biUnion_le`, `Finset.card_filter_le` | `Data/Finset/Card.lean:233`, `:590`, `Algebra/BigOperators/Group/Finset/Basic.lean:1008`, `Data/Finset/Card.lean:278` |
| regrouping by value | `Finset.prod_fiberwise_of_maps_to` (additive: `Finset.sum_fiberwise_of_maps_to`, used e.g. `Analysis/BoxIntegral/Partition/Basic.lean:568`) | `Algebra/BigOperators/Group/Finset/Basic.lean:264` |
| union of chunks | `Finset.prod_biUnion` (additive `Finset.sum_biUnion` by `to_additive`) | `Algebra/BigOperators/Group/Finset/Basic.lean:230` |
| filtered sums | `Finset.prod_filter` (additive `Finset.sum_filter`) | `Algebra/BigOperators/Group/Finset/Basic.lean:333` |
| telescoping | `Finset.prod_range_div` (`∏ i ∈ range n, f (i+1) / f i = f n / f 0`; additive `Finset.sum_range_sub`, used e.g. `Topology/EMetricSpace/BoundedVariation.lean:1124`) | `Algebra/BigOperators/Group/Finset/Basic.lean:928` |
| sums over `Fin (n+1)` | `Fin.prod_univ_castSucc` (additive `Fin.sum_univ_castSucc`) | `Algebra/BigOperators/Fin.lean:84` |
| characteristic | `CharP.cast_eq_zero_iff`, `CharP.natCast_eq_natCast`, `CharP.natCast_injOn_Iio`, `ZMod.charP`, `ZMod.natCast_eq_zero_iff` | `Algebra/CharP/Defs.lean:48`, `Algebra/CharP/Basic.lean:~53`, `:60`, `Data/ZMod/Basic.lean:110`, `:518` |
| list fold | `List.foldl_concat`, `List.ofFn_succ'` | `Data/List/Basic.lean:819`, `Data/List/OfFn.lean:51` |

Optional, if one prefers `Lagrange.nodal` to hand-rolled products (the numerator is
`Σ c_k · nodal (V.erase a_k) (-·)`): `Lagrange.nodal` (`LinearAlgebra/Lagrange.lean:537`,
`∏ i ∈ s, (X - C (v i))`), `natDegree_nodal` (`:548`), `nodal_ne_zero` (`:552`), `nodal_monic` (`:562`),
`eval_nodal` (`:565`), `eval_nodal_at_node` (`:568`), `eval_nodal_not_at_node` (`:572`),
`nodal_eq_mul_nodal_erase` (`:577`), `derivative_nodal` (`:589`:
`derivative (nodal s v) = ∑ i ∈ s, nodal (s.erase i) v`), `eval_nodal_derivative_eval_node_eq` (`:599`),
`nodal_subgroup_eq_X_pow_card_sub_one` (`:605`, for the vanishing polynomial of the domain). The sign
convention (`X - C v` in Mathlib, `X + v` here) costs a `Finset.image Neg.neg` or a change of variable;
I recommend plain `∏ v ∈ V.erase a, (X + C v)`.

For the `θ` step nothing beyond `card_roots'` is needed; the multivariate
`MvPolynomial.schwartz_zippel_sup_sum` (`Algebra/MvPolynomial/SchwartzZippel.lean:72`),
`schwartz_zippel_sum_degreeOf` (`:179`) and ArkLib's `prob_schwartz_zippel_single_variable`
(`L/ArkLib/ArkLib/Data/Probability/Instances.lean:31`) are available for the probability wrapper.

### 6.2 What exists for the rational-function route (not needed, listed because asked)

* `RatFunc`: `FieldTheory/RatFunc/{Defs,Basic,AsPolynomial,Degree,…}.lean`. `RatFunc.eval`
  (`AsPolynomial.lean:145`), `eval_add` (`:183`, **with side conditions on denominators**), `eval_mul`
  (`:202`), `eval_algebraMap` (`:172`), `RatFunc.algebraMap_injective` (`Basic.lean:604`),
  `algebraMap_ne_zero` (`:675`), `num_div_denom` (`:964`), `mk_eq_div` (`:527`),
  `IsFractionRing K[X] K⟮X⟯` (`:660`).
* Partial fractions: `Algebra/Polynomial/PartialFractions.lean` (namespace `Polynomial`):
  `div_prod_eq_quo_add_sum_rem_div` (`:423`, existence), `quo_add_sum_rem_div_unique` (`:445`,
  **uniqueness** for pairwise coprime monic denominators), `div_eq_quo_add_rem_div_add_rem_div` (`:473`).
  Coprimality of the linear factors: `Polynomial.pairwise_coprime_X_sub_C`
  (`Algebra/Polynomial/RingDivision.lean:302`), `isCoprime_X_sub_C_of_isUnit_sub` (`:293`).
* Root multiplicities: `Polynomial.count_roots` (`Roots.lean:96`), `rootMultiplicity_X_sub_C_self`
  (`RingDivision.lean:182`), `rootMultiplicity_X_sub_C_pow` (`:177`), `rootMultiplicity_mul` (`~:306`),
  `roots_prod_X_sub_C` (`Roots.lean:326`), `roots_multiset_prod_X_sub_C` (`:333`).
* Derivative of products: `Polynomial.derivative_prod` (`Algebra/Polynomial/Derivative.lean:623`,
  multiset), `derivative_prod_finset` (`:639`).

### 6.3 What is missing

| missing | consequence | difficulty |
|---|---|---|
| An algebraic logarithmic derivative for `F[X]`/`RatFunc F`. `logDeriv` (`Analysis/Calculus/LogDeriv.lean:31`) is analytic (normed fields); `Differential.logDeriv` (`FieldTheory/Differential/Basic.lean:29`) needs a `[Differential R]` instance and I found none for `RatFunc`/`Polynomial` by `grep`. | The paper's presentation (`p'/p = Σ 1/(X−z)`) cannot be transcribed. Not needed: the numerator route never differentiates. | none (avoided) |
| "The fractions `1/(X − a)`, `a` distinct, are linearly independent over `F`" as a named lemma. | Would have to be derived from `quo_add_sum_rem_div_unique` + `pairwise_coprime_X_sub_C`, or proved directly (upstream ArkLib does it: `sum_div_X_sub_C_eq_zero_iff`). Not needed: replaced by `eval_neg_logNum` (5.3), about 25 lines. | small |
| `NatCastNeZeroUpTo` / "counts below the characteristic are non-zero" as a predicate. | Define `CountsInject` (5.1), 10 lines. | trivial |
| A statement "sum of fractions vanishes at `β`" ⟹ "numerator vanishes at `β`" with the pole bookkeeping. | `eval_logNum_of_ne` (5.3), about 20 lines (`mul_prod_erase`, `field_simp`). | small |
| Anything about LogUp, lookups, running sums. | sections 5.4-5.9 | see below |

### 6.4 Size and difficulty estimate (sorry-free, in the style of the existing `Proofs/` tree)

| piece | lines (estimate) | difficulty | depends on |
|---|---|---|---|
| `CountsInject` (5.1) | 30 | trivial | `CharP` |
| `compress`, `compressPoly`, `card_compress_collision_le` (5.2) | 100-150 | easy-medium (index arithmetic `w-1-k`) | `card_roots'` |
| `logNum` and the three lemmas, `card_bad_logSum_le`, `card_bad_logup_le_of_not_mem` (5.3) | 200-300 | medium; the central proof is sketched nearly in full | 6.1 |
| `Rows`, `LookupSatisfied`, ArkLib tie (5.4) | 60-100 | easy | ArkLib `Lookup.relation` |
| `RowIdentities`, helper inversion, telescoping, `lookup_sound` (5.5-5.6) | 250-400 | medium; the dependent `Fin` indices `⟨i+1, _⟩` are the main friction (consider stating rows as `ℕ → F` with hypotheses on `i < n`) | 5.2, 5.3 |
| identity polynomials and `rowIdentities_iff_eval_eq_zero` (5.7) | 150-250 | medium; needs the Lagrange facts `l0`, `lLast`, `lActive` on the domain from the shared layer | Lagrange layer |
| `lookupVals_eq_eval_identities`, `lookup_block_complete` (5.8) | 150-250 | medium; mostly bookkeeping `List`/`Finset`; `lookup_run` is already there | `Quotient.lean`, expression homomorphism lemma |
| `rowIdentities_exists_of_lookupSatisfied` (5.9) | 150-250 | medium (regrouping by value, division by table counts) | 5.5 |
| **total** | **about 1,100-1,700** | no research risk | |

The only item with real proof-engineering risk is the bridge 5.7/5.8 because it depends on definitions
owned by other parts of the plan (polynomial semantics of `Expression`, Lagrange layer). The algebraic core
5.1-5.3 and `lookup_sound` are self-contained and can be prototyped first, against Mathlib only.

---

## 7. Existing formalisations

### 7.1 ArkLib at the pinned revision (in `L`)

Pinned commit `608f550b89b881cc1c9c6c32825fcc61b53c96ab` (2026-11-18).
`grep -ril "logup\|lookup"` over `L/ArkLib` finds one relevant file:
`L/ArkLib/ArkLib/ProofSystem/ConstraintSystem/Lookup.lean` (32 lines), whose whole content is

```lean
def Lookup.relation : Set (Value × Table) := { ⟨values, table⟩ | ∀ value ∈ values, value ∈ table }
```

(for types with `Membership`). No LogUp, no Plookup, no protocol, no soundness statement. Useful: the
relation itself (5.4 ties `LookupSatisfied` to it), and the probability/Schwartz-Zippel helpers named in 6.1.

### 7.2 ArkLib upstream, after the pin: PR #1334 (the closest existing formalisation of the algebra)

"feat(ConstraintSystem): add lookups by logarithmic derivatives (LogUp)", opened 2026-10-23, merged
2026-11-22 (merge commit `1270d95`), 8 files, 657 lines, reported free of `sorry` (axioms `propext`,
`Classical.choice`, `Quot.sound`). **Four days after the pin, so not in `L`.** Read from the web, not built
by me. Files: `ArkLib/Data/List/NetMult.lean`, `ArkLib/Data/Polynomial/LogDerivative.lean`,
`ArkLib/ProofSystem/ConstraintSystem/LogUp.lean`, `ArkLib/ToMathlib/Algebra/CharP/NatCast.lean`, tests,
`ArkLib.lean`, `blueprint/src/references.bib`. Declarations (signatures as fetched from `main`):

```lean
-- local notation "ι" => algebraMap F[X] (RatFunc F)
noncomputable def logDerivSum (l : List (F × F)) : RatFunc F :=
  (l.map fun p => ι (C p.2) / ι (X - C p.1)).sum              -- pairs (value, multiplicity); poles at +value

theorem sum_div_X_sub_C_eq_zero_iff (S : Finset F) (n : F → F) :
    ∑ v ∈ S, ι (C (n v)) / ι (X - C v) = 0 ↔ ∀ v ∈ S, n v = 0
theorem logDerivSum_eq_zero_iff : logDerivSum l = 0 ↔ Balanced l
theorem logDerivSum_eq_iff (l l') : logDerivSum l = logDerivSum l' ↔ ∀ v, netMult l v = netMult l' v
theorem subset_of_logDerivSum_eq [DecidableEq F] {f t m : List F}
    (hp : NatCastNeZeroUpTo F f.maxCount)
    (h : logDerivSum (f.map (·, 1)) = logDerivSum (t.zip m)) : f ⊆ t
-- subset_iff_exists_logDerivSum_eq            (docstring: Hab22 Lemma 5), …_of_length, …_of_charZero
-- exists_logDerivSum_eq_of_subset, logDerivSum_eq_zip_lastMults_of_subset
-- perm_iff_logDerivSum_eq                     (docstring: Hab22 Lemma 3), logDerivSum_eq_of_perm, perm_of_logDerivSum_eq
theorem logDerivSum_replicate_eq_nil_and_not_subset (p : ℕ) [CharP F p] (hp : 0 < p) (v : F) : …
      -- the counterexample: the characteristic bound cannot be dropped
def NatCastNeZeroUpTo (R : Type*) [AddGroupWithOne R] (L : ℕ) : Prop      -- with mono, natCast_inj,
      -- of_lt (p) [CharP R p] (hL : L < p), of_charZero
-- NetMult: netMult (l : List (κ × R)) (k : κ) : R := ((l.filter (·.1 = k)).map (·.2)).sum,
--          Balanced, maxCount l := l.toFinset.sup l.count, lastMults, netMult_zip_lastMults, …
-- Lookup.LogUp.relation_iff_exists_logDerivSum_eq, …_of_length   (wrappers to Lookup.relation)
```

What it gives and what it does not:

* It is exactly the **rational-function statement** of Haböck's Lemma 5 (and Lemma 3), with a sharper
  characteristic hypothesis than ours (`f.maxCount`, the largest number of repetitions of one value, instead
  of the total number of lookups).
* It has **no evaluation statement**: nothing says for how many `β` two different sums of fractions agree,
  and nothing about poles. Our soundness lemma needs exactly that count. Deriving it from the upstream
  lemma requires clearing denominators in `RatFunc` and bounding the numerator's degree, i.e. redoing 5.3.
* No selector, no weights on the input side other than 1 (the pair list does allow arbitrary weights in
  `logDerivSum_eq_iff`, which is the weighted core), no running sum, no helper columns, no protocol.
* Related upstream activity (churn risk): PR #503 (an earlier LogUp specification, closed), PR #1341
  (open; a `PartialFractions` file that duplicates `sum_div_X_sub_C_eq_zero_iff`), PR #1572 (refactor of
  the security definitions).

Options:

1. **Local polynomial proof (recommended)**: 5.1-5.3, Mathlib only, no dependency on a moving upstream;
   gives the counting statement directly.
2. Bump the ArkLib pin past `1270d95` and add a bridge
   `(∀ β ∉ Bad, sums agree) → logDerivSum … = logDerivSum …`. Costs a pin bump (with whatever else changed
   upstream, and the project's own "no `sorry` in the closure" audit to redo), and still needs the
   numerator degree bound. Worth it only for the docstring tie "this is ArkLib's LogUp lemma".
3. Vendor the three upstream files (Apache-2.0) under the project's namespace: same remark.

A cheap middle way that keeps the user's decision (7) "use ArkLib/VCVio definitions where they exist": tie
the **relation** to `Lookup.relation` (pinned, exists: `lookupSatisfied_iff_arklib`, 5.4) and state in the
plan that the algebraic lemma coincides with upstream `subset_of_logDerivSum_eq`, to be bridged when the pin
moves past `1270d95`.

### 7.3 StarkWare, "Formal verification of the S-two AIR" (Lean 4): the closest machine-checked LogUp soundness

Avigad, Ganor, Goldberg, Levit, Nir, Seginer, Titelman, arXiv 2606.04311 (submitted 2026-06-03); proofs at
`github.com/starkware-libs/formal-proofs`, folder `Stwo/` (I read the paper, not the Lean sources; I found
no licence file on the repository front page). Section 5 "Logups" is a verified LogUp argument at the level
of **constraints on values**, which is the same level as our `lookup_sound`:

* core lemma `count_eq_of_sum_eq'`, described as "a formalization of (one direction of) lemma 5" of Haböck:
  equality in `RatFunc` of `Σ 1/(X − a i)` and `Σ m i/(X − b i)` implies equal (field-valued) counts;
* cumulative-sum constraints in multiplied-out form (`cumulativeC_k`: `Σ_j m_j ∏_{i≠j}(z − f_i) =
  ∏_i (z − f_i)·(psum(k+1) − psum(k))`), the same shape as our helper/accumulator identities;
* an **exceptional set** of challenges `z` with a cardinality bound `card_exceptionalSet_le`
  (`(t + l)/|F|` per challenge, `t` the number of values, `l` the largest partition), and
  `inclusion_of_constraints_and_not_exceptionalSet'` with the hypothesis that the number of use indices is
  bounded by the characteristic;
* tuple compression `combine α a = Σ a i * α^i` with a **bad set that is linear, not quadratic**, obtained
  by fixing one violating tuple (`badSet`, `card_badSet_le : … ≤ l * n`), which is the argument of 4.2;
* the paper reports that the verification found "insufficient security bounds on the logup protocol" that
  made the engineers change the design.

Differences from our setting: a STARK AIR (no commitments/KZG, no Fiat-Shamir in Lean: the challenges are
assumed outside the bad sets), a degree-4 extension field for the challenges, no selector column, no
`l_active`/blinding rows, multiplicities chosen freely or fixed to 1 ("chain relations"). It confirms the
design of sections 4-5 (bad sets as `Finset`s with cardinality bounds; characteristic hypothesis on the
number of uses; one-violation trick for tuples). Reuse as a dependency is not advisable (another Mathlib
pin, application-specific definitions); it is a reference to cite and to compare bounds with.

### 7.4 Elsewhere

Web searches for LogUp / log-derivative / Plookup soundness in Lean, Coq, Isabelle, EasyCrypt returned no
other machine-checked proof. Returned and not relevant as formalisations: the papers themselves (ePrint
2022/1530; 2023/1284 LogUp-GKR; 2024/2067 on the characteristic bound; SoK 2025/1876), an ACL2 model of
Jolt's lookup *semantics* (not the argument), Plonky3's `p3-lookup` implementation. Absence of results is
not proof of absence.

---

## 8. What could not be verified, and sources

### 8.1 Not verified

1. **Haböck's text.** `eprint.iacr.org/2022/1530` and its PDF returned HTTP 403 to the fetch tool; I did not
   work around it. Confirmed only through secondary sources: Lemma 5 is the set-inclusion lemma and has a
   characteristic hypothesis `p > N` (search summary; ArkLib upstream docstring; the S-two paper calls its
   core lemma "(one direction of) lemma 5"); Lemma 3 is the permutation/multiset-equality statement (ArkLib
   upstream docstring). **From memory only, unverified**: that the uniqueness of the fractional
   decomposition is numbered Lemma 4; the exact wording of Lemma 5; that the paper's univariate/multivariate
   protocol uses unnormalised multiplicities. The plan should cite "Haböck, ePrint 2022/1530, Lemma 5" for
   the algebraic statement and re-check numbering against the PDF by hand.
2. **Nothing in section 5 was compiled.** The statements are written against names verified by `grep`; the
   proof of `card_bad_logSum_le` is a sketch. Likely friction: `DecidableEq` instances on subtypes, `Fin`
   arithmetic in `RowIdentities`, exact implicit arguments of `natDegree_sum_le_of_forall_le`,
   `Finset.card_biUnion_le`.
3. **Additive names produced by `to_additive`** (`Finset.sum_range_sub`, `Finset.sum_fiberwise_of_maps_to`,
   `Finset.sum_biUnion`, `Finset.sum_filter`, `Fin.sum_univ_castSucc`): I verified the multiplicative
   declarations and, for the first two, a use of the additive name elsewhere in Mathlib; the others follow
   the naming rule and were not individually confirmed.
4. **Shape fact on the verify path**: that `ev.helperEvals.size = l.inputExpressionChunks.size` for the
   chunked argument used in `partiallyEvaluateIdentities`. The pieces exist
   (`reads_logupEvaluate`, `W/formal/Midfall/Proofs/Algebra/Schedule/Walk.lean:291-293`:
   `e.evaluated.helperEvals.size = coms.helperPolys.size`; `helperCount`/`helperCounts`,
   `W/formal/Midfall/Spec/Schedule.lean:61-68`: `numChunks` of `chunkByDegree vk.csDegree`), but I did not
   find or check a single lemma stating the equality with `inputExpressionChunks.size`, nor that
   `numChunks = inputExpressionChunks.size` is proved (`chunkByDegree_ok`,
   `W/formal/Midfall/Proofs/Quotient/Chunks.lean:129`, is the place to look).
5. **`vk.csDegree` versus `cs.degree()`**: the chunking uses the degree stored in the key
   (`Verifier.lean:373-374`). That the stored value is the degree keygen computed is a `KeyOf` clause, not
   something the verifier checks. The soundness lemma does not depend on the chunking being the "right"
   one (any partition works), only the degree bound of the quotient does.
6. **Selector booleanity is true by construction in Rust, but is not a property the Lean types or the
   verifier enforce.** All four front-end entry points take `selector: Option<Selector>`
   (`circuit.rs:1899-1902`, `:1915-1918`, `:1957-1960`, `:1973-1976`) and `BatchedArgument::new` builds
   `Expression::Selector(_)` or `Constant(ONE)` (`logup.rs:303`); keygen then replaces the selector by a
   0/1 fixed column (`circuit.rs:2160-2261`). So every key produced by this keygen has a boolean lookup
   selector. But `LogupBatchedArgument.selector : Expression F` (`Circuit.lean:924-932`) can be any
   expression, and the verifier sees only commitments. Hence the explicit hypothesis `SelectorBoolean`,
   to be a clause of `KeyOf circuit vk` (I did not check the Rust path that fills the selector column
   row by row beyond `directly_convert_selectors_to_fixed`).
7. **Width uniformity** (`WidthUniform`, 5.4) is asserted from reading `BatchedArgument::new`
   (`logup.rs:277-311`); I did not find it enforced by a Lean type or an existing lemma.
8. **The upstream ArkLib signatures** (7.2) and the S-two lemma names (7.3) were read from the web/the
   paper, not from source in `L`; they were not built.
9. I did not check how the probability layer (ArkLib/VCVio oracle model) wants bad sets packaged
   (`Finset` with cardinality bound versus a probability statement); 5.6 gives the `Finset` form, from which
   `Pr ≤ μ·|Bad|` is one lemma.

### 8.2 Sources

Code (all read-only, line numbers at commit 41295e8a):

* Lean Reference: `W/formal/Midfall/Reference/Exec/Logup.lean` (`expressions` `:255-296`),
  `…/Exec/Circuit.lean` (`LogupBatchedArgument` `:924-932`, `chunkByDegree` `:1016-1021`),
  `…/Exec/Verifier.lean` (`parseTrace` `:148-268`, `partiallyEvaluateIdentities` `:334-400`),
  `…/Exec/Linearization.lean` (`:88-133`), `…/Exec/Domain.lean`, `W/formal/Midfall/Reference/ZeroSafe.lean`.
* Existing proofs: `W/formal/Midfall/Proofs/Algebra/Stages/QuotientV/Lookup.lean` (`lookup_run` `:369`),
  `…/Stages/Quotient.lean` (`lookupVals` `:203`), `…/Stages/QuotientV/Identities.lean`,
  `W/formal/Midfall/Proofs/ZeroSafe/{Bridges,Ties}.lean`, `W/formal/Midfall/Proofs/Quotient/Chunks.lean`,
  `W/formal/Midfall/Spec/Exclusions.lean` (`LookupZeroDenominator` `:711`),
  `W/formal/Midfall/Spec/Schedule.lean`.
* Rust: `W/proofs/src/plonk/logup.rs`, `logup/verifier.rs`, `logup/prover.rs`, `plonk/mod.rs:488-608`,
  `plonk/circuit.rs`, `plonk/evaluation.rs:250-334,518-590`, `plonk/verifier.rs`, `plonk/keygen.rs:157-170`.
* Libraries: `L/ArkLib/ArkLib/ProofSystem/ConstraintSystem/Lookup.lean`,
  `L/ArkLib/ArkLib/Data/Probability/Instances.lean`, `L/mathlib/Mathlib/…` as listed in section 6.

Web:

* U. Haböck, "Multivariate lookups based on logarithmic derivatives", ePrint 2022/1530 (not fetched: 403).
* ArkLib PR #1334, `github.com/Verified-zkEVM/ArkLib/pull/1334`, and the files it adds on `main`.
* J. Avigad et al., "Formal verification of the S-two AIR", arXiv 2606.04311, section 5; repository
  `github.com/starkware-libs/formal-proofs`.
* L. Soukhanov, "Logup*" (note, May 2025), for the informal error `(n+m)/|F|` and the remark on counts
  below the characteristic.
* Pointers only (not read in full): Papini-Haböck ePrint 2023/1284; Eagen-Haböck(?) "Bypassing the
  characteristic bound in logUp", ePrint 2024/2067 (authors as recalled from a citation, unverified);
  SoK on lookup arguments, ePrint 2025/1876.
