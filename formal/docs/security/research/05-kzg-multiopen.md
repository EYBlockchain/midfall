# 05 — The KZG commitment and its multi-point, multi-polynomial opening

Research report for the Reference-verifier security spec. Read-only research; nothing in the
worktree or in `.lake/packages` was modified, no build was run.

Notation used throughout.

* `W` = `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`
* `L` = `W/formal/.lake/packages`
* Lean paths are relative to `W/formal/Midfall/`, Rust paths to `W/proofs/src/`.
* `F` = the scalar field `Fr p = ZMod p` (`Reference/Common/Curve.lean:46`); for BLS12-381,
  `p = r`, 255 bits.
* `[a]₁ = a·g₁`, `[a]₂ = a·g₂`, `τ` = the SRS trapdoor.
* `T(·)` = `truncate`: keep the low `⌈⌈NUM_BITS/8⌉/2⌉` bytes of the little-endian canonical
  representation (16 bytes = 128 bits for BLS12-381), read them as an integer, cast to `F`.

**Status of each claim.** Everything in §1, §4, §5, §6, §8 is read off the sources and carries
file:line. §2: the halo2 book was fetched (through a summarising fetch tool); **the ePrint
PDFs of BDFG20 and GWC19 could not be fetched (HTTP 403 on every attempt)**, so their theorem
statements in §2.3–§2.4 are from memory and marked as unverified. §3 is my own proof sketch.
§7 is proposed Lean that has **not been compiled** (no build was allowed).

**Order of sections in this file:** 0, 1, then 8, 4, 6, 5, 2, 3, 7 (the order in which they
were finished).

---

## 0. The findings that change the plan

0. **Bottom line.** For an algebraic prover, with `d + 1` G1 SRS elements, `m` point sets, at
   most `N` commitments per set and `t` distinct points (Reference: `m ≤ 8`, `N ≤ 65`,
   `t ≤ 28`), the interactive multi-open accepts a false claim with probability at most

   | challenge | no truncation | `truncated-challenges` (deployed) |
   |---|---|---|
   | x1 | `(N − 1)·μ` | `β_N` — **no proved bound** |
   | x2 | `(m − 1)·μ` | `(m − 1)·μ` |
   | x3 | `(d + t)·μ` | `(d + t)·μ_T`, `μ_T ≈ 2^-127.6` |
   | x4 | `m·μ` | `β_{m+1}` — **no proved bound** |
   | pairing check | `Adv^{(d,1)-dlog}(B)`, once, coefficient 1 | same |

   (`μ` = max point probability of the challenge sampler, `≈ 1.36/p` for the Keccak one.) The
   argument is round-by-round with explicit bad-challenge sets (§3.5), which is the interface
   the Fiat–Shamir layer needs; the proposed Lean is in §7.
1. **The scheme is the halo2-book multipoint opening argument with a single KZG opening at the
   end**, i.e. (halo2 multipoint reduction to `m + 1` claims at one point `x3`) ∘ (GWC19 §3.1
   same-point batched KZG). It is not GWC19's PLONK opening (despite the test name
   `test_roundtrip_gwc`, `poly/kzg/mod.rs:604`) and it is not either BDFG20 scheme, although it
   is a close relative of BDFG20 §4 (which sends no evaluations at `x3` and has no `x4`). No
   published security theorem covers it verbatim, and none was found formalised; the proof has
   to be written (§2, §3).
2. **`truncated-challenges` truncates the *powers*, not the challenge** for x1 and x4:
   the batching coefficients are `T(x1^j)` and `T(x4^i)` (`utils/arithmetic.rs:255-257`,
   `Reference/Exec/Arith.lean:342-344`). Schwartz–Zippel does not apply to
   `Σ_j T(x^j)·δ_j`; the error term for x1 and x4 is a combinatorial quantity of the field that I
   could not bound rigorously beyond the two-term case. It must be carried in the bound as a
   **defined number** (not as a hypothesis), see §3.6 and §7.3. x3 is a genuinely truncated
   challenge (128-bit set, Schwartz–Zippel applies); x2 is never truncated.
3. **Nothing in the verifier bounds the degree** of a committed polynomial.
   `ParamsVerifierKZG` holds three G2 points and no G1 point (`poly/kzg/params.rs:280-284`).
   The degree bound exists only in the AGM, as the length `D` of the G1 SRS the adversary
   receives; the top theorem must take `D` as a parameter and the q-DLOG instance has
   `q = D − 1` in G1 and 1 in G2 (§4).
4. **The "same commitment, same point, two values" class is closed for one-piece commitments,
   by allocation identity, and the verifier builds exactly one `Linear` commitment**, so the
   known halo2 multi-open bug class does not apply to the queries `prepare` builds. It is
   closed by `Error::DuplicatedQuery` (`poly/kzg/utils.rs:57-59`), which compares one-piece
   commitments by *address* (`poly/query.rs:125`). Two *different* allocations holding the same
   group element queried at the same point with different values are *not* rejected by the
   grouping; they are rejected by soundness of the opening (both cannot be true), so the
   soundness theorem must not rely on grouping for that (§5.1).
5. **ArkLib's KZG is sorry-free at the pinned revision but proves the wrong theorem for this
   job**: single-point *evaluation binding* under t-SDH (`binding_reduces_to_tSdh`) and
   *function binding* under ARSDH (`function_binding_reduces_to_arsdh`), for one polynomial,
   no batching, no AGM extraction. Its AGM file (`ArkLib/AGM/Basic.lean`, 52 lines) contains
   only the structure `AGM.GroupRepresentation`. The certified algebraic adversary of
   Fuchsbauer–Kiltz–Loss and the `(q₁,q₂)`-DLOG game live in **VCVio**
   (`GroupModel/Interaction.lean`, `HardnessAssumptions/PairingDLog.lean`), also sorry-free.
   ArkLib's KZG instantiates directly from this repository's `AdmissiblePairing`. The AGM
   multi-open theorem is new work; no formalisation of a multi-polynomial KZG batch opening
   was found anywhere (the Isabelle AFP entry covers KZG10's one-polynomial batch only) (§8).

---

## 1. The multi-open protocol exactly as verified

Entry point: `multiPrepare` (`Reference/Exec/Kzg/MultiOpen.lean:389-398`), the port of
`KZGCommitmentScheme::multi_prepare` (`poly/kzg/mod.rs:321-574`). It is the composition of
`phaseA` (`MultiOpen.lean:297-324`), `phaseB` (`:334-347`), `phaseC` (`:351-379`), cut at
`kzg/mod.rs:447` and `:484`. Its only caller is `verifyAlgebraicConstraints`
(`Reference/Exec/Verifier.lean:1094`, Rust `plonk/verifier.rs:651`), through the record
`Pcs.kzg` (`Reference/Exec/Pcs.lean:101-111`).

### 1.1 Input

`queries : Array (VerifierQuery (Fr p) G₁)`; a query is `(point, commitmentLabel, commitment,
eval)` (`Reference/Exec/Query.lean:165-173`, Rust `poly/query.rs:168-177`). A commitment is

* `onePiece slot com` — one group element plus the *allocation slot* it was borrowed from
  (`Query.lean:127-131`; Rust `CommitmentReference::OnePiece(&C)`, `poly/query.rs:113`), or
* `linear points scalars labels` — a verifier-built linear combination (`poly/query.rs:114`).

The list is built at `plonk/verifier.rs:579-647` (Lean `collectQueries`,
`Reference/Exec/Verifier.lean:753-850`, called at `:1019`), in this order: per proof, advice
queries, committed-instance queries, permutation product queries, lookup queries, trash
queries; then the fixed queries that are not simple selectors; then the permutation sigma
queries; then **one** `Linear` query, the linearisation commitment, at point `x`
(`plonk/verifier.rs:647`, built by `compute_linearization_commitment`,
`plonk/linearization/verifier.rs:45-104`). Every point is `rotate_omega(x, at) = x·ω^at`.

The linearisation commitment is the only `Linear` commitment. Its bases are the quotient limb
commitments (prover messages) with scalars `(1 − xⁿ)·sfⁱ`, then one fixed commitment per simple
selector with the partially evaluated identity as scalar; its claimed evaluation is minus the
sum of the fully evaluated identities (`plonk/linearization/verifier.rs:63-103`). Every scalar
is a function of messages and challenges that precede x1.

### 1.2 Step by step

| # | Step | Rust | Lean |
|---|------|------|------|
| 0 | *(only when `dummyQueries`)* compute the dummy `(idx, point)` list from the `(commitment, point)` pairs; for each, **read one scalar** `eval` and push the query `(point, label of queries[idx], commitment of queries[idx], eval)` | `kzg/mod.rs:331-359`; `kzg/utils.rs:152-189` | `MultiPrepare.addDummies`, `MultiOpen.lean:110-128`; `computeDummyQueries`, `Kzg/Utils.lean:249-286`; branch at `MultiOpen.lean:310-313` |
| 1 | squeeze `x1`, then squeeze `x2` (two squeezes, nothing absorbed between) | `kzg/mod.rs:363-364` | `MultiOpen.lean:315-316` |
| 2 | group the queries: `(commitment_map, point_sets) = construct_intermediate_sets(queries)`; a repeated `(commitment, point)` is `Error::DuplicatedQuery` | `kzg/mod.rs:371`; `kzg/utils.rs:37-133` (error at `:57-59`) | `constructIntermediateSets`, `Kzg/Utils.lean:153-225` (error at `:177-178`, rendered `Error.opening`) |
| 3 | per point set `i`: `q_coms[i] = Σ_j c1_j · C_{i,j}` as an MSM, `q_eval_sets[i][ℓ] = Σ_j c1_j · y_{i,j,ℓ}`, with `c1_j = T(x1^j)` under `truncated-challenges`, else `x1^j`; `nb_x1_powers = max_i n_i` | `kzg/mod.rs:373-407` (`:393-397` the power stream) | `MultiPrepare.buildQ`, `MultiOpen.lean:145-190` (`:186-188` the power stream) |
| 4 | stable-sort the point sets (and `q_coms`, `q_eval_sets` with them) by `(cardinality, original index)` | `kzg/mod.rs:417-424` | `MultiOpen.lean:194-198`, `sortById` `:133-139` |
| 5 | **read `f_com : G1`** | `kzg/mod.rs:447` | `MultiOpen.lean:339` |
| 6 | squeeze `x3`; under `truncated-challenges` replace it by `T(x3)` | `kzg/mod.rs:455-457` | `MultiOpen.lean:341-342` |
| 7 | **read `m` scalars** `u_0..u_{m−1}` (`q_evals_on_x3`), `m` = number of point sets | `kzg/mod.rs:461-467` | `MultiOpen.lean:344` |
| 8 | `f_eval = Σ_i x2^i · (u_i − r_i(x3)) / Π_{z∈S_i}(x3 − z)`, `r_i` = Lagrange interpolant of `(S_i, q_eval_sets[i])`; Horner in `x2` over the reversed list; `den.invert().unwrap()` **panics** when `x3 ∈ S_i` | `kzg/mod.rs:471-482` (`:479` the unwrap) | `MultiPrepare.fEval`, `MultiOpen.lean:205-215` (`:213-214` the panic); called `:346` |
| 9 | squeeze `x4` | `kzg/mod.rs:484` | `MultiOpen.lean:361` |
| 10 | `final_com = Σ_{i<m} c4_i · q_coms[i] + c4_m · f_com`, `c4_i = T(x4^i)` under `truncated-challenges`, else `x4^i`; under that feature every `q_coms[i]`, `i ≥ 1`, is first *collapsed* to one point | `kzg/mod.rs:488-508` | `MultiPrepare.finalCom`, `MultiOpen.lean:231-242`; `collapseSkip1` `:221-225` |
| 11 | `v = Σ_{i<m} c4_i · u_i + c4_m · f_eval` (a fresh power stream, same values) | `kzg/mod.rs:516-527` | `MultiPrepare.vCalc`, `MultiOpen.lean:246-252` |
| 12 | **read `π : G1`** | `kzg/mod.rs:534` | `MultiOpen.lean:367` |
| 13 | return `DualMSM { left = [1·π], right = final_com ++ [x3·π, v·(−G)] }` | `kzg/mod.rs:540-558`, `:573` | `MultiOpen.lean:368-379` |
| 14 | *(caller)* `DualMSM::check`: `e(left, s_g2) · e(right, n_g2) = 1` | `kzg/msm.rs:284-308` | `DualMSM.check`, `Kzg/Msm.lean:265-276`; called at `Reference/Verdict.lean:94` |

So the opening part of the proof is, in order:
`[dummy evals…] , f_com , u_0 … u_{m−1} , π` — two G1 elements and `m` (+ dummies) scalars.
The Fiat–Shamir schedule of the multi-open is: `…(dummy evals absorbed) → x1 → x2 → f_com → x3
→ u_0..u_{m−1} → x4 → π`. Note that `π` is read *after* the last challenge and is absorbed but
nothing is squeezed after it inside `multi_prepare`.

### 1.3 Which challenges are truncated, and to how many bits

Truncation is `truncate` (`utils/arithmetic.rs:247-252`; Lean `Reference/Exec/Arith.lean:319-322`):
`nb_bytes = F::NUM_BITS.div_ceil(8).div_ceil(2)`; for BLS12-381 `NUM_BITS = 255`
(`frFc`, `Spec/Assumptions/TwoAdicity.lean:400-401`), so `nb_bytes = 16`: the value kept is
`repr mod 2^128`, an element of `{0,…,2^128−1} ⊂ F`.

| challenge | how it is used | truncated? | set the effective coefficient ranges over |
|-----------|----------------|------------|-------------------------------------------|
| `x1` | coefficients `c1_j`, `j < nb_x1_powers` | **each power separately**: `c1_j = T(x1^j)` (`truncated_powers = powers(base).map(truncate)`, `utils/arithmetic.rs:255-257`; Lean `Arith.lean:342-344`). `c1_0 = T(1) = 1`. | not a power sequence; `c1_j ∈ [0, 2^128)` |
| `x2` | Horner variable in `f_eval` | **never** (`kzg/mod.rs:480`: `acc_eval * &(x2)`; the prover uses `powers(x2)`, `:279`) | all of `F` |
| `x3` | the evaluation point | **the challenge itself**: `x3 = T(x3raw)` (`kzg/mod.rs:457`; Lean `MultiOpen.lean:342`) | `[0, 2^128)` |
| `x4` | coefficients `c4_i`, `i ≤ m` | **each power separately**: `c4_i = T(x4^i)` (`kzg/mod.rs:501-502`, `:520-521`) | not a power sequence |

Without the feature (`feat.truncatedChallenges = false`) all four are full field elements and
`c1_j = x1^j`, `c4_i = x4^i`. `Features.solidity` has it on (`Reference/Exec/Features.lean:84-88`),
and so do the Nightfall build and the recorded IVC runs (`Features.lean:76-83`).

The docstring of `Features.truncatedChallenges` says "the x1, x3 and x4 truncations"
(`Features.lean:51-53`), which is accurate but hides that x1/x4 and x3 are truncated in two
different ways. The prover agrees with the verifier (`kzg/mod.rs:239-243`, `:286-287`,
`:300-304`).

### 1.4 The intermediate sets (`construct_intermediate_sets`)

`kzg/utils.rs:37-133`, Lean `Kzg/Utils.lean:153-225` (`pass1`, `pass2`, `pass3`).

* **Point index**: a point's index is the order of its first occurrence in the query list
  (`utils.rs:51-52`; Lean `pass1`, `Utils.lean:169-171`). Points are compared as field elements.
* **Commitment map**: one entry per distinct commitment, in first-occurrence order, where
  "distinct" is Rust's `PartialEq` on `CommitmentReference` (`poly/query.rs:117-133`), ported as
  `kzgCommitBeq` (`MultiOpen.lean:88-94`):
  `OnePiece` vs `OnePiece` → `std::ptr::eq` (address; Lean: equality of `CommitSlot`);
  `Linear` vs `Linear` → equal point vectors and equal scalar vectors, labels ignored;
  mixed → different.
  Each entry collects the indices of the points it is queried at; a repeated index is
  `Error::DuplicatedQuery` (`utils.rs:57-59`).
* **Point-index sets**: each entry's index list as a `BTreeSet`; distinct sets get a set index
  in first-occurrence order over the commitment map (`utils.rs:73-85`; Lean `pass2`).
* **Evals**: for each query, `evals[position of the point in its (ascending) set] = eval`
  (`utils.rs:94-121`; Lean `pass3`).
* **Point sets**: `point_sets[set_idx]` = the points of the set, in ascending point-index order
  (`utils.rs:124-130`; Lean `Utils.lean:161-162`).

After step 4 the sets are re-ordered by `(len, i)`. The comment at `kzg/mod.rs:409-413` says
this order "is not necessary for the actual proving system" and exists for the in-circuit
verifier. It is still part of the Fiat–Shamir-visible layout (it fixes the order of the `u_i`
and which coefficient `c4_i` multiplies which set).

### 1.5 Dummy queries and the `fewer-point-sets` switch

`compute_dummy_queries` (`kzg/utils.rs:152-189`; Lean `computeDummyQueries`,
`Kzg/Utils.lean:249-286`): group the `(commitment, point)` pairs by commitment (same
`PartialEq`); let `U` = the union, in insertion order, of the point lists of all groups with
**more than one** point; for every group (singletons included) and every `p ∈ U` it does not
contain, emit `(first index of the group, p)`. A repeated `(key, point)` pair **panics**
(`utils.rs:160`), it does not return an error.

Effect: every commitment is opened at a superset of `U`, so the number of distinct point sets
drops (typically to one or two). Cost: one extra scalar in the proof per dummy, read
*before* x1 (`kzg/mod.rs:341`), so each dummy value is bound by the transcript before any
multi-open challenge.

The pass runs iff midnight-proofs is compiled with `fewer-point-sets` **and** the thread-local
switch `fewer_point_sets_enabled()` is true (`kzg/mod.rs:31-64`, `:80-89`, read at `:333-334`;
default `true`, `:36`). The port models the whole condition as one Boolean,
`VerifierEnv.dummyQueries` (`Reference/Exec/Native.lean:90-106`); it is *not*
`Features.outerFewerPointSets`. The existing statements fix it to `false`
(`Native.lean:105`: "The statements fix it to `false` (SPEC §2.3)").

Security reading: a dummy query is an ordinary query whose claimed value the prover chose. It
adds a claim "the polynomial behind `C` evaluates to `eval` at `p`" that the PLONK layer never
uses. Soundness of the multi-open for the *original* queries is unaffected (a superset of
claims is proved); completeness needs the prover to supply the true value.

### 1.6 The polynomials the verifier implicitly forms

Let the (sorted) point sets be `S_0..S_{m−1}`, and for set `i` let the commitments be
`C_{i,0}..C_{i,n_i−1}` (commitment-map order) with claimed values `y_{i,j,z}` for `z ∈ S_i`.
Write `P_{i,j}` for "the polynomial behind `C_{i,j}`" (in the AGM: its representation
polynomial; for a `Linear` commitment the same linear combination of the representation
polynomials of its bases).

* `q_i(X) = Σ_j c1_j · P_{i,j}(X)`, committed to by `q_coms[i]` (an MSM, never sent).
* `r_i(X)` = the interpolant of degree `< |S_i|` with `r_i(z) = Σ_j c1_j · y_{i,j,z}` for `z ∈ S_i`.
* `Z_i(X) = Π_{z∈S_i}(X − z)`.
* `f(X)` = the polynomial behind `f_com`; the honest one is
  `Σ_i x2^i · (q_i(X) − r_i(X)) / Z_i(X)` (`kzg/mod.rs:265-280`).
* `u_i` claims `q_i(x3)`; `f_eval = Σ_i x2^i · (u_i − r_i(x3)) / Z_i(x3)` claims `f(x3)`.
* `Fin(X) = Σ_{i<m} c4_i · q_i(X) + c4_m · f(X)`, committed to by `final_com`;
  `v = Σ_{i<m} c4_i · u_i + c4_m · f_eval` claims `Fin(x3)`.
* `π` claims to be `[(Fin(τ) − v)/(τ − x3)]₁` (`kzg/mod.rs:310-316`).

### 1.7 The final check

`DualMSM.check` (`Kzg/Msm.lean:265-276`, Rust `kzg/msm.rs:284-308`) with `left = π` and
`right = final_com + x3·π − v·G`:

```
e(π, s_g2) · e(final_com + x3·π − v·G, n_g2) = 1_{Gₜ}
```

With `s_g2 = [τ]₂` and `n_g2 = −[1]₂` (`ParamsVerifierKZG.ofParams`, `Kzg/Params.lean:58-60`;
Rust `params.rs:313-321`) this is

```
e(π, [τ]₂) = e(final_com − v·G + x3·π, [1]₂)      ⇔      e(final_com − v·G, [1]₂) = e(π, [τ − x3]₂)
```

the single-point KZG verification equation for `(final_com, x3, v, π)`. In exponents, writing
`left = [a]₁`, `right = [b]₁`: `a·τ − b = 0`; this is `rustEq a b τ`
(`Reference/Theory/Lemmas.lean:54`, `rustEq_iff` `:81-83`).

Correction to §1.1: `collectQueries` is defined at `Reference/Exec/Verifier.lean:774` (its
docstring cites `verifier.rs:576-647`), called at `:1019`; `pcs.multiPrepare queries` is run at
`:1094`.

---

*(Sections are appended in the order they were finished: §8, §4, §6, §5, §2, §3, §7.)*

## 8. The Lean libraries: what exists, what is proved, what is usable

Pins: ArkLib `608f550b89b881cc1c9c6c32825fcc61b53c96ab` (`W/formal/lakefile.toml:20`), VCVio
`f1e63c780de3…` (through ArkLib's manifest). Both ship `scripts/axiom_baseline.json`; ArkLib's
has `"sorry": []` plus two "solicited" coding-theory statements
(`CodingTheory.exists_rs_epsCa_large_near_capacity`, `CodingTheory.rs_random_domain_lambda_le`),
VCVio's is `{"sorry": [], "nonstandard": []}`. I grepped for the token `sorry` myself: no hit
in any file named below; the only real `sorry`s in ArkLib are
`Data/CodingTheory/ProximityGap/CapacityBounds.lean:341` and
`Data/CodingTheory/ListDecodability/Bounds/ReedSolomon.lean:729`, neither in the closure of
anything here. I did **not** run `#print axioms` (no build allowed), so "sorry-free" below
means "no `sorry` token in the file and the upstream baseline lists none"; the plan should
gate it with a `#print axioms` check in CI.

### 8.1 ArkLib

| File (under `L/ArkLib/ArkLib/`) | What it gives | `sorry`? |
|---|---|---|
| `Data/GroupTheory/PrimeOrder.lean` | `class PrimeOrderWith (G) [Group G] (p : outParam ℕ) [Fact (Nat.Prime p)] where hCard : Nat.card G = p` — the very class `Reference/Common/Curve.lean` imports | none |
| `AGM/Basic.lean` (52 lines) | `structure AGM.GroupRepresentation (basis : ι → G) (target : G) where exponents : ι → ZMod p; hEq : (∏ i, basis i ^ (exponents i).val) = target`, and `GroupRepresentation.pow_val_add`. **No** adversary, game, or oracle model | none |
| `Commitments/Functional/Basic.lean` | `Commitment.Scheme` (`:67-70`), `correctness` (`:93`), `perfectCorrectness` (`:112`), `bindingExperiment` (`:202`), `binding` (`:219`), `StraightlineExtractor := Commitment → QueryLog oSpec → Data` (`:226`), `extractabilityExperiment` (`:260`), `extractability` (`:282`), `functionBindingExperiment` (`:346`), `functionBinding` (`:372`) | none |
| `Commitments/Functional/KZG/Algebra.lean` | `Groups.PowerSrs.tower g τ n : Vector G (n+1) := .ofFn (fun i => g ^ (τ.val ^ i.val))`, `generate n τ := (tower g₁ τ n, tower g₂ τ 1)`; exponent lemmas (`zmod_eq_zero_of_gpow_eq_one`, `gpow_eq_of_nat_cast_eq`, `gpow_div_eq`, `gpow_val_mul_eq`, `exists_zmod_power_of_generator`) | none |
| `…/KZG/Basic.lean` | `commit (srs : Vector G₁ (n+1)) (coeffs : Fin (n+1) → ZMod p) : G₁ := ∏ i, srs[i] ^ (coeffs i).val`; `generateOpening`; `verifyOpening (verifySrs : Vector G₂ 2) commitment opening z v : Bool := pairing (commitment / g₁ ^ v.val) (verifySrs[0]) = pairing opening (verifySrs[1] / g₂ ^ z.val)`; `commit_eq`, `commit_eq_c_polynomial`; **`verify_opening_equation`** (under `hsrs`, `hpair : pairing g₁ g₂ ≠ 0`, `c = g₁^cm.val`, `pf = g₁^prf.val`: accepting ⇒ `cm − β = prf * (τ − α)`); `CommitmentScheme.kzg : Commitment.Scheme unifSpec (Fin (n+1) → ZMod p) G₁ Unit (Vector G₁ (n+1) × Vector G₂ 2) …` (keygen samples a nonzero `τ`) | none |
| `…/KZG/Correctness.lean` | `KZG.correctness` (`:53`), `KZG.CommitmentScheme.correctness` (`:163`, perfect correctness) | none |
| `…/KZG/HardnessAssumptions.lean` | `Groups.tSdhAdversary D := Vector G₁ (D+1) × Vector G₂ 2 → StateT unifSpec.QueryCache ProbComp (Option (ZMod p × G₁))`, `tSdhCondition`, `tSdhGame`, `tSdhExperiment`, `tSdhAssumption D Adv error`; the same for ARSDH; **`not_tSdhAssumption_univ`**, **`not_arsdhAssumption_univ`** | none |
| `…/KZG/Binding.lean` (805 lines) | `binding_reduces_to_tSdh` (`:756`): `Commitment.bindingExperiment … kzg … adversary ≤ Groups.tSdhExperiment n (bindingReduction … adversary)`; `binding` (`:785`), the corollary under `tSdhAssumption … Adv tSdhError` with `bindingReduction … ∈ Adv` | none |
| `…/KZG/FunctionBinding/Basic.lean` | `function_binding_reduces_to_arsdh` (`:622`, needs `1 ≤ n`, `p ≥ n + 2`, `hpair`), `function_binding` (`:650`) | none |

What ArkLib does **not** have, checked by listing `Commitments/Functional/KZG/` and grepping:
no batch or multi-point opening, no multi-polynomial opening, no knowledge-soundness or
extractability theorem for KZG (its `extractability` is defined against a random-oracle query
log, `Commitments/Functional/Basic.lean:226-282`, and is instantiated nowhere for KZG), no
q-DLOG definition, no algebraic adversary. `ArkLib/ProofSystem/Plonk` is described by ArkLib's
own notes as "still skeletal" (`L/ArkLib/docs/kb/papers/GWZC19.md`), and
`L/ArkLib/docs/kb/papers/LPS24.md` says in so many words that ArkLib "has no group-oracle
model, oracle interface, group table, or adversary execution for the AGM" and that these "are
developed in VCVio".

Two facts about ArkLib's assumptions that the plan must respect:

* `not_tSdhAssumption_univ` proves that `tSdhAssumption` is **false** over the class of all
  adversaries (a classical function inverts `a ↦ g₂^a`). Every use of an ArkLib (or VCVio)
  hardness assumption therefore needs an explicit adversary class, and a hypothesis that the
  *reduction built from the adversary* lies in it. A top-level theorem of the form
  "∀ adversary, Pr[…] ≤ ε" with a hardness hypothesis is either vacuous or false. The honest
  shape is the *reduction* inequality `Pr[adversary wins] ≤ Pr[reduction wins game] + stat`,
  with no assumption at all (this is the shape of `binding_reduces_to_tSdh`).
* ArkLib's keygen samples `τ ≠ 0` and its SRS is a multiplicative `Vector`; VCVio's
  `PairingDLog.experiment` samples `x` uniform in all of `F` and is additive. The two differ
  by a statistical `1/p` and a change of notation; one bridging lemma is needed whichever is
  chosen.

**Instantiation from this repository.** ArkLib's KZG section variables are
`[Group Gᵢ] [PrimeOrderWith Gᵢ p] [DecidableEq G₁] [DecidableEq Gₜ] [Module (ZMod p) (Additive Gᵢ)]`,
generators `g₁ g₂` as implicit variables, and
`(pairing : Additive G₁ →ₗ[ZMod p] Additive G₂ →ₗ[ZMod p] Additive Gₜ)`, with
`hpair : pairing g₁ g₂ ≠ 0` as a hypothesis of the theorems. `AdmissiblePairing`
(`Reference/Common/Curve.lean:51-80`) carries exactly `e`, `g₁`, `g₂`, `hNonDeg`, `decEqG₁`,
`decEqGₜ` over the same instance arguments, and its docstring says it copies
`KZG/Basic.lean:47-52`. So `pairing := P.e`, `g₁ := P.g₁`, `g₂ := P.g₂`, `hpair := P.hNonDeg`
type-check by construction (not compiled by me). Missing glue: (a) ArkLib writes group
elements multiplicatively with `^ (·).val`, the port writes `gsmul` (`Kzg/Msm.lean:68-69`);
`Kzg/GSMul.lean` already has `gsmul_nat` and friends; (b) ArkLib's `verifyOpening` is the
one-point check with `verifySrs = #v[g₂, g₂^τ]`, the port's is `DualMSM.check` with
`ParamsVerifierKZG {sG2, nG2Prepared, sG2Prepared}`; the bridge is the equivalence of §1.7,
under `params = ParamsVerifierKZG.ofParams g₂ (g₂^τ)`.

**Verdict on ArkLib for this topic.** Reuse `PrimeOrderWith`, `Groups.PowerSrs` (so that "the
SRS" means the same thing as upstream), `KZG.commit`, and `verify_opening_equation` (the
exponent form of the one-point check, which is step A0 of §3). Do not build on
`binding_reduces_to_tSdh`: evaluation binding says two openings of one commitment at one point
agree; the PLONK layer needs *extraction* (the opened value is the evaluation of a polynomial
fixed at commitment time), which evaluation binding alone does not give.

### 8.2 VCVio

| File (under `L/VCVio/VCVio/CryptoFoundations/`) | What it gives |
|---|---|
| `HardnessAssumptions/PairingDLog.lean` (45 lines) | **the `(q₁,q₂)`-DLOG game** of Bauer–Fuchsbauer–Loss: `def Adversary (F G₁ G₂ : Type) (q₁ q₂ : ℕ) := (Fin (q₁ + 1) → G₁) → (Fin (q₂ + 1) → G₂) → ProbComp F`; `def experiment (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂ q₁ q₂) : ProbComp Bool := do let x ← $ᵗ F; let c ← A (fun i => x ^ (i : ℕ) • g₁) (fun j => x ^ (j : ℕ) • g₂); return decide (c = x)` (additive `Module F Gᵢ`) |
| `HardnessAssumptions/SDH.lean` | `SDH.sampleTrapdoor`, `TSDH.Adversary F G₁ G₂ D := (Fin (D+1) → G₁) → (Fin 2 → G₂) → ProbComp (F × G₁)`, `TSDH.experiment`, `ARSDH.Adversary`, `ARSDH.experiment` |
| `HardnessAssumptions/DiffieHellman.lean` | `DLogAdversary F G := G → G → ProbComp F`, `dlogExperiment`, CDH, DDH |
| `GroupModel/Interaction.lean` | **the certified algebraic adversary** of Fuchsbauer–Kiltz–Loss: `Groups G := (s : Tag) → List (G s)`; `structure Explained (F Data) (G) where value : Message Data G; coefficients : Tag → List (List F)`; `evaluate coeff inputs := (inputs.mapIdx fun n g => (coeff[n]?).getD 0 • g).sum`; `Explained.Valid inputs out` (every outgoing element of sort `s` equals `evaluate` of its coefficient list over the inputs received so far at sort `s`, with exact length); `IsAlgebraic inputs program` (every query and the final output valid, on every reply path, with replies extending the basis); `structure Adversary (F G Input Query Reply Result) where main : Message Input G → OracleComp (explainedSpec F G Query Reply) (Explained F Result G); algebraic : ∀ input, IsAlgebraic input.groups (main input)`; `Adversary.run`; **`Adversary.run_valid`** (the final explanation is valid over the inputs actually received) |
| `GroupModel/Typed.lean` | `structure AlgebraicPoint (F) (basis : ι → G) where point : G; coeffs : ι → F; eval_eq : ∑ i, coeffs i • basis i = point`; `explainedEquivTyped`; `Adversary.toTyped` for games whose replies carry no group elements (`EmptyGroupReplies`) |
| `GroupModel/ToExplained.lean`, `OfExplained.lean`, `RoundTrip.lean` | generic (handle) adversary ⇒ certified algebraic adversary (`toExplained`, `toExplained_run`) and back (`ofExplained`, `ofExplained_run`) |
| `GroupModel/GenericPairing.lean` | `PairingDLog.Adversary.ofGeneric e A`; **`PairingDLog.experiment_ofGeneric_le`** (`:93`): for a generic `A` with `n₁, n₂, nₜ` appended elements, `Pr[experiment = true] ≤ ((q₁+n₁+2).choose 2 * q₁ + (q₂+n₂+2).choose 2 * q₂ + (nₜ+1).choose 2 * (q₁+q₂) + 1) / Fintype.card F`; `experiment_ofGeneric_le_of_total` (`:202`) |
| `GroupModel/GenericSDH.lean`, `GenericHardness.lean`, `MasterBound.lean` | generic-group bounds for t-SDH / ARSDH / DLOG / CDH |

No `sorry` token in `GroupModel/` or `HardnessAssumptions/` (grepped).

**Verdict on VCVio.** It has both things the multi-open theorem needs and ArkLib lacks: the
right assumption (`PairingDLog.experiment` with `q₁ = D − 1`, `q₂ = 1`) and a certified
algebraic adversary. Two cautions, read from the module docstrings:

* `Interaction.lean` tracks representations **per sort, over inputs of the same sort**, and
  says "This does not supply pairing-product representations in a target group". That is
  what is wanted here: G1 outputs represented over the G1 SRS only. The verifier never receives
  a G2 or Gₜ element from the prover.
* "Certification covers the group elements of each message, its `groups` field. The plain
  `data` of a message is not explained … Games must therefore read the adversary's group
  outputs only from `groups`" (`ToExplained.lean`, module docstring). For this repository the
  adversary's output is **proof bytes**, and `Reference.verify` decodes G1 points out of them
  (`tmRead`, `Reference/Exec/Transcript.lean:215-219`, through `G1Codec.ofCompressed?`). So
  the algebraic adversary must be defined as outputting *decoded messages* with explanations,
  and a separate, purely functional lemma must say that the bytes a `verify`-accepting proof
  carries decode to those messages. This is the refinement theorem of decision 1, and
  `Reference/Verdict.lean` already has its shape (`readMsgs`, `repack`, `verify_iff_msgs`).
  A statement that quantifies over byte-producing adversaries and *then* asserts
  representations exist for the decoded points would not be the AGM: it must be the adversary
  that supplies them.

Random-oracle queries interleave with group outputs: in the Fiat–Shamir game the adversary
queries the hash on partial transcripts containing G1 points. VCVio's `Adversary` supports
exactly this (queries carry `Explained` requests; `IsAlgebraic` checks every query). So the
representation of each G1 element is fixed *when the adversary first sends it to an oracle*,
which is what makes "the polynomial is fixed before the challenge" true (§3.2).

### 8.3 Other formalisations found

* **Isabelle AFP, "Polynomial Commitment Schemes"** (T. Rothmann; the outline PDF I read is
  dated October 26, 2026; `isa-afp.org/entries/Polynomial_Commitment_Schemes.html`). Theories:
  `Pairing`, `tSDH_assumption`, `tBSDH_assumption`, `Algebraic_Group_Model`, `KZG_def`,
  `KZG_eval_bind`, `KZG_knowledge_sound`, `BatchKZG_def`, `BatchKZG_eval_bind`,
  `BatchKZG_knowledge_sound`, … Its abstract (read in the PDF, p. 1) says it verifies
  correctness, polynomial binding, evaluation binding and knowledge soundness "for the
  standard and batched KZG constructions". Read in the PDF:
  * the pairing is **symmetric** (locale `pairing`, one group `G_p`, p. 3);
  * "batched" is KZG10 §3.4 (one polynomial, a set `B` of points, one witness); the text says
    explicitly "this batch version is different from the one mentioned in the Sonic and PLONK
    SNARKs, where multiple commitments can be batch opened for one point" (p. 52);
  * knowledge soundness is a game `knowledge-soundness-game-AGM A1 A2 E` in which the
    adversary's first stage returns the commitment *with its coefficient vector* `cvec` and the
    extractor is `E (c, cvec) = Poly (map of-int-mod-ring cvec)` (p. 41-42); the theorems are
    `knowledge-soundness: spmf (knowledge-soundness-game-AGM A1 A2 E) True ≤ t-SDH…advantage (…)`
    for KZG and `… ≤ t-BSDH.advantage (reduction (ks-to-eval-bind-reduction A1 A2 E))` for the
    batch (p. 62), both by reduction to *evaluation binding*.
  Useful as a pattern (AGM adversary = returns coefficients; extractor = read them; reduce to
  binding). Not reusable: wrong pairing type, wrong batching, Isabelle.
* I found no Lean, Coq or Isabelle formalisation of PLONK's batched KZG (GWC19 §3), of either
  BDFG20 scheme, or of the halo2 multipoint opening. (Searches run; absence is not proof.)

---

## 4. Degree: nothing in the verifier bounds it

### 4.1 What the verifier holds

`ParamsVerifierKZG` (`poly/kzg/params.rs:280-284`; Lean `Reference/Exec/Kzg/Params.lean:46-52`)
has three fields, all in G2: `s_g2`, `n_g2_prepared`, `s_g2_prepared`. There is **no G1 SRS
element, no size, no `k`** in it. `write` serialises `s_g2` only (`params.rs:291-294`). The
Lean structure is a literal of three unrelated points; the intended relation
(`sG2Prepared = sG2 = [τ]₂`, `nG2Prepared = g₂⁻¹`) is pinned only by the constructor
`ParamsVerifierKZG.ofParams g2 sG2` (`Params.lean:58-60`). `ParamsVerifierKZG.read`
(`Params.lean:72-74`; Rust `params.rs:297-307`) negates the *canonical* generator while
`verifier_params` (`params.rs:313-321`) negates the *loaded* `g2`: with a params file whose
`g2 ≠` the canonical generator the two verifiers check different equations (port-audit F4).

Consequence for statements: the soundness theorem must take
`params = ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)` (or the three equalities) as a
hypothesis *about the setup*, with `τ` the sampled trapdoor. With an arbitrary `params` literal
the pairing equation means nothing.

The verifier never tests a degree. In the multi-open the only data are group elements and
scalars; `multi_prepare` performs no pairing against a shifted SRS element and no degree check
(read `kzg/mod.rs:321-574` in full: none). This is normal for KZG-based PLONK: the degree bound
is the size of the G1 SRS, and it is enforced only in the algebraic group model.

### 4.2 Where the bound comes from in the AGM

The adversary receives the G1 SRS `[τ^0]₁ … [τ^{D−1}]₁` (Rust `ParamsKZG.g`,
`params.rs:19-24`; `commit` asserts `params.g.len() >= size`, `kzg/mod.rs:157-164`) and the G2
elements `[1]₂, [τ]₂`. Every G1 element it outputs comes with a representation over these `D`
elements, i.e. a polynomial of degree `< D`. **`D` is the only degree bound in the system.**

`D` is not `n = 2^k` in general:

* default build: `g.len() = g_lagrange.len() = 2^k` (`max_k`, `params.rs:27-31`, asserts the two
  lengths equal), and the SRS file may be *larger* than the circuit (`downsize`,
  `params.rs:44-53`, is a prover-side convenience; nothing forces it);
* `single-h-commitment`: the monomial basis is extended so that the whole quotient fits,
  `with_extended_monomial` (`params.rs:83-94`), so `D ≥ (n − 1)·quotient_poly_degree`;
* a real ceremony SRS has a `D` fixed by the ceremony, typically far above `n`. An algebraic
  adversary may use all of it whatever the honest prover uses.

So the theorem cannot say "degree `< n`". It must say "degree `< D`, where `D` is the number of
G1 powers published by the setup", and **`D` must be a parameter of the top-level theorem**.

### 4.3 What the layers above must do with `D`

* **q-DLOG instance.** The reduction is given `[x^i]₁, i ≤ q₁` and `[x^j]₂, j ≤ q₂`; it needs
  `q₁ = D − 1` and `q₂ = 1`. In VCVio's terms: `PairingDLog.Adversary F G₁ G₂ (D − 1) 1`.
* **Schwartz–Zippel degrees.** Every polynomial identity checked at a random point has degree
  bounded in terms of `D`, not `n`:
  * multi-open, at `x3`: degree `≤ D − 1 + Σ_i |S_i|` (§3.5, event E3);
  * the quotient identity at `x`. The quotient is read as `quotient_poly_degree` limbs
    (`plonk/verifier.rs:287-291`; one limb under `single-h-commitment`), recombined with
    `splitting_factor = x^{n−1}` (`plonk/verifier.rs:326`), i.e. the verifier treats
    `h(X) = Σ_i X^{(n−1)·i}·h_i(X)`. An honest limb has degree `< n − 1`
    (`plonk/prover.rs:98`, `chunks_exact(n − 1)`), but an adversarial limb has degree up to
    `D − 1`, so `deg h ≤ (n − 1)(ℓ − 1) + D − 1` with `ℓ` the number of limbs. Soundness is not
    harmed (the recombination is still *a* polynomial and the identity `gates = Z_H·h` is still
    checked at a random `x`), but the error term of the vanishing argument is
    `(d_gate·(D − 1) + …)/|challenge set|`, with `D` and not `n`. Likewise every advice,
    permutation, lookup and trash polynomial has degree `< D`, not `< n`: the IOP-layer lemmas
    must be stated for degree-`< D` oracles, and the claims that need "values on the domain `H`"
    must go through evaluation on `H`, never through "the polynomial of degree `< n`".
  * the extracted witness is the table of values of the extracted polynomials on `H`; nothing
    requires (or lets one prove) that the polynomials are the low-degree extensions of it.
* **`D` versus `|F|` and the challenge sets.** With truncated `x3` the bound is roughly
  `(D + Σ|S_i|)·⌈p/2^128⌉/p ≈ (D + 28)/2^128`; for `D = 2^26` that is `≈ 2^-102` for this single
  event. Not a problem, but it is the dominant *statistical* term of the multi-open and it is
  linear in `D`, so it must be visible in the final bound.
* **`KeyOf circuit vk`.** The fixed and sigma commitments of the key are not adversarial; the
  predicate must supply, for each, a polynomial of degree `< D` (in fact `< n`) with
  `commitment = commit(SRS, polynomial)`. The multi-open theorem needs a representation
  polynomial for **every** one-piece commitment in the query list, whoever produced it
  (prover message, key, committed instance), see §7.2.

---

## 6. The `DualMSM` guard

**Data.** `DualMSM` is a pair of G1 multi-scalar multiplications `(left, right)`
(`poly/kzg/msm.rs:195-198`; Lean `Reference/Exec/Kzg/Msm.lean:216-218`; `G₂`, `Gₜ` are phantom
parameters in the port). An `MSMKZG` is three parallel vectors `scalars`, `bases`, `labels`
(`msm.rs:30-34`; Lean `Msm.lean:94-97`); its value is `eval = Σ scalarᵢ · baseᵢ`
(`msm.rs:140-146`; Lean `MSMKZG.eval`, `Msm.lean:148-152`).

**Meaning.** A `DualMSM` is an *unevaluated, deferred claim*

```
e(eval left, [τ]₂) = e(eval right, [1]₂)          (in exponents: a·τ − b = 0, `rustEq a b τ`)
```

It is what remains of a KZG opening check once everything that does not need a pairing has
been done. `multi_prepare` returns
`left = [(1, π)]`, `right = final_com ++ [(x3, π), (v, −G)]` (`kzg/mod.rs:540-558`; Lean
`phaseC`, `MultiOpen.lean:368-379`, where the last two terms are
`{scalars := #[b.x3, v], bases := #[pi, P.g₁⁻¹]}`), i.e. the claim
`τ·π = Fin(τ)·G − v·G + x3·π`.

**Why a guard and not a Boolean.** The claim is linear in `(left, right)`: if
`(L₁,R₁)` and `(L₂,R₂)` hold then so does `(c₁L₁ + c₂L₂, c₁R₁ + c₂R₂)`, and conversely for
random `c` with the usual `1/|set|` loss. The type therefore carries `scale` and `add_msm`
(`msm.rs:271-280`; Lean `DualMSM.scale`, `DualMSM.addMsm`, `Msm.lean:232-239`). This is what
lets (a) several proofs share one pairing (`Guard::batch_verify`, `poly/commitment.rs:77-94`;
Lean `Guard.batchVerify`, `Reference/Exec/Pcs.lean:71-76`) and (b) the IVC accumulator *be* a
deferred KZG check: an accumulator is a pair of points `(L, R)` with the same meaning, and
`KzgAcc.check` checks `e(L, s_g2)·e(R, n_g2) = 1` (`Reference/AccumulatorVerdict.lean:325-345`;
the lemma at `AccumulatorVerdict.lean:889` identifies
`DualMSM.check (DualMSM.new (MSMKZG.fromBase L) (MSMKZG.fromBase R)) params = true` with
`rustPairingCheck params L R`, defined at `:250`). The scaling step is sound only for a nonzero
factor: `dualMsm_scale_check` (`Reference/Theory/Lemmas.lean:129`) has the hypothesis `c ≠ 0`
and the file gives the `c = 0` counterexample.

**How `prepare` returns it.** `prepare` (`plonk/verifier.rs:659-696`) = `parse_trace` then
`verify_algebraic_constraints`, which ends with
`CS::multi_prepare(&queries, transcript).map_err(|_| Error::Opening)` (`plonk/verifier.rs:651`).
The return type is `CS::VerificationGuard = DualMSM<E>`. **`prepare` does no pairing.** A
`prepare` that returns `Ok(guard)` has proved nothing about openings; it has only checked
that the proof parses, that no duplicated query exists, and that no panic site was hit.

**How it is finally checked.** `Guard::verify(self, params)` =
`self.check(params).then_some(()).ok_or(Error::OpeningError)` (`msm.rs:223-234`), with

```
check: multi_miller_loop([(left, s_g2_prepared), (right, n_g2_prepared)])
           .final_exponentiation().is_identity()                       (msm.rs:284-308)
```

Lean: `DualMSM.check` (`Msm.lean:265-276`):
`decideBool (P.decEqGₜ (Additive.toMul (P.e (ofMul left) (ofMul params.sG2Prepared) + P.e (ofMul right) (ofMul params.nG2Prepared))) 1)`.
`Reference.verify` (`Reference/Verdict.lean:88-94`) runs `prepare`, then `t.assertEmpty`, then
`unless DualMSM.check g params do throw (Fault.error Error.opening)`; it inlines `check` and
not `DualMSM.verify` (`Msm.lean:291-301`), whose two extra panic sites (`msm.rs:286`, `:142`)
cannot fire on the guard `multiPrepare` builds (docstring at `Msm.lean:278-290`).

**What the spec must say about it.**

1. *Guard semantics lemma* (pure algebra, no probability): for
   `params = ofParams g₂ [τ]₂`, `DualMSM.check g params = true ↔
   τ • (eval g.left) = eval g.right` (additively). This is `rustEq_iff` lifted from exponents
   to group elements using `hNonDeg`; it is the bridge to ArkLib's `verify_opening_equation`.
2. *The guard is the acceptance condition.* The multi-open soundness theorem is about
   "`multiPrepare` returned `g` **and** `DualMSM.check g params = true`". A theorem about
   `multiPrepare` alone is vacuous for security.
3. *Accumulator.* Because the accumulator reuses the same claim shape, the multi-open theorem
   should be stated for the abstract acceptance predicate `GuardHolds τ (L, R) := τ • L = R`,
   and the accumulator's deferred-check soundness should consume *that* predicate, not
   `DualMSM.check`. In an IVC step the guard of the inner proof is not checked by a pairing;
   it is folded into the accumulator with a random scalar. The statement "accumulator holds ⇒
   each folded guard holds, except with probability `k/|set|`" is the same linear-combination
   lemma as events E2/E4/E5 of §3 and should be one shared lemma (`batch_zero_of_random_comb`).

---

## 5. Edge cases and hazards, with evidence

| # | Case | What happens | Evidence | Consequence for the spec |
|---|------|--------------|----------|--------------------------|
| 5.1 | **Same commitment, same point, two values** (one-piece, *same slot*) | `Error::DuplicatedQuery`, whatever the values (also when they are equal) | `kzg/utils.rs:57-59`; Lean `Kzg/Utils.lean:177-178`; KAT `duplicate_slot_distinct_values_rejects_ok` (`Kzg/Utils.lean`) | The verifier *rejects every proof* for a key that queries one column twice at one point. Not a soundness issue; a completeness precondition: `OpeningFits.once : Q.Nodup` (`Spec/Supported.lean:166-177`, comment at `:354`). |
| 5.2 | **Same group element in two slots**, same point, two values | Not detected by grouping: `OnePiece` equality is `std::ptr::eq` (`poly/query.rs:125`), the port compares `CommitSlot`s (`MultiOpen.lean:88-94`). The two are separate entries of the same point set | KAT `fixtureShape_groups_ok` (equal identity commitments in distinct slots form distinct entries) | Soundness must *not* use "equal commitments ⇒ same polynomial". In the AGM each **slot** has its own representation polynomial; two slots with the same group element and different polynomials `P ≠ P'` give `(P − P')(τ) = 0`, which is the q-DLOG event E1 (§3.4). The proof of §3 handles it without a special case, because it never identifies polynomials through group elements. |
| 5.3 | **Same `Linear` commitment twice** | `Linear` equality is by value (points and scalars) | `poly/query.rs:127-131`; `kzgCommitBeq`, `MultiOpen.lean:88-94` | The verifier builds exactly one `Linear` query (`plonk/verifier.rs:647`), so this cannot occur in `prepare`. For the abstract theorem, allow any number and treat `Linear` like one-piece. |
| 5.4 | **Duplicate `(commitment, point)` with dummy queries on** | **panic** in `compute_dummy_queries` (`utils.rs:160`), before `construct_intermediate_sets` could return the error | Lean `computeDummyQueries`, `Kzg/Utils.lean:249-286` (`Fault.panic`) | With `dummyQueries = true` case 5.1 is an abort, not a rejection. Soundness unaffected (not an acceptance). The existing statements fix `dummyQueries = false` (`Native.lean:105`); the security spec should either do the same or prove the dummy pass sound separately (§1.5: it only adds claims). |
| 5.5 | **Identity commitments** | The point at infinity is a valid encoding; nothing rejects it. `f_com`, `π`, any advice commitment may be the identity | Rust decoding accepts infinity (`from_compressed`; the Keccak absorption encodes identity as 128 zero bytes, `transcript/implementors.rs:265-313`); the Poseidon fixture has identity commitments (KAT `fixtureShape_groups_ok`) | No special case. Its representation polynomial is whatever the adversary says (the zero polynomial, or any polynomial vanishing at `τ`: event E1). |
| 5.6 | **Rotation points coinciding** | Points are compared as field elements (`utils.rs:51-52`). `x·ω^a = x·ω^b` iff `a ≡ b (mod n)` (for `x ≠ 0`). The same column at two such rotations ⇒ 5.1 ⇒ every proof rejected | `RotationsApart k Q := ∀ a ∈ Q, ∀ b ∈ Q, (2^k : Int) ∣ a.2 − b.2 → a.2 = b.2` (`Spec/Supported.lean:158-159`), field `Supported.rotations` (`:350`) | Completeness precondition, and a *structural* one: the shape of the point sets is a function of the key only when rotations are apart and `x ≠ 0` (`Supported.pointSetsFixed`, `:360`). For soundness nothing is needed: the theorem is stated for whatever sets `constructIntermediateSets` returns. |
| 5.7 | **`x = 0`** | All rotation points collapse to `0`; any column queried at ≥ 2 rotations hits 5.1 | same code | Probability `≤ ⌈2^256/p⌉/2^256` per query in the ROM; belongs to the verifier-side completeness bound, not to soundness. |
| 5.8 | **`x3 ∈ S_i`** (challenge equals an evaluation point) | `den = Π(x3 − z) = 0`, `den.invert().unwrap()` **panics** | `kzg/mod.rs:479`; Lean `MultiPrepare.fEval`, `MultiOpen.lean:205-215`, `Fault.panic "proofs/src/poly/kzg/mod.rs:479"`; KAT `moFEvalPanic_ok` | Not an acceptance: `Reference.verify` returns `.error (Fault.panic …)`. Soundness: the event is simply outside "accepts". Verifier-side completeness: needs `x3 ∉ ⋃ S_i` (hypothesis on the transcript, or a `Σ|S_i|·⌈p/2^128⌉/p` term). Operational hazard: a panic in a verifier is a denial-of-service surface; reaching it needs a 128-bit truncated hash output to equal `x·ω^a`, so it is not practical, but the Rust should return an error. |
| 5.9 | **Duplicate points inside a set** | `lagrange_interpolate` asserts distinct points (`utils/arithmetic.rs:172-226`; Lean `lagrangeInterpolate`, `Arith.lean:283-300`, panics `:173`, `:177`) | A set is a set of *point indices* and equal points share an index, so the points of a set are pairwise distinct by construction | Unreachable; the theorem needs the lemma "`constructIntermediateSets` returns sets of pairwise distinct points" to use interpolation uniqueness (§3.5). |
| 5.10 | **Zero challenges** | `c1_0 = c4_0 = T(x^0) = 1` always. `x1 = 0` ⇒ all other `c1_j = 0`: only the first commitment of every set is checked. `x2 = 0` ⇒ only set 0 contributes to `f_eval`. `x4 = 0` ⇒ `Fin = q_0`, `f` unchecked. Individual `T(x^j) = 0` is possible with `x ≠ 0` | `truncated_powers`, `utils/arithmetic.rs:255-257` | No special case: these are points of the challenge space on which the batching fails and they are counted in E2, E4, E5. The spec must not assume "challenges are nonzero" anywhere in the multi-open (contrast `dualMsm_scale_check`, which needs it for the accumulator scaling). |
| 5.11 | **Truncation** | `x1`, `x4`: per-power truncation; `x3`: truncated challenge; `x2`: full | §1.3 | §3.6: the error terms for `x1`, `x4` are not Schwartz–Zippel terms. |
| 5.12 | **Challenge sampling is not uniform** | Keccak: 32-byte digest read big-endian and reduced mod `r` (`sample_keccak_digest_be_mod_r`, `transcript/implementors.rs:20-41`). `2^256/r ≈ 2.21`, so a field element has 2 or 3 preimages: point probability `≤ 3/2^256 ≈ 1.36/r` | read | Every "`k/|F|`" term becomes `k·⌈2^256/p⌉/2^256`; every "`k/2^128`" term for truncated values becomes `k·⌈⌈2^256/p⌉·p/2^128⌉/2^256` (count of digests whose reduction truncates to a given 128-bit value). State the lemmas for a challenge distribution with a **max point probability `μ`** rather than for the uniform distribution on `F`. |
| 5.13 | **Consecutive squeezes** (`x1`, `x2` with nothing absorbed between) | Keccak `squeeze` re-seeds the state with the digest (`transcript/implementors.rs:199-210`), so `x2 = sample(K(K(state)))` | read | In the ROM `x2` is a fresh oracle answer given `x1`. The Fiat–Shamir layer must model the challenge chain, not "one hash per round". |
| 5.14 | **G1 points from the proof: on curve? in the subgroup?** | Yes to both. Transcript `read` for `G1Projective` calls `Self::from_bytes` (`transcript/implementors.rs:305-313`), which is `from_compressed` (`W/curves/src/bls12_381/g1.rs:762-764`), which is `from_compressed_unchecked(bytes).and_then(|p| CtOption::new(p, p.is_on_curve() & p.is_torsion_free()))` (`g1.rs:369-371`). `from_uncompressed` checks only on-curve (`g1.rs:350-352`) but is not on the proof path | read | In the port `G₁` is an abstract prime-order group, so subgroup membership is *by type*; the assumption that makes this honest is the codec assumption (`G1Codec.ofCompressed?`, `Reference/Common/Codec.lean:106-110`; `Spec/Assumptions/Codec.lean`). The AGM statement relies on it: a point outside the prime-order subgroup has no representation over the SRS. |
| 5.15 | **Key and params are read unchecked** | `RawBytesUnchecked` skips curve/subgroup checks (`params.rs:199-272`) | read | Out of the proof path; covered by `KeyOf` and by the hypothesis on `params` (§4.1). |
| 5.16 | **`ParamsVerifierKZG.read` versus `verifier_params`** | different `n_g2` when the file's `g2` is not the canonical generator | §4.1 | hypothesis `params = ofParams g₂ [τ]₂`. |
| 5.17 | **`collapse` under truncation** | `q_coms[i]`, `i ≥ 1`, is collapsed to one point before scaling (`kzg/mod.rs:497-498`; `msm.rs:94-106` has a `debug_assert` on labels) | Lean `collapseSkip1`, `MultiOpen.lean:221-225` | Value-preserving (`eval` unchanged); a lemma `eval (collapse m) = eval m` is all the theory needs. The `debug_assert` is not modelled. |
| 5.18 | **Commitments the prover did not send** | Committed instances are *arguments* of `prepare` (`plonk/verifier.rs:666`), absorbed into the transcript, and queried like advice (`plonk/verifier.rs:579-647`) | read | In the knowledge-soundness game the adversary chooses the statement, so committed-instance commitments are adversarial G1 elements and need representations too (they must be in the `groups` field of the adversary's output). `Reference.verify` itself fixes them: `prepare E F vk [[1]] [[inst.toList]]` (`Verdict.lean:91`), i.e. one committed instance equal to the identity point (docstring `Verdict.lean:80-83`: "a committed instance equal to the identity point, which is the shape the generated contract supports"). Its representation is the zero polynomial and is not adversarial. The general theorem (for `prepare` with arbitrary committed instances, as the IVC layer needs) must take their representations from the adversary. |

---

## 2. Which published scheme is it?

### 2.0 What I could and could not fetch

| Source | Result |
|---|---|
| halo2 book, "Multipoint opening argument" (`zcash/halo2`, `book/src/design/proving-system/multipoint-opening.md`) and "Protocol description" (`book/src/design/protocol.md`), from raw.githubusercontent.com | **Fetched**, but through the fetch tool's summarising model, which refuses long verbatim quotes. The formulas below are as it relayed them; the short fragments in quotation marks are the ones it returned verbatim. I did not see the raw file. |
| BDFG20, ePrint 2020/081 (`eprint.iacr.org/2020/081`, `.pdf`, and an archive URL) | **HTTP 403 on every attempt.** Not read. |
| GWC19 (PLONK), ePrint 2019/953 | **HTTP 403.** Not read. |
| BFL20 (q-DLOG classification), `core.ac.uk` mirror and `iacr.org/archive` | **HTTP 403.** Not read. |
| A secondary explainer of BDFG20 §4 (`hackmd.io/@levs57/By3-PGiBn`) | Fetched (summarised). Confirms the *protocol* of BDFG20's second scheme; says nothing about security. |
| Isabelle AFP "Polynomial Commitment Schemes" outline PDF | Fetched and read page by page (§8.3). |

So **the theorem statements of GWC19 and BDFG20 in §2.3–§2.4 are written from memory and are
not verified against the PDFs.** I mark each one. Wording and numbering must be checked by
someone with access before they are cited in the spec. The protocol descriptions are
corroborated (halo2 book: fetched; BDFG20 §4: secondary source); the security statements are
not.

### 2.1 Identification

`multi_prepare` is **the halo2 multipoint opening argument, verbatim in structure, followed
by one single-point KZG opening** in place of the inner-product argument.

halo2 book, protocol description, steps 11–19 (as relayed by the fetch): the verifier sends
`x_1, x_2`; prover and verifier fold the commitments of each point set with `x_1`
("`Q_{σ(i)} := [x_1] Q_{σ(i)} + A_i`"), likewise the polynomials `q_i` and the interpolants
`r_i`; the prover commits to
`q'(X) = Σ_i x_2^i · (q_i(X) − r_i(X)) / Π_j (X − ω^{(q_i)_j}·x)` (commitment `Q'`); the verifier
sends `x_3`; the prover sends `u` with `u_i = q_i(x_3)`; the verifier sends `x_4`; both set
`P = Q' + x_4·Σ_i x_4^i·Q_i` and
`v = Σ_i x_2^i·(u_i − r_i(x_3))/Π_j(x_3 − ω^{(q_i)_j}·x) + x_4·Σ_i x_4^i·u_i`; the prover sets
`p(X) = q'(X) + x_4·Σ_i x_4^i·q_i(X)` and opens it at `x_3` with the inner-product argument.

Correspondence with this repository:

| halo2 book | here | differences |
|---|---|---|
| `x_1`, Horner fold `Q := [x_1]Q + A_i` | `x1`, `q_coms[i] = Σ_j c1_j·C_{i,j}` | coefficient order reversed (the *first* commitment gets `x1^0`), and `c1_j = T(x1^j)` under truncation |
| `Q'`, `q'` | `f_com`, `f` | same polynomial |
| `x_2` | `x2` | same |
| `x_3`, `u` | `x3` (truncated), `q_evals_on_x3` | truncation |
| `x_4`; `P = Q' + x_4 Σ x_4^i Q_i` | `x4`; `final_com = Σ_{i<m} c4_i·q_coms[i] + c4_m·f_com` | here `f` gets the *last* coefficient and `q_0` gets 1; `c4_i = T(x4^i)` under truncation |
| inner-product argument on `(P, x_3, v)` | one KZG opening `π`, check `e(final_com − v·G, [1]₂) = e(π, [τ − x_3]₂)` | the PCS |
| (halo2: the `h` and random-poly terms are folded into `Q_0`) | here the quotient enters through the `Linear` linearisation commitment (Maller's optimisation) as an ordinary query | |
| — | dummy queries; sorting of the point sets by cardinality | Midnight additions |

It is **not** GWC19: GWC19 sends one opening proof per *distinct evaluation point* of the PLONK
statement (two: `z` and `zω`) and checks them with one random scalar; here the number of G1
elements in the opening is 2 whatever the number of points, plus `m` field elements. The test
name `test_roundtrip_gwc` (`poly/kzg/mod.rs:604`) is a leftover.

It is **not** BDFG20's first scheme: that one sends a single `W = [h(x)]₁` and has the verifier
compute `[Z_{T∖S_i}(x)]₂` in G2, which needs `|T|` powers in G2; here the verifier holds
only `[τ]₂` (`ParamsVerifierKZG`).

It is **a variant of BDFG20's second scheme (SHPLONK)**, with these exact differences
(BDFG20 §4 as I remember it and as the secondary source describes it):

| BDFG20 §4 | here |
|---|---|
| one challenge `γ`; `f = Σ_i γ^{i−1}·Z_{T∖S_i}·(f_i − r_i)`, `W = [f/Z_T]₁` | two challenges: `x1` batches the polynomials that share a point set into `q_i`, then `x2` plays `γ` over the sets. `f/Z_T = Σ_i x2^i (q_i − r_i)/Z_{S_i}`: **`f_com` is exactly BDFG's `W`** for the polynomials `q_i` |
| challenge `z`; the prover sends **no evaluation**; `L(X) = Σ_i γ^{i−1}·Z_{T∖S_i}(z)·(f_i(X) − r_i(z)) − Z_T(z)·h(X)` vanishes at `z`; `W' = [L(x)/(x − z)]₁` | challenge `x3`; the prover **sends `u_i = q_i(x3)`** (`m` scalars); the verifier computes `f_eval`; a further challenge `x4` batches the `m + 1` claims `q_i(x3) = u_i`, `f(x3) = f_eval` into one; `π` opens the batch |
| verifier: `F = Σ_i γ^{i−1}Z_{T∖S_i}(z)·cm_i − [Σ_i γ^{i−1}Z_{T∖S_i}(z)r_i(z)]₁ − Z_T(z)·W`, accept iff `e(F + z·W', [1]₂) = e(W', [x]₂)` | verifier: `final_com`, `v` as in §1; accept iff `e(final_com − v·G + x3·π, [1]₂) = e(π, [τ]₂)` |
| proof: 2 G1 | proof: 2 G1 + `m` scalars |
| 2 rounds of challenges | 4 challenges (`x1, x2 | x3 | x4`), 3 rounds |

The last step here — prove `m + 1` evaluations at the single point `x3` with one random
combination and one KZG proof — is precisely **GWC19 §3.1, the same-point case** (`γ := x4`,
polynomials `q_0, …, q_{m−1}, f`). So:

> **multi-open here = (halo2 multipoint reduction: all claims ⟶ `m + 1` claims at one point
> `x3`) ∘ (GWC19 same-point batched KZG opening).**

That decomposition is also the proof structure of §3, and it is how the security argument
should be cited: GWC19's lemma for the last step, a Schwartz–Zippel reduction (the one BDFG20
and the halo2 book both use) for the first.

### 2.2 The halo2 book's security claim (fetched, summarised)

The protocol page has a section on witness-extended emulation. As relayed: the analysis is in
the algebraic group model with *state-restoration* witness-extended emulation (Ghoshal–Tessaro,
[GT20]) for the Fiat–Shamir transform in the random-oracle model; the claim is an unnumbered
statement followed by a "_Proof._" block that uses [GT20, Theorem 1] as a black box and a
Lemma 1 for the inner-product step; the bound has the shape

```
Adv^{sr-wee}(A, D, E, λ)  ≤  q·ε  +  Adv^{dl-rel}_{G, n+2}(B, λ),      ε ≤ n_g·(n − 1)/|Ch|
```

with `q` the number of oracle queries of the (algebraic) prover and `ε` a bound on
`|badch(τ')|/|Ch|` for every partial transcript `τ'`; for the multipoint part the page says
(verbatim fragment) "the remainder of this proof is mainly tedious application of the
Schwartz-Zippel lemma". The page does not mention KZG or pairings.

What this gives the plan: (i) the *shape* of the target bound (`q·ε_bad + Adv_hard`) and the
right Fiat–Shamir notion (state-restoration soundness with a per-partial-transcript bad
challenge set), which is the interface §7 exposes; (ii) confirmation that no published text
contains the Schwartz–Zippel part of the multipoint argument in detail — it has to be written,
and §3 writes it. It does **not** give a theorem for the KZG instantiation, for truncated
challenges, or for `ε` with the constants of this protocol.

### 2.3 GWC19 §2–§3 (FROM MEMORY — not verified, eprint returned 403)

* **Q-DLOG** (GWC19 Def. 2.1, as I recall it): for `(G1, G2)`, given
  `[1]₁, [x]₁, …, [x^Q]₁, [1]₂, [x]₂, …, [x^Q]₂` for uniform `x ∈ F`, no efficient algorithm
  outputs `x` except with negligible probability. Note the *symmetric* form (powers up to `Q`
  on both sides); the asymmetric `(q₁, q₂)` form is BFL20's and is what VCVio defines. The
  reduction of §3 needs only `(D − 1, 1)`.
* **Real versus ideal pairing checks** (GWC19 Lemma 2.2, as I recall it): assuming Q-DLOG, for
  an algebraic adversary in a protocol with a degree-`Q` SRS, the probability that a real
  pairing check passes exceeds the probability that the corresponding *ideal* check (the same
  equation between the representation polynomials, as a polynomial identity) holds by at most
  a negligible amount. This is event E1 of §3.
* **Polynomial commitment scheme, knowledge soundness in the AGM** (GWC19 Def. 3.1, as I recall
  it): for every algebraic adversary `A` in the opening protocol there is an efficient
  extractor `E` which, given access to `A`'s messages, outputs `f_1, …, f_t ∈ F_{<d}[X]` such
  that the probability that the verifier accepts and `s_i ≠ f_i(z_i)` for some `i` is
  negligible.
* **Batched KZG** (GWC19 §3.1, as I recall it): `srs = ([1]₁, …, [x^{d−1}]₁, [1]₂, [x]₂)`,
  `com(f) = [f(x)]₁`; same-point opening: the verifier sends `γ`, the prover sends
  `W = [Σ_i γ^{i−1}(f_i(x) − f_i(z))/(x − z)]₁`, the verifier accepts iff
  `e(Σ_i γ^{i−1}·cm_i − [Σ_i γ^{i−1} s_i]₁, [1]₂) · e(−W, [x − z]₂) = 1`; the two-point version
  adds a second batch `(γ', W')` and a verifier-chosen `r'`. The lemma states that the scheme
  is a `d`-polynomial commitment scheme, i.e. knowledge sound in the AGM, under Q-DLOG. The
  paper gives an asymptotic statement ("negl(λ)"), not a concrete bound.

### 2.4 BDFG20 (FROM MEMORY — not verified, eprint returned 403)

* Abstract, as I recall it: an enhanced KZG where a single group element is an opening proof
  for several polynomials, each evaluated on its own subset of points; plugged into PLONK; and
  a second scheme whose proof is two group elements with better verifier complexity.
* The definition of knowledge soundness is a game (as I recall it): `A`, given the SRS, outputs
  `cm_1..cm_k`; the extractor, given `A`'s messages, outputs `f_1..f_k ∈ F_{<d}[X]`; `A` outputs
  `T`, the subsets `S_i ⊂ T` and `r_i ∈ F_{<|S_i|}[X]`, then plays the opening protocol; `A`
  wins if the verifier accepts and **`Z_{S_i} ∤ (f_i − r_i)` for some `i`**. The scheme is
  knowledge sound in the AGM if every algebraic `A` wins with negligible probability. Both
  schemes are proved knowledge sound in the AGM under Q-DLOG, through the "real pairing check
  ⟶ ideal check" lemma and a divisibility claim of the form: *if `Z_{S_i} ∤ F_i` for some
  `i`, then except with probability `k/|F|` over `γ`, `Z_T ∤ Σ_i γ^{i−1}·Z_{T∖S_i}·F_i`.* I do
  not remember the numbering of these statements and I do not vouch for the constant.
* The winning condition "`Z_{S_i} ∤ (f_i − r_i)`" is the right form of the conclusion for the
  Lean theorem too (§7.2): for distinct points it is equivalent to "some claimed value is not
  the evaluation", and it is stated per (commitment, point set), which is how
  `constructIntermediateSets` organises the data.

### 2.5 Caveats from the literature (search snippets only, papers not read)

* Lipmaa–Parisella–Siim, "On Knowledge-Soundness of Plonk in ROM from Falsifiable Assumptions"
  (ePrint 2024/994; ArkLib's `docs/kb/papers/LPS24.md` cites it as the AGM/PLONK reference).
  The search summary says it proves KZG extractability under ARSDH and discusses that the
  *linearised* opening used in Plonk and Marlin is **not secure in AGMOS** (the AGM with
  oblivious sampling). This repository uses a linearisation commitment. In the plain AGM (every
  group element comes with a representation over the SRS) the linearisation is harmless (§3.3);
  the spec should say explicitly that the model is the plain AGM of Fuchsbauer–Kiltz–Loss and
  that obliviously sampled group elements are outside it. Hash-to-curve does not occur in this
  verifier, but G1 points are *decoded from bytes*: an adversary can produce a valid subgroup
  point by decoding random bytes without knowing a representation. That is exactly the
  oblivious-sampling gap, and it is a modelling assumption of the AGM that the spec must state
  rather than a fact that can be proved.
* Chmel–Hubáček–Stejskal (ePrint 2026/284, search summary only): "knowledge soundness in the
  AGM" for a PCS is not automatically extractability in the usual sense. Not read.

---

## 3. AGM soundness of the multi-open: the proof, event by event

This section is my own derivation (the halo2 book says of the corresponding part only that
it is a "tedious application of the Schwartz-Zippel lemma"). It is written so that each step
is one Lean lemma of §7.

### 3.1 Setting and notation

* Setup: `τ ← F` uniform. G1 SRS `σ₁ = ([τ^i]₁)_{i<D}`, G2 SRS `([1]₂, [τ]₂)`.
  `params = ofParams g₂ [τ]₂`.
* `commit(P) = Σ_i P_i·[τ^i]₁ = [P(τ)]₁` for `P ∈ F[X]`, `deg P < D`.
* Challenge distributions. Let `μ` be the largest probability with which the challenge
  sampler outputs any single field element (`1/p` for an ideal sampler; `≤ ⌈2^256/p⌉/2^256 =
  3/2^256` for the Keccak sampler, §5.12). Let `μ_T` be the same for the truncated sampler
  `T ∘ sample`: `μ_T ≤ ⌈p/2^b⌉·μ`, `b = 128`. For BLS12-381 and Keccak, `μ_T ≈ 2^-127.56`.
* The **truncated batching error**. For `k ≥ 1`

  ```
  β_k  :=  max over δ ∈ F^k, δ ≠ 0, of   Pr_{x ← sample} [ Σ_{j<k} T(x^j)·δ_j = 0 ].
  ```

  `β_1 = 0` (`T(x^0) = T(1) = 1`), `β_2 ≤ μ_T`, `β_k` is non-decreasing in `k`. For `k ≥ 3` I
  have **no rigorous bound** (§3.6).

### 3.2 The algebraic adversary and the order of events

An *algebraic* prover outputs, with every G1 element `C` it sends, a coefficient vector
`a ∈ F^D` with `C = Σ_i a_i·[τ^i]₁`; write `P_C(X) = Σ_i a_i X^i`, `deg P_C < D`. The vector is
supplied **at the moment the element is sent** (in the Fiat–Shamir game: at the moment it
first appears in a random-oracle query), so `P_C` is a function of the adversary's view up to
that moment and is independent of every later challenge. This is the only place where the
model is used. Representations are attached to *messages* (slots), not to group elements: two
messages with the same group element may carry different polynomials (§5.2).

Non-adversarial G1 elements: the fixed and sigma commitments of the key, with the polynomials
given by `KeyOf circuit vk`; the generator `G = [1]₁` (polynomial `1`); the identity committed
instance (polynomial `0`).

The representation polynomial of a query's commitment:

* `onePiece slot C` ↦ `P_slot`;
* `linear points scalars` ↦ `Σ_t scalars_t · P_{slot(points_t)}` (§3.3).

The multi-open is a public-coin protocol with the following chronology (§1.2):

```
statement  (all commitments with their polynomials, all points z, all claimed values y,
            the scalars of every Linear commitment)            -- fixed before x1
V → P : x1, x2
P → V : f_com        with polynomial f(X), deg < D
V → P : x3  (= T(x3raw) under truncation)
P → V : u_0 … u_{m−1}
V → P : x4
P → V : π            with polynomial w(X), deg < D
accept iff  DualMSM.check (guard) params
```

The claims are `(P_k, z_k, y_k)`, `k` ranging over the queries; a claim is *true* when
`P_k(z_k) = y_k`. Target:

> **Theorem (interactive form).** For every algebraic prover,
> `Pr[ accept ∧ some claim is false ] ≤ ε₁ + ε₂ + ε₃ + ε₄ + Adv^{(D−1,1)-dlog}(B)`,
> with `B` the explicit reduction of §3.4 and
>
> | | `truncatedChallenges = false` | `truncatedChallenges = true` |
> |---|---|---|
> | `ε₁` (x1) | `(N − 1)·μ` | `β_N` |
> | `ε₂` (x2) | `(m − 1)·μ` | `(m − 1)·μ` |
> | `ε₃` (x3) | `(D − 1 + |T|)·μ` | `(D − 1 + |T|)·μ_T` |
> | `ε₄` (x4) | `m·μ` | `β_{m+1}` |
>
> where `m` = number of point sets, `N = max_i n_i` = largest number of commitments sharing a
> point set, `T = ⋃_i S_i` the set of all evaluation points. Under `OpeningFits`
> (`Spec/Supported.lean:166-177`): `m ≤ 8`, `N ≤ 65`, `|T| ≤ 28`.

The Fiat–Shamir version replaces the sum by the state-restoration bound (each of the
adversary's `q` oracle queries may hit the bad set of the round it belongs to):
`≤ q·max(ε₁, ε₂, ε₃, ε₄) + Adv^{dlog}(B)`, or the finer `Σ` over queries by round. That step
belongs to the Fiat–Shamir layer; what this layer must export is the **bad-challenge set of
every partial transcript and its measure** (§3.5, §7.3).

### 3.3 Verifier-built linear combinations (the linearisation commitment)

A `Linear` commitment is never sent; the verifier forms it as an MSM
`Σ_t a_t·B_t` from one-piece commitments `B_t` (quotient limbs: prover messages; simple
selector commitments: key) and scalars `a_t` it computes from challenges and claimed
evaluations (`plonk/linearization/verifier.rs:63-103`). Treatment:

1. Its polynomial is *defined* as `P_lin := Σ_t a_t·P_{B_t}`. By linearity of `commit`,
   `eval(Linear) = [P_lin(τ)]₁`. No assumption is used. `deg P_lin < D`.
2. All `a_t` are functions of data fixed before `x1` (they depend on `x`, `y`, the `β, γ, θ`
   challenges, and the *claimed* evaluations, all read before `multi_prepare` is called). So
   `P_lin` is fixed before `x1`, like a prover polynomial, and the argument below applies to it
   unchanged.
3. The multi-open then proves `P_lin(x) = expected_eval`. What this *means* for PLONK (the
   quotient identity at `x`) is the linearisation lemma of the PLONK layer; it needs the other
   claims of the same batch to be true (the `a_t` contain claimed evaluations), and they are,
   by the same theorem. The multi-open layer exports only "all claims true".
4. In `q_coms[i]` the `Linear` commitment is expanded into its terms (`as_terms`,
   `poly/query.rs:148-163`; Lean `CommitmentReference.asTerms`, `Query.lean:152-160`) and each
   term is scaled by `c1_j`. The lemma needed is `eval (q_coms[i]) = Σ_j c1_j·eval(C_{i,j})`,
   whence `eval(q_coms[i]) = [q_i(τ)]₁` with `q_i := Σ_j c1_j·P_{i,j}`.

Caveat (§2.5): this is sound in the plain AGM. It is the step that fails in models with
oblivious sampling; the spec must name the model.

### 3.4 Step A — from the pairing check to a polynomial identity (the only computational step)

Let `Fin(X) := Σ_{i<m} c4_i·q_i(X) + c4_m·f(X)` and

```
A(X) := Fin(X) − v − (X − x3)·w(X)          ∈ F[X],  deg A ≤ D.
```

**A0 (algebra).** `eval(final_com) = [Fin(τ)]₁` (linearity; `collapse` preserves `eval`), so
`left = [w(τ)]₁`, `right = [Fin(τ) + x3·w(τ) − v]₁`, and by §1.7
`DualMSM.check = true ⇔ τ·w(τ) = Fin(τ) + x3·w(τ) − v ⇔ A(τ) = 0`. Uses: `g₁` generates a
group of prime order (so `a ↦ a·g₁` is injective), `hNonDeg`, bilinearity. This is
`rustEq_iff` plus ArkLib's `verify_opening_equation`.

**E1 (the q-DLOG event).** `E1 := accept ∧ A ≠ 0`. Then `τ` is a root of a nonzero polynomial
of degree `≤ D` all of whose coefficients are known to whoever ran the game (they are computed
from the adversary's representations, the challenges, and the scalars).

*Reduction `B`.* Input: `([x^i]₁)_{i ≤ D−1}`, `([x^j]₂)_{j ≤ 1}`. `B` gives the adversary these
as the SRS (and `params = ofParams [1]₂ [x]₂`), builds the key honestly from the G1 SRS, plays
the verifier (in the ROM version: simulates the oracle lazily), obtains the transcript with all
representations, computes `A`. If `A = 0` it outputs anything. Otherwise it computes the roots
of `A` in `F` (at most `D`; Cantor–Zassenhaus) and outputs the root `ρ` with `[ρ]₁ = [x]₁`
(the second SRS element) if there is one. On `E1` the root `τ = x` is among them, and it is the
only `ρ` with `[ρ]₁ = [x]₁`. Hence

```
Pr[E1] ≤ Pr[ PairingDLog.experiment g₁ g₂ B = true ]            (q₁ = D − 1, q₂ = 1; no loss factor)
```

Remarks for the Lean side. (i) `B` uses root-finding; in Lean it can be the non-computable
`if h : ∃ ρ ∈ A.roots, ρ • g₁ = srs 1 then h.choose else 0`, since VCVio does not track running
time; efficiency is then a remark, as it is for ArkLib's `bindingReduction`. (ii) `B` never
needs `τ ≠ x3` or `τ ≠ 0`. (iii) Only `q₂ = 1` is needed because the verifier pairs with
`[τ]₂` only. (iv) An alternative that avoids root-finding: on `Fin(x3) ≠ v` output the t-SDH
solution `(−x3, c⁻¹·(π − [Q(τ)]₁))` where `Fin(X) − v = (X − x3)·Q(X) + c`; this reduces to
ArkLib's `tSdhExperiment (D − 1)` instead (and to "`τ = x3`", which reveals `τ`). It proves a
theorem under a *stronger* assumption; I recommend q-DLOG as the headline and keep t-SDH as
the fallback if root-finding in Lean turns out to be painful.

**After E1.** `A = 0`, so evaluating at `x3`: **`Fin(x3) = v`.** Everything from here on is
statistical and involves no group element.

### 3.5 Steps B–E — four Schwartz–Zippel-type events, in reverse order of the challenges

Each event has the form "the data fixed before challenge `c` was *doomed*, and `c` fell into a
bad set determined by that data".

**E2 (x4).** Before `x4` the following are fixed: `q_i`, `f`, `x3`, `u_i`, `f_eval`. Put
`δ_i := q_i(x3) − u_i` (`i < m`), `δ_m := f(x3) − f_eval`. `Fin(x3) = v` reads
`Σ_{i ≤ m} c4_i·δ_i = 0`.

```
Bad4(δ) := { x4 : Σ_{i≤m} c4_i(x4)·δ_i = 0 },      E2 := δ ≠ 0 ∧ x4 ∈ Bad4(δ).
```

Without truncation `c4_i = x4^i`: a nonzero polynomial of degree `≤ m` in `x4`,
`Pr[E2] ≤ m·μ`. With truncation: `Pr[E2] ≤ β_{m+1}` by definition.
*After E2:* `u_i = q_i(x3)` for all `i`, and `f(x3) = f_eval`.

**E3 (x3).** Before `x3` are fixed: `q_i`, `r_i`, `S_i`, `x2`, `f`. By construction the points
of each `S_i` are pairwise distinct (§5.9) and `x3 ∉ T` on every accepting run (else `fEval`
panics, §5.8). Let `Z_T := Π_{z∈T}(X − z)`, `Z_i := Π_{z∈S_i}(X − z)`, `Z_{T∖S_i} := Z_T/Z_i`,
and

```
G(X) := f(X)·Z_T(X) − Σ_{i<m} x2^i·(q_i(X) − r_i(X))·Z_{T∖S_i}(X),        deg G ≤ D − 1 + |T|.
```

After E2, `f(x3) = f_eval = Σ_i x2^i·(q_i(x3) − r_i(x3))/Z_i(x3)`; multiplying by
`Z_T(x3) ≠ 0`: `G(x3) = 0`.

```
Bad3(G) := { roots of G in the range of the x3 sampler },      E3 := G ≠ 0 ∧ x3 ∈ Bad3(G).
```

`Pr[E3] ≤ (D − 1 + |T|)·μ_T` (truncated) or `·μ` (not truncated). This is the only term that
grows with `D`.
*After E3:* `G = 0`, i.e. `f·Z_T = Σ_i x2^i·(q_i − r_i)·Z_{T∖S_i}` as polynomials.

**E4 (x2).** Before `x2` are fixed: `q_i`, `r_i` (they depend on `x1`, and `x2` is squeezed
right after `x1`). Evaluate `G = 0` at a point `z ∈ T`: `Z_T(z) = 0`, and `Z_{T∖S_i}(z) = 0`
exactly when `z ∉ S_i`. So for every `z ∈ T`

```
Σ_{i : z ∈ S_i} x2^i · (q_i(z) − r_i(z)) · Z_{T∖S_i}(z) = 0 ,        with Z_{T∖S_i}(z) ≠ 0 for those i.
```

Suppose some `(i, z)`, `z ∈ S_i`, has `q_i(z) ≠ r_i(z)`; let `(i*, z*)` be the first such pair
in a fixed order (a function of pre-`x2` data), and
`e_i := (q_i(z*) − r_i(z*))·Z_{T∖S_i}(z*)` for `z* ∈ S_i`, `e_i := 0` otherwise; `e ≠ 0`.

```
Bad2(e) := { x2 : Σ_{i<m} x2^i·e_i = 0 },      E4 := (∃ i, z ∈ S_i, q_i(z) ≠ r_i(z)) ∧ x2 ∈ Bad2(e).
```

`x2` is never truncated: `Pr[E4] ≤ (m − 1)·μ`. (This is BDFG20's divisibility claim, proved
pointwise; choosing one witness `z*` avoids a union bound over `T`.) Note that `G = 0` is
needed for *all* `f` the prover might send, and it is: the displayed identity does not involve
`f`.
*After E4:* `q_i(z) = r_i(z)` for all `i` and all `z ∈ S_i`, i.e.
`Σ_j c1_j·P_{i,j}(z) = Σ_j c1_j·y_{i,j,z}`.

**E5 (x1).** Before `x1` the statement is fixed. Suppose some claim is false; let `(i*, z*)` be
the first (set, point) with a false claim and `d_j := P_{i*,j}(z*) − y_{i*,j,z*}`
(`j < n_{i*}`), `d ≠ 0`.

```
Bad1(d) := { x1 : Σ_j c1_j(x1)·d_j = 0 },      E5 := (some claim false) ∧ x1 ∈ Bad1(d).
```

Without truncation `Pr[E5] ≤ (n_{i*} − 1)·μ ≤ (N − 1)·μ`. With truncation `≤ β_N`.
*After E5:* every claim is true.

**Assembly.** `accept ∧ some claim false ⊆ E1 ∪ E2 ∪ E3 ∪ E4 ∪ E5` (contrapositive chain: not
E5 ⇒ doomed after x1; not E4 ⇒ `G ≠ 0` whatever `f`; not E3 ⇒ `G(x3) ≠ 0`, so whatever `u`,
`δ ≠ 0`; not E2 ⇒ `Fin(x3) ≠ v`, so `A(x3) ≠ 0`, so `A ≠ 0` whatever `w`; accept ⇒ E1). Each
`Bad` set depends only on data fixed before its challenge, so the probabilities add.

This is a *round-by-round* argument with the state function "doomed" =
(some claim false) → (∃ i,z: `q_i(z) ≠ r_i(z)`) → (`G ≠ 0`) → (`δ ≠ 0`) → (`A ≠ 0`), and it is
the form ArkLib's `rbrKnowledgeSoundness` (`OracleReduction/Security/RoundByRound.lean:487`)
and the halo2 book's `badch(τ')` both want. The extractor is trivial: read the representation
polynomials off the adversary's output (as in the Isabelle AFP proof, §8.3).

**Lemmas this needs about the executable code** (deterministic; each is a statement about a
function of §1, proved once and reused by completeness):

1. `constructIntermediateSets` on success: every query `(C, z, y)` appears as
   `y = evals[position of z in its set]` of the entry of `C`; the points of a set are pairwise
   distinct; every entry's set is one of the returned sets. (Grouping correctness.)
2. `buildQ`: `eval(qComs[i]) = Σ_j c1_j·eval(C_{i,j})` and
   `qEvalSets[i][ℓ] = Σ_j c1_j·y_{i,j,ℓ}`, with the *same* `c1_j`; the output permutation is
   applied to all three arrays alike.
3. `lagrangeInterpolate points evals` on distinct points is the unique polynomial of degree
   `< |points|` with those values; `evalPolynomial` evaluates it.
4. `fEval` on success `= Σ_i x2^i·(u_i − r_i(x3))/Z_i(x3)`, and it succeeds iff `x3 ∉ T`.
5. `finalCom`, `vCalc`: `eval(finalCom) = Σ_{i<m} c4_i·eval(qComs[i]) + c4_m·fCom`,
   `v = Σ_{i<m} c4_i·u_i + c4_m·fEval`, same `c4_i`. (Two separate power streams in the code,
   `kzg/mod.rs:501-505` and `:520-524`: the lemma that they agree is the one whose failure
   would be a real bug.)
6. The guard semantics lemma of §6.

### 3.6 The truncated-powers terms `β_N`, `β_{m+1}`: what is and is not proved

With `truncated-challenges` the coefficients are `c_j = T(x^j)`: each **power** is reduced mod
`2^128` separately (`utils/arithmetic.rs:255-257`). The map `x ↦ (T(x^0), …, T(x^{k−1}))` is not
polynomial, so `Σ_j T(x^j)·δ_j` is not a polynomial in `x` and Schwartz–Zippel says nothing
about its zeros. What I can prove:

* `β_1 = 0`; `β_2 ≤ μ_T` (`δ_0 + T(x)·δ_1 = 0` fixes `T(x)`).
* If `δ` is supported on `{0, j}`: `T(x^j) = −δ_0/δ_j` has at most `j·⌈p/2^128⌉` solutions `x`
  (`x^j` takes each value at most `j` times), so the probability is `≤ j·⌈p/2^128⌉·μ`.
* For general `δ` with three or more nonzero entries, or two entries at indices `j, j' ≥ 1`:
  **I have no proof of any bound better than 1.** Heuristically the vector of truncated powers
  behaves like independent uniform 128-bit values and the probability is about `2^-128`
  times a small constant; a proof would need an equidistribution statement for
  `(x^j mod p) mod 2^128` jointly in `j`, and the standard exponential-sum estimates give an
  error term of order `√p·log^k p ≈ 2^127·polylog`, the same order as the main term
  `p/2^128 ≈ 2^127`, i.e. they do not suffice. I did not find a reference that analyses this
  construction. (The Rust doc comment on `truncate` itself warns that "128 bits may not be
  enough entropy depending on the application", `utils/arithmetic.rs:242-245`, and gives a
  `2^64` collision attack as its example.)

Consequences for the spec, in order of preference:

1. **Carry `β_k` in the bound as a defined number**, `truncBatchErr` (§7.3). The theorem is
   then unconditional and true; its bound is explicit *as a formula* but one of its terms is a
   constant of the field nobody has computed. Do **not** introduce a hypothesis
   `truncBatchErr … ≤ ε`: if it were false the theorem would be vacuous, and nothing in the
   development could detect that.
2. State the clean corollary for `truncatedChallenges = false` (all four terms Schwartz–Zippel).
3. Record as an open item, outside the Lean development, the number-theoretic claim
   "`β_k ≤ c·k/2^128`", and flag to the owners of the Rust code that using *powers of the
   truncated challenge* (`T(x)^j`) instead of *truncated powers* (`T(x^j)`) would make the term
   a Schwartz–Zippel term `(k − 1)·μ_T`, at the cost of full-width scalars. (Only a remark:
   the deployed verifier is what it is, and `x3` already is of that provable kind.)

This is the one place in the multi-open where the "concrete error bound" of decision 2 cannot
be fully numeric for the deployed feature set.

### 3.7 What the proof does not cover

* Fiat–Shamir: that the challenges are oracle answers on the right prefixes, the
  state-restoration loss `q`, collisions in the challenge chain (§5.13), non-uniform sampling
  (`μ`). Interface: the `Bad` sets.
* Byte decoding: that an accepted byte string decodes to the messages for which the adversary
  supplied representations (§8.2).
* The oblivious-sampling gap (§2.5).
* Zero knowledge and prover-side completeness (out of scope by decision 3).

---

## 7. Proposed Lean 4 statements

**Not compiled** (no build was allowed). Names of existing declarations are exact (read from
the sources); new names, binder details, coercions and the `Pr{…}[…]` forms are a design, and
will need adjustment at the first `lake build`. Every `sorry` below marks a proof (or a small
definition) to be written; none is meant to be used by another theorem before it is closed.
For the compiled skeleton, either state each as `def …Statement : Prop` or keep the `sorry`s
behind the same axiom gate as the rest of `formal/`. `…` in a binder list abbreviates the
obvious parameters. Suggested location:
`formal/Midfall/Security/MultiOpen/{Decoded,Algebra,Core,Game}.lean`.

Three layers, deliberately separated:

* **7.1 Decoded** — the verifier's multi-open as a *pure function of decoded data*, and its
  equality with the executable `multiPrepare` (refinement; no security content).
* **7.2–7.3 Core** — a *deterministic* theorem: accept ⇒ all claims true, or a challenge is in
  an explicit bad set, or `τ` is a root of an explicit nonzero polynomial. Plus the measure of
  each bad set. This is the interface the Fiat–Shamir layer consumes.
* **7.4 Game** — the interactive AGM game and the bound with the `PairingDLog` term.
* **7.5** — the completeness direction.

```lean
import Midfall.Reference.Exec.Kzg.MultiOpen
import Midfall.Reference.Theory.Lemmas
import VCVio.CryptoFoundations.HardnessAssumptions.PairingDLog
import VCVio.CryptoFoundations.GroupModel.Typed
import ArkLib.AGM.Basic

namespace Midfall.Security.MultiOpen

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
```

### 7.1 Decoded data, the pure guard, the acceptance predicate

```lean
/-- The four multi-open challenges **as squeezed**. `x3raw` is the value before the
    truncation of `kzg/mod.rs:457`; the verifier uses `Chals.x3`. -/
structure Chals (p : ℕ) where
  x1 : Fr p
  x2 : Fr p
  x3raw : Fr p
  x4 : Fr p

/-- `x3` as the verifier uses it (`MultiOpen.lean:342`). -/
def Chals.x3 (fc : FieldConsts (Fr p)) (feat : Features) (c : Chals p) : Fr p :=
  if feat.truncatedChallenges then truncate fc.numBits c.x3raw else c.x3raw

/-- The prover's multi-open messages after decoding, in proof order:
    `f_com`, then `q_evals_on_x3`, then `π` (§1.2 steps 5, 7, 12). -/
structure Msgs (p : ℕ) (G₁ : Type) where
  fCom : G₁
  qEvals : List (Fr p)
  pi : G₁

/-- **The multi-open guard as a pure function of decoded data.** The same helper calls as
    `phaseA`/`phaseB`/`phaseC` (`MultiOpen.lean:297-379`), with the transcript reads and
    squeezes replaced by the fields of `c` and `m`. Dummy queries are off (`dummyQueries =
    false`, as in the existing statements). A wrong number of `qEvals` cannot arise from the
    executable (it reads exactly one per point set); here it is a rejection. -/
def guard (fc : FieldConsts (Fr p)) (feat : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (c : Chals p) (m : Msgs p G₁) :
    Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ) := do
  let (commitmentMap, pointSets) ←
    constructIntermediateSets (F := Fr p) (C := G₁) (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries
  let (qComs, qEvalSets, pointSets) ←
    MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) feat fc c.x1 commitmentMap pointSets
  unless m.qEvals.length = qEvalSets.size do throw (Fault.error Error.opening)
  let x3 := c.x3 fc feat
  let fEval ← MultiPrepare.fEval pointSets qEvalSets m.qEvals c.x2 x3
  let finalCom ← MultiPrepare.finalCom feat fc qComs m.fCom c.x4
  let v ← MultiPrepare.vCalc feat fc m.qEvals fEval c.x4
  let scaledPi : MSMKZG (Fr p) G₁ :=
    { scalars := #[x3, v], bases := #[m.pi, P.g₁⁻¹], labels := #[.custom "π", .custom "-G"] }
  pure { left := MSMKZG.appendTerm MSMKZG.init 1 m.pi (.custom "π"),
         right := finalCom.addMsm scaledPi }

/-- **Multi-open accepts**, on decoded data: the guard is built without fault *and* the
    pairing check on it passes. Both conjuncts are needed: `guard … = .ok g` alone proves
    nothing about openings (§6). -/
def Accepts (fc : FieldConsts (Fr p)) (feat : Features) (params : ParamsVerifierKZG G₁ G₂)
    (queries : Array (VerifierQuery (Fr p) G₁)) (c : Chals p) (m : Msgs p G₁) : Prop :=
  ∃ g : DualMSM (Fr p) G₁ G₂ Gₜ, guard fc feat queries c m = .ok g ∧ DualMSM.check g params = true

/-- Read the multi-open part of the proof and squeeze its challenges, in the executable's
    order: x1, x2, f_com, x3, the `nSets` evaluations, x4, π. Needs only the *number* of point
    sets, which depends on the queries and on no challenge. -/
def readMultiOpen (g1 : G1Codec G₁) (nSets : Nat) : TranscriptM (Chals p × Msgs p G₁) := do
  let x1 ← tmSqueezeChallenge
  let x2 ← tmSqueezeChallenge
  let fCom ← tmRead (hashableG1 g1)
  let x3raw ← tmSqueezeChallenge
  let qEvals ← (List.range nSets).mapM (fun _ => tmRead hashableFr)
  let x4 ← tmSqueezeChallenge
  let pi ← tmRead (hashableG1 g1)
  pure (⟨x1, x2, x3raw, x4⟩, ⟨fCom, qEvals, pi⟩)

/-- **Refinement.** The executable `multiPrepare` returns `g` exactly when the decoded
    challenges and messages make the pure guard return `g`.

    Reading: nothing in the security argument needs to look at bytes or at the transcript
    state again; it may reason about `guard`.
    Proof: unfold `multiPrepare`, `phaseA`, `phaseB`, `phaseC`; both sides are the same `do`
    block up to commuting pure `Except` steps past transcript steps. The only non-trivial
    point is that a failing `constructIntermediateSets`/`buildQ` (after x1, x2 are squeezed,
    before `f_com` is read) fails both sides. -/
theorem multiPrepare_ok_iff (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (t t' : Transcript)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat false queries).run t = .ok (g, t') ↔
      ∃ (sets : IntermediateSets (Fr p) G₁) (c : Chals p) (m : Msgs p G₁),
        constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries = .ok sets ∧
        (readMultiOpen g1 sets.2.size).run t = .ok ((c, m), t') ∧
        guard fc feat queries c m = .ok g := by
  sorry -- plan item; see docstring

/-- **Guard semantics** (§6, item 1): with honest parameters the pairing check is the
    equation `τ • left = right` in G₁. Uses `P.hNonDeg` (it is false for a degenerate pairing)
    and `PrimeOrderWith`. Bridge to ArkLib's `KZG.verify_opening_equation`. -/
theorem check_iff (τ : Fr p) (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)) = true ↔
      gsmul τ g.left.eval = g.right.eval := by
  sorry
```

### 7.2 Representations, claims, and the residual polynomial

```lean
/-- `f` **explains** `C` over the G1 SRS `[τ^i]₁, i ≤ d`: degree at most `d`, and
    `C = [f(τ)]₁`. Equivalent to ArkLib's `AGM.GroupRepresentation (basis := fun i : Fin (d+1)
    => gsmul (τ ^ (i:ℕ)) P.g₁) C` with `exponents = f.coeff`, and to VCVio's
    `GroupModel.AlgebraicPoint` over the additive basis (bridging lemmas `explains_iff_repr`,
    `explains_iff_algebraicPoint`). The degree bound is the whole content of the AGM here:
    without it the predicate holds for some `f` with any prescribed value at any point. -/
structure Explains (τ : Fr p) (d : ℕ) (C : G₁) (f : (Fr p)[X]) : Prop where
  natDegree_le : f.natDegree ≤ d
  eq : C = gsmul (f.eval τ) P.g₁

/-- The group element a commitment reference denotes. -/
def comValue : CommitmentReference (Fr p) G₁ → G₁
  | .onePiece _ com => com
  | .linear points scalars _ => msmSpecific scalars points

/-- **An explained query list**: one polynomial per query, explaining its commitment, and
    equal for queries that the verifier's grouping identifies (`kzgCommitBeq`: same slot, or
    equal `Linear`). The second clause is how "one message, one representation" is said for
    slots; it is *not* "equal group elements have equal polynomials", which the AGM does not
    give (§5.2). -/
structure ExplainedQueries (τ : Fr p) (d : ℕ) (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Prop where
  explains : ∀ k, Explains τ d (comValue queries[k].commitment) (polys k)
  slotwise : ∀ k k', kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)
      queries[k].commitment queries[k'].commitment = true → polys k = polys k'

/-- All claims are true: every queried value is the evaluation of the explaining polynomial. -/
def ClaimsTrue (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Prop :=
  ∀ k, (polys k).eval queries[k].point = queries[k].eval

/-- From slot-level representations: the PLONK layer has a polynomial per `CommitSlot` and
    per base of the linearisation commitment; this lemma builds `ExplainedQueries` from them
    by linearity (§3.3). Stated here so that the `Linear` case is proved once. -/
theorem explainedQueries_of_slots … : ExplainedQueries τ d queries polys := by sorry

/-- The batching coefficients the verifier uses for a challenge `x` (§1.3). -/
def coeffs (fc : FieldConsts (Fr p)) (feat : Features) (x : Fr p) (k : ℕ) : List (Fr p) :=
  if feat.truncatedChallenges then truncatedPowers fc.numBits x k else powers x k

/-- The mathematical content of the grouping: `m` point sets, and in set `i` the `n i`
    (polynomial, values) pairs opened on it. Produced from `queries`/`polys` by
    `grouped_of_queries` (code lemma 1 of §3.5). -/
structure Grouped (p : ℕ) where
  m : ℕ
  pts : Fin m → Finset (Fr p)
  n : Fin m → ℕ
  poly : (i : Fin m) → Fin (n i) → (Fr p)[X]
  val : (i : Fin m) → Fin (n i) → Fr p → Fr p

namespace Grouped
variable (Γ : Grouped p) (c1 : ℕ → Fr p) (c4 : ℕ → Fr p)

/-- `q_i = Σ_j c1_j • P_{i,j}`. -/
noncomputable def q (i : Fin Γ.m) : (Fr p)[X] := ∑ j, C (c1 j) * Γ.poly i j
/-- `r_i`: the interpolant on `S_i` of the batched values. -/
noncomputable def r (i : Fin Γ.m) : (Fr p)[X] :=
  Lagrange.interpolate (Γ.pts i) id (fun z => ∑ j, c1 j * Γ.val i j z)
/-- `T = ⋃ S_i`. -/
def allPts : Finset (Fr p) := Finset.univ.biUnion Γ.pts
/-- `G = f·Z_T − Σ_i x2^i (q_i − r_i)·Z_{T∖S_i}` (§3.5, E3). -/
noncomputable def G (x2 : Fr p) (f : (Fr p)[X]) : (Fr p)[X] :=
  f * ∏ z ∈ Γ.allPts, (X - C z)
    - ∑ i, C (x2 ^ (i : ℕ)) * (Γ.q c1 i - Γ.r c1 i) * ∏ z ∈ Γ.allPts \ Γ.pts i, (X - C z)
/-- `Fin = Σ_{i<m} c4_i • q_i + c4_m • f`. -/
noncomputable def fin (f : (Fr p)[X]) : (Fr p)[X] :=
  ∑ i : Fin Γ.m, C (c4 i) * Γ.q c1 i + C (c4 Γ.m) * f
/-- `v` as the verifier computes it from the `u_i` (as a function `u : Fin m → Fr p`). -/
noncomputable def v (x2 x3 : Fr p) (u : Fin Γ.m → Fr p) : Fr p :=
  ∑ i : Fin Γ.m, c4 i * u i
    + c4 Γ.m * ∑ i : Fin Γ.m, x2 ^ (i : ℕ) * (u i - (Γ.r c1 i).eval x3) / ∏ z ∈ Γ.pts i, (x3 - z)
/-- **The residual** `A = Fin − v − (X − x3)·w` (§3.4). `deg A ≤ d + 1`. -/
noncomputable def residual (x2 x3 : Fr p) (u : Fin Γ.m → Fr p) (f w : (Fr p)[X]) : (Fr p)[X] :=
  Γ.fin c1 c4 f - C (Γ.v c1 c4 x2 x3 u) - (X - C x3) * w
end Grouped
```

### 7.3 The deterministic core, the bad sets, and their measure

```lean
/-- Challenges on which a batching with the verifier's coefficients fails to detect the
    nonzero vector `δ`: the common shape of E2 and E5. -/
def BadBatch (fc : FieldConsts (Fr p)) (feat : Features) (δ : List (Fr p)) : Set (Fr p) :=
  {x | (∃ a ∈ δ, a ≠ 0) ∧ (List.zipWith (· * ·) (coeffs fc feat x δ.length) δ).sum = 0}

/-- **The truncated batching error** `β_k` of §3.1: the largest probability, over a nonzero
    `δ` of length `k`, that the verifier's coefficients for a sampled challenge are orthogonal
    to `δ`. With `truncatedChallenges = false` it is at most `(k − 1)·μ` (`batchErr_le_of_plain`).
    With truncation it is a constant of `(p, numBits, k, sample)` for which no closed bound is
    proved (§3.6). It appears in the theorems as this term, never as a hypothesis. -/
noncomputable def batchErr (sample : ProbComp (Fr p)) (fc : FieldConsts (Fr p)) (feat : Features)
    (k : ℕ) : ENNReal :=
  ⨆ δ : {δ : List (Fr p) // δ.length = k},
    Pr{let x ← sample}[x ∈ BadBatch fc feat δ.1]

/-- Schwartz–Zippel, one variable, for a sampler with max point probability `μ`. -/
theorem batchErr_le_of_plain (sample : ProbComp (Fr p)) (μ : ENNReal)
    (hμ : ∀ a, Pr{let x ← sample}[x = a] ≤ μ) (fc : FieldConsts (Fr p)) (feat : Features)
    (hfeat : feat.truncatedChallenges = false) (k : ℕ) :
    batchErr sample fc feat k ≤ (k - 1 : ℕ) * μ := by sorry

/-- What is proved with truncation: the two-term case only. -/
theorem batchErr_two_le (sample : ProbComp (Fr p)) (μT : ENNReal) (fc : FieldConsts (Fr p))
    (feat : Features)
    (hμT : ∀ a, Pr{let x ← sample}[truncate fc.numBits x = a] ≤ μT) :
    batchErr sample fc feat 2 ≤ μT := by sorry

/-- The bad sets of §3.5, each a function of the data fixed before its challenge only.
    (`Bad1` and `Bad4` are `BadBatch` of the first-witness vectors `d` and `δ`; `Bad2` is the
    root set of `Σ_i X^i e_i`; `Bad3` is the root set of `G`. Definitions as in §3.5.) -/
def Bad1 (fc) (feat) (Γ : Grouped p) : Set (Fr p) := sorry
def Bad2 (Γ : Grouped p) (c1 : ℕ → Fr p) : Set (Fr p) := sorry
def Bad3 (Γ : Grouped p) (c1 : ℕ → Fr p) (x2 : Fr p) (f : (Fr p)[X]) : Set (Fr p) :=
  {x3 | Γ.G c1 x2 f ≠ 0 ∧ (Γ.G c1 x2 f).eval x3 = 0}
def Bad4 (fc) (feat) (Γ : Grouped p) (c1 : ℕ → Fr p) (x2 x3 : Fr p) (f : (Fr p)[X])
    (u : Fin Γ.m → Fr p) : Set (Fr p) := sorry

/-- **Multi-open soundness, deterministic core.**

    Reading: fix the trapdoor `τ`, honest parameters, a query list explained by polynomials of
    degree `≤ d`, and prover messages `f_com`, `π` explained by `f`, `w`. If the multi-open
    accepts, then either every queried value is the true evaluation of its polynomial, or one
    of the four challenges fell into the bad set determined by what was fixed before it, or
    `τ` is a root of the explicit nonzero polynomial `residual` (of degree `≤ d + 1`).

    Non-vacuity: for honest messages (`7.5`) the first disjunct holds and all others fail; the
    bad sets are empty unless the prior state is doomed; the last disjunct is the only place
    `τ` is constrained. There is no hypothesis on the challenges and none on the adversary.

    Proof: `multiPrepare`-free. (1) `grouped_of_queries` turns `guard` into the `Grouped`
    formulas (code lemmas 1-5 of §3.5). (2) `check_iff` + `Explains` give
    `(residual …).eval τ = 0` (§3.4, A0). (3) If `residual = 0`, evaluate at `x3` and run the
    contrapositive chain E2, E3, E4, E5 of §3.5; each step is `by_contra` plus the definition
    of the bad set. `x3 ∉ allPts` comes from `fEval` not panicking. -/
theorem accepts_imp (τ : Fr p) (d : ℕ) (fc : FieldConsts (Fr p)) (feat : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ d queries polys)
    (c : Chals p) (m : Msgs p G₁) (f w : (Fr p)[X])
    (hf : Explains τ d m.fCom f) (hw : Explains τ d m.pi w)
    (hacc : Accepts fc feat (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)) queries c m) :
    ∃ (Γ : Grouped p) (u : Fin Γ.m → Fr p), IsGroupingOf Γ queries polys ∧ IsEvalsOf u m.qEvals ∧
      let c1 := fun j => (coeffs fc feat c.x1 (j + 1)).getD j 0
      let c4 := fun i => (coeffs fc feat c.x4 (i + 1)).getD i 0
      ( ClaimsTrue queries polys
        ∨ c.x1 ∈ Bad1 fc feat Γ
        ∨ c.x2 ∈ Bad2 Γ c1
        ∨ c.x3 fc feat ∈ Bad3 Γ c1 c.x2 f
        ∨ c.x4 ∈ Bad4 fc feat Γ c1 c.x2 (c.x3 fc feat) f u
        ∨ (Γ.residual c1 c4 c.x2 (c.x3 fc feat) u f w ≠ 0
            ∧ (Γ.residual c1 c4 c.x2 (c.x3 fc feat) u f w).eval τ = 0) ) := by
  sorry

/-- Measures. `N` = the largest `Γ.n i`. Each is uniform in the data it depends on, which is
    what a round-by-round / state-restoration argument needs. -/
theorem bad1_le … : Pr{let x ← sample}[x ∈ Bad1 fc feat Γ] ≤ batchErr sample fc feat N := by sorry
theorem bad2_le … : Pr{let x ← sample}[x ∈ Bad2 Γ c1] ≤ (Γ.m - 1 : ℕ) * μ := by sorry
theorem bad3_ncard_le … (hf : f.natDegree ≤ d) (hΓ : ∀ i j, (Γ.poly i j).natDegree ≤ d) :
    (Bad3 Γ c1 x2 f).ncard ≤ d + Γ.allPts.card := by sorry
theorem bad4_le … : Pr{let x ← sample}[x ∈ Bad4 fc feat Γ c1 x2 x3 f u]
    ≤ batchErr sample fc feat (Γ.m + 1) := by sorry
```

(`IsGroupingOf`, `IsEvalsOf` are the two bookkeeping predicates that tie `Γ`, `u` to the
arrays; an alternative that avoids the existential is to *define* `Γ` as a function of
`queries`, `polys`. I would decide this at the prototype stage; the existential form is
easier to prove and equally usable, provided `IsGroupingOf` pins `ClaimsTrue` to `Γ.poly`,
`Γ.val`, which it must, or the theorem is vacuous through a degenerate `Γ`.)

### 7.4 The AGM game and `multiopen_sound`

**What an algebraic adversary is, exactly.** A prover that outputs *coefficient vectors over
the G1 SRS* instead of group elements; the game computes the group elements. This is the
"typed" form of the Fuchsbauer–Kiltz–Loss algebraic adversary (VCVio
`GroupModel.AlgebraicPoint.ofCoeffs`, `Typed.lean:46`; equivalent to outputting an element
together with a valid explanation, `explainedEquivTyped`). It receives both SRS legs. It may be
randomised and stateful. It is *not* required to be efficient (VCVio has no cost model in
this interface); the hardness term carries that.

```lean
/-- Coefficients over the G1 SRS of size `d + 1`: an algebraic G1 output. -/
abbrev Coeffs (p d : ℕ) := Fin (d + 1) → Fr p

/-- The group element of a coefficient vector: `Σ_i a_i • srs_i` (ArkLib `KZG.commit`). -/
def commitCoeffs (srs : Fin (d + 1) → G₁) (a : Coeffs p d) : G₁ :=
  ∏ i, gsmul (a i) (srs i)

/-- An **algebraic multi-open prover**, interactive form. Stage 0 outputs the statement: the
    query list with every commitment given by coefficients (so `VerifierQuery (Fr p)
    (Coeffs p d)`); the later stages answer the challenges. `St` is its private state. -/
structure AlgProver (p d : ℕ) (G₁ G₂ St : Type) where
  stmt : (Fin (d + 1) → G₁) → (Fin 2 → G₂) →
           ProbComp (Array (VerifierQuery (Fr p) (Coeffs p d)) × St)
  fCom : St → Fr p → Fr p → ProbComp (Coeffs p d × St)      -- after x1, x2
  qEvals : St → Fr p → ProbComp (List (Fr p) × St)           -- after x3raw
  pi : St → Fr p → ProbComp (Coeffs p d)                     -- after x4

/-- **The multi-open soundness game.** Samples `τ`, runs the prover against freshly sampled
    challenges, and returns `true` when the verifier accepts although a claim is false.
    `SlotConsistent qs` says equal slots carry equal coefficient vectors (a statement the
    real query builder can produce; without it the adversary would be describing a query list
    that is not a query list). `sample` is the challenge sampler (uniform, or the Keccak
    digest reduced mod `p`). -/
noncomputable def game (fc : FieldConsts (Fr p)) (feat : Features) (sample : ProbComp (Fr p))
    {St : Type} (A : AlgProver p d G₁ G₂ St) : ProbComp Bool := do
  let τ ← $ᵗ (Fr p)
  let srs₁ : Fin (d + 1) → G₁ := fun i => gsmul (τ ^ (i : ℕ)) P.g₁
  let (qs, st) ← A.stmt srs₁ ![P.g₂, gsmul τ P.g₂]
  let x1 ← sample; let x2 ← sample
  let (fC, st) ← A.fCom st x1 x2
  let x3raw ← sample
  let (us, st) ← A.qEvals st x3raw
  let x4 ← sample
  let wC ← A.pi st x4
  let queries := qs.map (VerifierQuery.mapCom (commitCoeffs srs₁))
  let msgs : Msgs p G₁ := ⟨commitCoeffs srs₁ fC, us, commitCoeffs srs₁ wC⟩
  return decide (Accepts (Gₜ := Gₜ) fc feat (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂))
                    queries ⟨x1, x2, x3raw, x4⟩ msgs
                 ∧ SlotConsistent qs ∧ ¬ ClaimsTrueCoeffs qs)

/-- The reduction of §3.4: plays `game` with the challenger's powers as the SRS, computes the
    residual polynomial from the coefficients it was given, and returns its root that matches
    the second SRS element. Never uses the pairing. -/
noncomputable def reduction (fc : FieldConsts (Fr p)) (feat : Features)
    (sample : ProbComp (Fr p)) {St : Type} (A : AlgProver p d G₁ G₂ St) :
    PairingDLog.Adversary (Fr p) (Additive G₁) (Additive G₂) d 1 := sorry

/-- **Multi-open soundness in the algebraic group model.**

    Reading: an algebraic prover makes the multi-open accept a false claim with probability at
    most the four batching/evaluation errors plus the probability that the explicit reduction
    solves `(d, 1)`-DLOG. The DLOG term appears **once, with coefficient 1**, and comes from
    the single pairing check; `d + 1` is the number of G1 SRS elements, the only degree bound
    in the system. `μ`/`μT` bound the point probabilities of the sampler and of its
    truncation; `m`, `N`, `t` bound the number of point sets, the number of commitments per
    set and the number of distinct points of the statements the prover may output (for the
    Reference verifier these come from `OpeningFits`: 8, 65, 28).

    There is no hardness *hypothesis*: the statement is a reduction inequality, in the style
    of ArkLib's `binding_reduces_to_tSdh`, because a hardness assumption over all adversaries
    is false (`Groups.not_tSdhAssumption_univ`).

    Proof: `accepts_imp` on every outcome of the game (the coefficients are the `Explains`
    witnesses; `SlotConsistent` gives `slotwise`), union bound over its five failure
    disjuncts; the four statistical ones by `bad1_le … bad4_le` conditioned on the prefix
    (each bad set is determined before its challenge is sampled); the last one is the event
    in which `reduction` wins, by coupling `game` with `PairingDLog.experiment`. -/
theorem multiopen_sound (fc : FieldConsts (Fr p)) (feat : Features)
    (sample : ProbComp (Fr p)) (μ μT : ENNReal)
    (hμ : ∀ a, Pr{let x ← sample}[x = a] ≤ μ)
    (hμT : ∀ a, Pr{let x ← sample}[truncate fc.numBits x = a] ≤ μT)
    {St : Type} (A : AlgProver p d G₁ G₂ St) (m N t : ℕ)
    (hshape : ShapeBound A m N t) :
    Pr{let b ← game (Gₜ := Gₜ) fc feat sample A}[b = true] ≤
        batchErr sample fc feat N                                   -- x1
      + (m - 1 : ℕ) * μ                                             -- x2
      + (d + t : ℕ) * (if feat.truncatedChallenges then μT else μ)   -- x3
      + batchErr sample fc feat (m + 1)                             -- x4
      + Pr{let b ← PairingDLog.experiment (F := Fr p)
              (Additive.ofMul P.g₁) (Additive.ofMul P.g₂) (reduction (Gₜ := Gₜ) fc feat sample A)}[b = true] := by
  sorry
```

Notes.

* `VerifierQuery.mapCom`, `SlotConsistent`, `ClaimsTrueCoeffs`, `ShapeBound` are small
  definitions to write (`mapCom` maps the commitment type of a query, including inside
  `linear`; `ShapeBound` bounds the shape of every statement in the support of `A.stmt`).
* The game samples `τ` uniformly from all of `F`, as `PairingDLog.experiment` does, so no
  `1/p` correction is needed (ArkLib's KZG keygen samples `τ ≠ 0`; if the top-level theorem
  uses ArkLib's keygen, add `1/p`).
* **Fiat–Shamir form.** The NI theorem should not be derived from `multiopen_sound` but from
  `accepts_imp` + the four measure lemmas, inside the state-restoration argument of the
  Fiat–Shamir layer, with the adversary a VCVio `GroupModel.Interaction.Adversary` whose
  random-oracle queries carry explanations (§8.2). `multiopen_sound` is the sanity theorem
  that the pieces compose and the place where the reduction is first built; the same
  `reduction` (wrapped around the oracle simulation) serves the NI theorem. I recommend
  prototyping `multiopen_sound` first: it exercises every definition without the ROM.
* **Accumulator.** Replace `Accepts` by "`guard = .ok g` and `GuardHolds τ g`" with
  `GuardHolds τ g := gsmul τ g.left.eval = g.right.eval`; `accepts_imp` goes through unchanged
  (its proof uses the check only through `check_iff`). This is the form the IVC theorem needs:
  the inner proof's guard is not checked by a pairing but folded.

### 7.5 The completeness direction (verifier-side)

```lean
/-- The honest multi-open messages for true claims, as a function of the challenges.
    Specification-level: defined with `τ`; no prover is modelled. -/
noncomputable def honestMsgs (τ : Fr p) (Γ : Grouped p) (c1 c4 : ℕ → Fr p) (x2 x3 : Fr p) :
    Msgs p G₁ :=
  let f := ∑ i, C (x2 ^ (i : ℕ)) * ((Γ.q c1 i - Γ.r c1 i) /ₘ ∏ z ∈ Γ.pts i, (X - C z))
  let u := fun i => (Γ.q c1 i).eval x3
  { fCom := gsmul (f.eval τ) P.g₁
    qEvals := List.ofFn u
    pi := gsmul (((Γ.fin c1 c4 f - C (Γ.v c1 c4 x2 x3 u)) /ₘ (X - C x3)).eval τ) P.g₁ }

/-- **Multi-open completeness.** If the query list is well formed (the grouping succeeds: no
    column opened twice at one point; `Linear` vectors of equal length), every claim is true,
    and `x3` is not one of the evaluation points, then the honest messages are accepted, and
    they are explained by polynomials of degree `≤ d` (so they lie in the space
    `multiopen_sound` quantifies over: the soundness statement is not about an empty class).

    The two hypotheses that are not about truth are exactly the two ways a correct proof can
    fail to verify: a duplicated query (rejection, §5.1) and `x3 ∈ T` (panic, §5.8).

    Proof: the code lemmas of §3.5 reduce `guard` to the `Grouped` formulas; true claims give
    `Z_i ∣ q_i − r_i` (interpolation on distinct points), so `f` is a polynomial with
    `f·Z_i`-identities, `f(x3) = f_eval`, `Fin(x3) = v`, `(X − x3) ∣ Fin − v`, and
    `residual = 0`; conclude with `check_iff`. -/
theorem multiopen_complete (τ : Fr p) (d : ℕ) (fc : FieldConsts (Fr p)) (feat : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ d queries polys)
    (hwf : WfQueries queries) (hclaims : ClaimsTrue queries polys)
    (c : Chals p) (hx3 : ∀ k, queries[k].point ≠ c.x3 fc feat) :
    ∃ (m : Msgs p G₁) (f w : (Fr p)[X]),
      Explains τ d m.fCom f ∧ Explains τ d m.pi w ∧
      Accepts (Gₜ := Gₜ) fc feat (ParamsVerifierKZG.ofParams P.g₂ (gsmul τ P.g₂)) queries c m := by
  sorry

end Midfall.Security.MultiOpen
```

### 7.6 Checks against vacuity (for the review pass)

| Statement | How it could be vacuous or false | Guard |
|---|---|---|
| `accepts_imp` | `Explains` without a degree bound; `polys` unrelated to the claims; `Γ` existential not pinned; `params` arbitrary | degree in `Explains`; `ExplainedQueries.explains`; `IsGroupingOf` must determine `ClaimsTrue`; `params` is `ofParams … (gsmul τ g₂)` in the statement |
| `accepts_imp` | a disjunct that is always true | each bad set is conditioned on the doomed state; `multiopen_complete` exhibits inputs where only the first disjunct holds — add it as a test lemma `accepts_imp_tight` |
| `multiopen_sound` | bound `≥ 1` | with `truncatedChallenges = false` instantiate numerically for BLS12-381 (`d = 2^26`, `m = 8`, `N = 65`, `t = 28`) and state the corollary with numbers; with truncation the bound contains `batchErr`, say so in the docstring |
| `multiopen_sound` | adversary class empty or game unwinnable for trivial reasons | `multiopen_complete` (honest prover inhabits the class; game returns `false` on it for the right reason); a toy instance over `p = 17` with `G₁ = G₂ = Gₜ = Multiplicative (ZMod 17)` and `e = mul`, where an explicit cheating prover wins with probability exactly the predicted bad-set measure (executable KAT, like the existing `fc1009` ones) |
| `check_iff` | proved without `hNonDeg` | it is false for the zero pairing; a `#guard_msgs`/axiom check that the proof term mentions `hNonDeg`, or a counter-model lemma |
| any use of a hardness assumption | `∀ adversary` assumption is false (`not_tSdhAssumption_univ`) | state reductions only; a corollary may take `Adv` and `reduction A ∈ Adv` as ArkLib's `binding` does |
| `batchErr` hypothesis | adding `h : batchErr … ≤ ε` makes everything vacuous if false | never as a hypothesis (§3.6) |

---

## 9. What I could not verify, in one place

1. The **text of GWC19 and BDFG20** (definitions, lemma/theorem numbers, exact wording):
   `eprint.iacr.org` returned HTTP 403 for every URL tried; §2.3–§2.4 are from memory. BFL20
   likewise. Someone with access must check them before the spec cites them.
2. The halo2 book pages were read through a summarising fetch tool; the formulas of §2.1–§2.2
   are as relayed, not copied from the raw file.
3. **`β_k` for `k ≥ 3`** (truncated powers): no bound proved or found (§3.6).
4. "Sorry-free" for ArkLib/VCVio means: no `sorry` token in the files named, and the upstream
   axiom baselines list none. `#print axioms` was not run.
5. None of the Lean in §7 was compiled. Instance resolution for `∏` over `G₁` relies on
   ArkLib's `instance : CommGroup G := IsCyclic.commGroup` (`Data/GroupTheory/PrimeOrder.lean:35`),
   as `KZG.commit` does; the exact form of `Pr{…}[…]` for a `Set` membership predicate, and the
   `SampleableType (ZMod p)` instance `PairingDLog.experiment` needs, were not checked.
6. I did not read `Reference/Exec/Accumulator.lean` beyond locating `KzgAcc`, `KzgAcc.check`
   (`:751`), `accumulate` (`:810`); §6's remarks on the accumulator rest on
   `AccumulatorVerdict.lean:250, :325-345, :889` only.
7. Whether the Fiat–Shamir layer's absorption order really fixes the whole multi-open
   statement before `x1` (all commitments, all claimed evaluations, the key) is asserted from
   the order of reads in `plonk/verifier.rs` as I read it; it belongs to the transcript/PLONK
   reports and should be cross-checked there.


