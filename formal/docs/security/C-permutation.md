# C. The permutation argument (crude skeleton)

Status: crude skeleton, written on 2026-12-24 under a 20-minute deadline; proofs filled in on
2026-12-27 (wave 1, phases 1, 2 and part of 4; wave 1b, statement change C8). The statements below
are copied from the compiled files in `formal/security/MidfallSecurity/Piop/Permutation/`. Every
declaration of §3 is proved, with no `sorry` in its closure. `expressions_eq_eval` (`Bridge.lean`)
was false in one corner case (§8); it now carries the hypothesis `hb : b + 1 ≤ n` of C8. The source is
[research/02-permutation.md](research/02-permutation.md) (R/02), cross-checked against R/10 §1.4 and §2.3.

Files:

| File | Content |
|---|---|
| `Local.lean` | imports Core's `AtMost` (`Core/Count.lean`; the local stand-in and its `mono` were deleted in phase 1, W1.C) and keeps two counting helpers, **[proved]** |
| `ArkLibAudit.lean` | `#print axioms` on the ArkLib lemmas `PermutationFingerprint.*`, `AffineFactorBadChallenge.*`, `CyclicProduct.*`: standard axioms only (earlier agent) |
| `Cells.lean` | cells, labels, `LabelsOk`, copy constraints |
| `Rows.lean` | (H1)-(H4) on rows, telescoping, (★), the zero-end example, completeness on the rows |
| `Count.lean` | bad `β`, bad `γ`, their counts, soundness on the rows, joint count, `PermutationOk` |
| `Polys.lean` | (P1)-(P4) as polynomials, Bridge 1, soundness on polynomials |
| `Bridge.lean` | Bridge 2, against the real `Permutation.expressions` |

## 1. What the verifier computes

`Midfall.Halo2.Permutation.expressions` (`Midfall/Reference/Exec/Permutation.lean:375-422`, Rust
`proofs/src/plonk/permutation.rs:187-282`) returns, for `K = ⌈m/ℓ⌉` sets with `ℓ = csDegree − 2`:
`l0·(1 − z_0(x))`, `lLast·(z_{K−1}(x)² − z_{K−1}(x))`, the links `(z_a(x) − z_{a−1}(ω^u x))·l0`, and
per set `(z_a(ωx)·∏(ce_j + β·se_j + γ) − z_a(x)·∏(ce_j + β·x·δ^j + γ))·(1 − (lLast + lBlind))`.
The challenges `β`, `γ` are squeezed back to back after the lookup multiplicities
(`Exec/Verifier.lean:238-239`). This is the classical grand product of halo2; LogUp is the lookup
argument only (R/02 §7).

## 2. The relation

`CopySatisfied E v`: every listed pair of cells (column position, usable row `< u`) carries the
same value. Rows `≥ u` and columns outside the permutation are not constrained.

## 3. Statements [compiled]

```lean
structure LabelsOk (n m u : ℕ) (ω δ : F) : Prop where
  omega : IsPrimitiveRoot ω n
  rows : u ≤ n
  delta_ne_zero : δ ≠ 0
  cosets : ∀ i, 0 < i → i < m → δ ^ (i * n) ≠ 1
theorem cellLabel_injective (h : LabelsOk n m u ω δ) :
    Function.Injective (cellLabel δ ω : Cell m u → F)
theorem LabelsOk.of_coprime (hω : IsPrimitiveRoot ω n) (hu : u ≤ n) (hδ : δ ≠ 0)
    (hco : Nat.Coprime (orderOf δ) n) (hm : m ≤ orderOf δ) : LabelsOk n m u ω δ
def CopySatisfied (E : List (U × U)) (v : U → V) : Prop := ∀ e ∈ E, v e.1 = v e.2
def Joins (τ : Equiv.Perm U) (E : List (U × U)) : Prop := ∀ e ∈ E, τ.SameCycle e.1 e.2
def JoinsOnly (τ : Equiv.Perm U) (E : List (U × U)) : Prop :=
  ∀ c, Relation.EqvGen (fun a b => (a, b) ∈ E) c (τ c)
theorem copySatisfied_of_invariant (hτ : Joins τ E) (hv : v ∘ τ = v) : CopySatisfied E v
    -- [proved] from apply_eq_of_sameCycle
theorem invariant_of_copySatisfied (hτ : JoinsOnly τ E) (h : CopySatisfied E v) : v ∘ τ = v

structure RowIdentities (ℓ m u K : ℕ) (v sg lab : Fin m → ℕ → F) (β γ : F) (Z : ℕ → ℕ → F) where
  start : 0 < K → Z 0 0 = 1
  last  : 0 < K → Z (K - 1) u * Z (K - 1) u = Z (K - 1) u
  link  : ∀ a, 0 < a → a < K → Z a 0 = Z (a - 1) u
  step  : ∀ a, a < K → ∀ r, r < u → Z a (r + 1) * ∏ j ∈ chunk ℓ m a, (v j r + β * sg j r + γ) =
            Z a r * ∏ j ∈ chunk ℓ m a, (v j r + β * lab j r + γ)
theorem RowIdentities.telescope (hK : m ≤ K * ℓ) (hK0 : 0 < K) (h : RowIdentities …) :
    Z (K - 1) u * sideProd u v sg β γ = sideProd u v lab β γ
theorem RowIdentities.zero_or_eq (hK : m ≤ K * ℓ) (h : RowIdentities …) :
    sideProd u v lab β γ = 0 ∨ sideProd u v sg β γ = sideProd u v lab β γ
theorem rowIdentities_of_zero_first_row (hu : 0 < u) (j₀ : Fin m) (hj : j₀ ∈ chunk ℓ m 0)
    (h0 : v j₀ 0 + β * lab j₀ 0 + γ = 0) :
    RowIdentities ℓ m u K v sg lab β γ (fun a t => if a = 0 ∧ t = 0 then 1 else 0)
theorem exists_rowIdentities (τ) (sg) (hsg : ∀ c, sg c.1 c.2 = cellLabel δ ω (τ c))
    (hK : m ≤ K * ℓ) (hv : v ∘ τ = v) (hgood : ∀ j, ∀ r < u, v j r + β * sg j r + γ ≠ 0) :
    ∃ Z, RowIdentities ℓ m u K v sg (labelFn δ ω) β γ Z ∧ (0 < K → Z (K - 1) u = 1)

def badBeta E v ι τ : Set F := {β | ¬ CopySatisfied E v ∧ permPoly v ι τ β = idPoly v ι β}
def badGamma E v ι τ β : Set F := {γ | ¬ CopySatisfied E v ∧ permPoly v ι τ β ≠ idPoly v ι β ∧
    (∏ c, (v c + β * ι c + γ) = 0 ∨ ∏ c, (v c + β * ι (τ c) + γ) = ∏ c, (v c + β * ι c + γ))}
theorem atMost_badBeta (E) (v) (hι : Function.Injective ι) (hτ : Joins τ E) :
    AtMost (badBeta E v ι τ) (Fintype.card U - 1)
theorem atMost_badGamma (E v ι τ β) : AtMost (badGamma E v ι τ β) (2 * Fintype.card U - 1)
theorem perm_sound_rows (hK : m ≤ K * ℓ) (τ) (E) (v sg)
    (hsg : ∀ c : Cell m u, sg c.1 c.2 = cellLabel δ ω (τ c))
    (h : RowIdentities ℓ m u K v sg (labelFn δ ω) β γ Z) :
    CopySatisfied E (fun c => v c.1 c.2) ∨ β ∈ badBeta E … τ ∨ γ ∈ badGamma E … τ β
theorem card_bad_pairs_le (hv : v ∘ τ ≠ v) (S : Finset F) :
    #{p ∈ S ×ˢ S | ∏ (v c + p.1 ι c + p.2) = 0 ∨ ∏ (v c + p.1 ι (τ c) + p.2) = ∏ (…)}
      ≤ (2 * Fintype.card U - 1) * #S
structure PermutationOk n ω δ τ E sg : Prop  -- labels, sigma, joins; with an `example`

theorem vanishes_iff_rowIdentities (hω : IsPrimitiveRoot ω n) (hb : b + 1 < n) (P) :
    (∀ q ∈ permIdentities ω δ n b ℓ K β γ P, VanishesOnDomain ω n q) ↔ RowIdentities …
theorem perm_sound_polys … -- [proved] by composition of the two above (closure: no sorry)
theorem expressions_eq_eval … (h0 : 0 < deg - 2) (hb : b + 1 ≤ n) … :   -- Bridge.lean, C8
    Permutation.expressions cs deg sets ⟨sigmaEvals⟩ adviceEvals fixedEvals instanceEvals
        l0 lLast lBlind beta gamma x δ =
      .ok ((permIdentities ω δ n b (deg - 2) K beta gamma P).map (·.eval x)).toArray
```

## 4-5. Proofs in prose and in Lean, with the error terms

`N = m·u` (cells). Every error is a count of bad challenge values, fixed before that challenge.

| Theorem | Sketch (lemmas by exact name) | Error |
|---|---|---|
| `cellLabel_injective` | cancel `δ^min` (`mul_left_cancel₀`), raise to `n` (`IsPrimitiveRoot.pow_eq_one`, `mul_pow`, `← pow_mul`), `cosets` forces equal columns, `IsPrimitiveRoot.pow_inj` equal rows | none |
| `LabelsOk.of_coprime` | `orderOf_dvd_of_pow_eq_one`, `Nat.Coprime.dvd_of_dvd_mul_right`, `Nat.le_of_dvd` | none |
| `apply_eq_of_sameCycle` | `SameCycle` is `∃ i : ℤ, (τ^i) c = c'`; `Int.induction_on`, `zpow_add_one`, `zpow_sub_one` | none |
| `invariant_of_copySatisfied` | induction on `Relation.EqvGen`; `funext` | none |
| `prefix_invariant'` | `Nat.le_induction`, `Finset.prod_range_succ`; ArkLib's `CyclicProduct.prefix_invariant` with any start value | none |
| `telescope` | per set `prefix_invariant'`; chain with `start`, `link`; regroup cells: `Finset.prod_fiberwise_of_maps_to` (`Nat.div_lt_of_lt_mul`), `Finset.prod_comm` | none |
| `zero_or_eq` | `K = 0` gives `m = 0`, both products 1; else `e·e = e` gives `e ∈ {0,1}`; `telescope` | none |
| `atMost_badBeta` | pick `t` with `v (τ⁻¹ t) ≠ v t`; at `γ₀ = −(v t + β ι t)` the identity side vanishes, so a permuted factor `v c − v t + β(ι(τ c) − ι t)` does; one root for `c ≠ τ⁻¹ t` (`ι` injective), none for `c = τ⁻¹ t`; `AtMost.biUnion` over `univ.erase` | `N − 1` |
| `atMost_badGamma` | `idPoly` monic of degree `N` (`Polynomial.monic_prod_of_monic`, `natDegree_prod_of_monic`): `N` roots (`Polynomial.card_roots'`); `permPoly − idPoly ≠ 0` of degree `< N` (`Polynomial.degree_sub_lt`): `N − 1` roots; `AtMost.union` | `2N − 1` |
| `perm_sound_rows` | `zero_or_eq`; `sideProd` as a product over cells (`Fintype.prod_prod_type`, `Fin.prod_univ_eq_prod_range`), `hsg`; case on `permPoly = idPoly` | the two above |
| `card_bad_pairs_le` | `B·(B − A) ≠ 0`: `PermutationFingerprint.polynomial_ne_zero`, `B` monic in `γ`; total degree `≤ N + (N−1)`: `PermutationFingerprint.totalDegree_polynomial_le`; `MvPolynomial.schwartz_zippel_totalDegree` bridged as `card_filter_eval₂_eq_zero_le_of_totalDegree_le` of the counting prototype | `(2N − 1)·#S` |
| `vanishes_iff_rowIdentities` | evaluate at `ω^r`: `Lagrange.eval_basis_self`, `Lagrange.eval_basis_of_ne`, `IsPrimitiveRoot.injOn_pow`; `Polynomial.eval_comp`; `ω⁻¹^(b+1) = ω^u` | none |
| `expressions_eq_eval` | `Midfall.Proofs.Algebra.Stages.perm_expressions` (`Quotient/PermRef.lean:158`), unfold `permBoundary`, `permLinks`, `PermArg.setVal`, `eval_*`, `ring`; the columns of a set as a window of `List.finRange` (`prod_take_drop_finRange`, `List.prod_toFinset`); `u + 1 = n − b` by `hb` | none |
| `exists_rowIdentities` | recursion `Z a (t+1) = Z a t·N/Q` (`CyclicProduct.ratioPrefix`), `div_mul_cancel₀`; end `B/A = 1` by `PermutationFingerprint.products_eq_of_invariant` | none |

**The constant, settled.** Joint over `(β, γ) ∈ S × S`: `(2·m·u − 1)·|S|` (R/02; R/10's `2·W·u`
is the same argument without the one-degree drop of `B − A`). Two-stage, as the hash chain derives
the challenges: `m·u − 1` bad `β`, then `2·m·u − 1` bad `γ` for a good `β` (sharper, not stated:
`2·m·u − 2`, the `γ^(N−1)` coefficients of the two sides agree). The two-stage sum `3N − 2` is larger
than the joint `2N − 1`; T4 picks whichever its game uses. The factor 2 is real: see §7.

## 6. What the statements need, and why

| Hypothesis | Why (counterexample when dropped) |
|---|---|
| `LabelsOk.cosets`, `delta_ne_zero` | `δ = 1`, `m = 2`: cells `(0,r)`, `(1,r)` share a label and a swap of their values passes |
| `LabelsOk.omega`, `rows` | `ω = 1`: all rows share a label |
| `hsg` (sigma = permuted labels, from `KeyOf`) | sigma = identity labels: `A = B` for every table |
| `Joins τ E` | `τ = 1`: `v ∘ τ = v` always, nothing about `E` follows |
| `hK : m ≤ K·ℓ` | a column outside every set is never constrained |
| `hb : b + 1 < n` | `b + 1 = n`: `L_u = L_0`, the active factor is 0, nothing enforced |
| `hgood` in `exists_rowIdentities` | a zero permuted factor before any zero identity factor: no products exist (R/02 §4 C3) |
| Key shape (for Core's `KeyShape`): `vk.permutation.commitments.size = columns.size`; `0 < csDegree − 2`; every permutation column queried at rotation 0; no permutation column is a simple-selector fixed column | zero sigma commitments: the Reference's `zip` drops every product identity; `chunks(0)` panics; `getAnyQueryIndex` panics; the evaluation is replaced by 1 (R/02 §3.1) |

## 7. Vacuity

- `LabelsOk` and `PermutationOk` hold in the `example`s of `Cells.lean` and `Count.lean` in the
  degenerate case with no column, and now also with real cells: `labelsOk_zmod5` (`Cells.lean`:
  `ZMod 5`, `n = 2`, `ω = 4`, `δ = 2`, two columns, two usable rows, labels `1, 4, 2, 3`) and the
  `PermutationOk` example of `Count.lean` on it, with `τ` the swap of cells `(0, 0)` and `(1, 1)`
  and one copy constraint between them; a further `example` shows a table that breaks that
  constraint, so `CopySatisfied` is not trivially true there.
- `rowIdentities_of_zero_first_row` shows that `badGamma` is reached: for every table and every
  `β`, the `γ` that zeroes one identity-side factor lets a false copy claim through.
  So the `B = 0` half of the bound cannot be dropped.
- Tightness at `N = 2` (by hand, not in Lean): `v = (0, 1)`, labels `(1, 2)`, `τ` the swap. Then
  `B − A = −β` and `badBeta = {0}` (count `1 = N − 1`). For `β ≠ 0, −1`, `badGamma = {−β, −1 − 2β}`
  (count `2 = 2N − 2`).

## 8. Findings of the proof wave (2026-12-27)

- **`expressions_eq_eval` was false when `b ≥ n ≥ 1`**; fixed by statement change C8 (approved
  2026-12-27): the hypothesis `hb : b + 1 ≤ n` was added and the theorem is now proved. The
  identity side uses `lActive ω n (n - (b + 1)) = 1 - (L_u + Σ_{r ∈ [u+1, n)} L_r)` with
  `u = n - (b + 1)`, while `hlBlind` gives the Reference `Σ_{r ∈ [n-b, n)} L_r`. The two ranges
  agree when `b + 1 ≤ n` and differ when `b ≥ n` (truncated subtraction). Counterexample: `n = 1`,
  `b = 1` (so `u = 0`, `L_0 = 1`, `lLast = lBlind = 1`), `deg = 3`, one advice permutation column
  queried at rotation 0 (`K = 1`), `P.col 0 = 0`, `P.sigma 0 = 0`, `P.z 0 = 1`, `β = x = 1`, any `γ`.
  The Reference's product entry is `(γ - (1 + γ)) · (1 - (1 + 1)) = 1`, the polynomial side's is
  `(γ - (1 + γ)) · 0 = 0`. All the old hypotheses hold. The fix: `hb : b + 1 ≤ n` (as
  `vanishes_iff_rowIdentities` has `b + 1 < n`; `KeyShape` gives it).
- **Core's `PermutationOk` differs in shape from this layer's**: Core states it on a `Circuit`
  (`σ : ℕ × ℕ → ℕ × ℕ` a bijection of `permCells`, `δ ≠ 0`, the coset condition, no simple
  selector), this layer on `Cell m u`, an `Equiv.Perm`, a list `E` of constraints and the sigma
  values. Phase 1 kept the local one; the adapter (Core's ⟹ this layer's, with `n = C.n`,
  `u = C.usable`) is owed to the assembly (O3.1). Core has no `Cell`, `cellLabel` or `LabelsOk`.
- **Cross-check with GWC19** (ePrint 2019/953, Claim A.1 and Lemmas 5.2, 5.3): the paper bounds
  only the event "the two products agree" (`n/|F|`, total degree `n`) and treats a zero
  denominator as a separate negligible event. This layer's joint count `(2N − 1)·|S|` adds the
  event "the identity product is zero", which halo2's "0 or 1" end rule makes reachable
  (`rowIdentities_of_zero_first_row`), and saves one degree on the difference (ArkLib's
  `totalDegree_polynomial_le`). No mismatch with the frozen statements.

## Work breakdown

| Lemma or group | Lean lines | Difficulty | Depends on | Risk | Status (2026-12-27) |
|---|---|---|---|---|---|
| `cellLabel_injective`, `of_coprime` | 40 | easy | Mathlib | low | done |
| `frDelta_labelsOk` (not yet stated: needs `Spec/Assumptions/TwoAdicity`) | 40 | medium | `frDelta_eq`, one `decide` exponentiation, `Nat.Prime 254760293` | kernel time | open |
| `apply_eq_of_sameCycle`, `invariant_of_copySatisfied` | 40 | easy | Mathlib | low | done |
| `prefix_invariant'`, `telescope`, `zero_or_eq` | 120 | medium | Mathlib big operators | regrouping cells by chunk | done (`telescope` via the auxiliary `telescope_of_steps`) |
| `rowIdentities_of_zero_first_row` | 30 | easy | none | low | done |
| `atMost_badBeta`, `atMost_badGamma` | 120 | medium | Core `AtMost.biUnion`, `atMost_roots` | low | done |
| `perm_sound_rows` | 50 | easy | above | low | done |
| `card_bad_pairs_le` | 80 | medium | ArkLib fingerprint (audited), counting prototype | low | done (the two counting lemmas of the prototype copied into `Count.lean`) |
| `vanishes_iff_rowIdentities` | 150 | medium | `Lagrange` | Lagrange values on roots of unity | done |
| `expressions_eq_eval` | 150 | medium | `perm_expressions` (main package) | import cost; `Array.ofFn` vs lists | done (wave 1b, with `hb` of C8; §8) |
| `exists_rowIdentities`, `exists_polys_of_rows` (not yet stated) | 100 | medium | `CyclicProduct.ratioPrefix`, `Lagrange.interpolate` | low | `exists_rowIdentities` done; `exists_polys_of_rows` open |
| Switch `Local.AtMost` to Core's | 10 | easy | Core | none | done (W1.C) |
| Non-trivial examples (`m, u ≥ 1`) | 60 | easy | layer I toy | low | done (`labelsOk_zmod5`, `PermutationOk` example) |
