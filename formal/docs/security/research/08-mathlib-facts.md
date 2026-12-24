# 08 — Mathematical facts available at the pinned revisions, and reusable local lemmas

Status: research report, written section by section. Every Lean name, file:line and statement below
was copied from the source tree with `grep`/`sed`; nothing is quoted from memory. Where something
could not be verified it is said so explicitly.

Conventions:

- `W` = `/Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011` (commit 41295e8a).
- `L` = `W/formal/.lake/packages`.
- `M:` prefix = path under `L/mathlib/` ; `V:` = under `L/VCVio/` ; `A:` = under `L/ArkLib/` ; `C:` = under `L/CompPoly/`.
- Pinned revisions (from `W/formal/lake-manifest.json`): mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
  (commit date 2026-11-16), ArkLib `608f550b89b881cc1c9c6c32825fcc61b53c96ab`, VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6`,
  CompPoly `afb9b1363984a70f10e24bd597f6ff40ebc8afbb`; toolchain `leanprover/lean4:v4.36.0`.
- Mathlib at this revision uses the module system (`module` / `public import` / `public section`); several
  lemma names differ from older Mathlib (`eval_finsetSum`, not `eval_finset_sum`; `notMem`, not `not_mem`;
  `Finset.prod_range_succ_div_prod`, etc.). Names below are the ones that exist at the pin.

---

## 1. Schwartz–Zippel and the univariate root bound

### 1.1 Multivariate Schwartz–Zippel (Mathlib)

File `M:Mathlib/Algebra/MvPolynomial/SchwartzZippel.lean`. Ambient variables (line 60):
`variable {R : Type*} [CommRing R] [IsDomain R] [DecidableEq R]`, and the local notation (line 58)
`S ^^ n` = `piFinset fun i : Fin n ↦ S i`.

- line 72, `MvPolynomial.schwartz_zippel_sup_sum`:
  ```lean
  lemma schwartz_zippel_sup_sum :
      ∀ {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Fin n → Finset R),
        #{x ∈ S ^^ n | eval x p = 0} / ∏ i, (#(S i) : ℚ≥0) ≤
          p.support.sup fun s ↦ ∑ i, (s i / #(S i) : ℚ≥0)
  ```
- line 179, `MvPolynomial.schwartz_zippel_sum_degreeOf`:
  ```lean
  lemma schwartz_zippel_sum_degreeOf {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0)
      (S : Fin n → Finset R) :
      #{x ∈ S ^^ n | eval x p = 0} / ∏ i, (#(S i) : ℚ≥0) ≤ ∑ i, (p.degreeOf i / #(S i) : ℚ≥0)
  ```
- line 192, `MvPolynomial.schwartz_zippel_totalDegree`:
  ```lean
  lemma schwartz_zippel_totalDegree {n} {p : MvPolynomial (Fin n) R} (hp : p ≠ 0) (S : Finset R) :
      #{f ∈ piFinset fun _ ↦ S | eval f p = 0} / (#S ^ n : ℚ≥0) ≤ p.totalDegree / #S
  ```

Key points for us: (i) all three are over an **arbitrary finite subset** `S` (or a family `S i`) of an
integral domain, so truncated challenges are covered natively; (ii) the bound is a ratio in `ℚ≥0`
(`NNRat`), variables are `Fin n` only; (iii) the `sum_degreeOf` form is the one that gives a
per-variable bound when the challenge sets have different sizes (e.g. a 128-bit truncated challenge
set for one variable and the full field for another).

### 1.2 Division-free / counting forms (VCVio and ArkLib — already dependencies)

- `V:ToMathlib/Algebra/MvPolynomial/SchwartzZippel.lean:26`, root-namespace `schwartz_zippel_counting`
  (arbitrary `Fintype` index, arbitrary product of finite sets, pure `ℕ` inequality):
  ```lean
  theorem schwartz_zippel_counting
      {F : Type*} [CommRing F] [IsDomain F] [DecidableEq F] {ι : Type*} [Fintype ι] [DecidableEq ι]
      (f : MvPolynomial ι F) (hf : f ≠ 0) (S : ι → Finset F)
      (d m : ℕ) (hd : f.totalDegree ≤ d) (hm : ∀ i, m ≤ (S i).card) :
      (Finset.filter (fun x => MvPolynomial.eval x f = 0) (Fintype.piFinset S)).card * m
        ≤ d * ∏ i, (S i).card
  ```
- same file line 122, `MvPolynomial.card_zeros_le_of_totalDegree_le` (whole finite domain):
  ```lean
  theorem MvPolynomial.card_zeros_le_of_totalDegree_le
      {F : Type*} [CommRing F] [IsDomain F] [Fintype F] [DecidableEq F]
      {ι : Type*} [Fintype ι] [DecidableEq ι]
      (f : MvPolynomial ι F) (hf : f ≠ 0) {D : ℕ} (hd : f.totalDegree ≤ D) :
      (Finset.univ.filter (fun x : ι → F => MvPolynomial.eval x f = 0)).card ≤
        D * Fintype.card F ^ (Fintype.card ι - 1)
  ```
- same file line 103, the bridge from a counting inequality to an `ℝ≥0∞` ratio:
  ```lean
  lemma ENNReal.div_le_div_of_mul_le {k n d m : ℕ}
      (hm_pos : 0 < m) (h : k * m ≤ d * n) :
      (k : ℝ≥0∞) / n ≤ d / m
  ```
- `A:ArkLib/ToMathlib/MvPolynomial/SchwartzZippel.lean:34`, `MvPolynomial.card_filter_eval_eq_zero_le`:
  ```lean
  theorem card_filter_eval_eq_zero_le {n : ℕ} {p : MvPolynomial (Fin (n + 1)) R} (hp : p ≠ 0)
      (S : Finset R) :
      #{x ∈ Fintype.piFinset fun _ ↦ S | eval x p = 0} ≤ p.totalDegree * #S ^ n
  ```
- `A:ArkLib/Data/MvPolynomial/Interpolation.lean:41` `schwartz_zippel_of_fintype`, `:76` `schwartz_zippel'`
  (generalisations to `Fintype σ` / arbitrary `σ`; statements not copied here — see file).

None of the five files above contains `sorry` (checked with `grep -n sorry` on each file, see §6.6).

### 1.3 Univariate root bound (Mathlib)

File `M:Mathlib/Algebra/Polynomial/Roots.lean`, namespace `Polynomial`, ambient
`variable [CommRing R] [IsDomain R] {p q : R[X]}` (line 48).

| line | name | statement |
|---|---|---|
| 53 | `Polynomial.roots` | `noncomputable def roots (p : R[X]) : Multiset R` (empty for `p = 0`) |
| 71 | `card_roots` | `theorem card_roots (hp0 : p ≠ 0) : (Multiset.card (roots p) : WithBot ℕ) ≤ degree p` |
| 77 | `card_roots'` | `theorem card_roots' (p : R[X]) : Multiset.card p.roots ≤ natDegree p` |
| 82 | `card_roots_sub_C` | `theorem card_roots_sub_C {p : R[X]} {a : R} (hp0 : 0 < degree p) : (Multiset.card (p - C a).roots : WithBot ℕ) ≤ degree p` |
| 89 | `card_roots_sub_C'` | `theorem card_roots_sub_C' {p : R[X]} {a : R} (hp0 : 0 < degree p) : Multiset.card (p - C a).roots ≤ natDegree p` |
| 96 | `count_roots` | `theorem count_roots [DecidableEq R] (p : R[X]) : p.roots.count a = rootMultiplicity a p` |
| 103 | `mem_roots'` | `theorem mem_roots' : a ∈ p.roots ↔ p ≠ 0 ∧ IsRoot p a` |
| 107 | `mem_roots` | `theorem mem_roots (hp : p ≠ 0) : a ∈ p.roots ↔ IsRoot p a` |
| 149 | `card_le_degree_of_subset_roots` | `theorem card_le_degree_of_subset_roots {p : R[X]} {Z : Finset R} (h : Z.val ⊆ p.roots) : #Z ≤ p.natDegree` |
| 179 | `eq_of_infinite_eval_eq` | `theorem eq_of_infinite_eval_eq (p q : R[X]) (h : Set.Infinite { x \| eval x p = eval x q }) : p = q` |
| 757 | `eq_zero_of_natDegree_lt_card_of_eval_eq_zero` | `lemma eq_zero_of_natDegree_lt_card_of_eval_eq_zero {R} [CommRing R] [IsDomain R] (p : R[X]) {ι} [Fintype ι] {f : ι → R} (hf : Function.Injective f) (heval : ∀ i, p.eval (f i) = 0) (hcard : natDegree p < Fintype.card ι) : p = 0` |
| 776 | `eq_of_natDegree_lt_card_of_eval_eq` | `lemma eq_of_natDegree_lt_card_of_eval_eq {R} [CommRing R] [IsDomain R] (p q : R[X]) {ι} [Fintype ι] {f : ι → R} (hf : Function.Injective f) (heval : ∀ i : ι, eval (f i) p = eval (f i) q) (hcard : max p.natDegree q.natDegree < Fintype.card ι) : p = q` |
| 785 | `eq_zero_of_natDegree_lt_card_of_eval_eq_zero'` | `lemma eq_zero_of_natDegree_lt_card_of_eval_eq_zero' {R} [CommRing R] [IsDomain R] (p : R[X]) (s : Finset R) (heval : ∀ i ∈ s, p.eval i = 0) (hcard : natDegree p < #s) : p = 0` |
| 791 | `eq_of_natDegree_lt_card_of_eval_eq'` | `lemma eq_of_natDegree_lt_card_of_eval_eq' {R} [CommRing R] [IsDomain R] (p q : R[X]) (s : Finset R) (heval : ∀ i ∈ s, p.eval i = q.eval i) (hcard : max p.natDegree q.natDegree < #s) : p = q` |

Also in `M:Mathlib/Algebra/Polynomial/Eval/Defs.lean:359`:
`theorem IsRoot.def : IsRoot p a ↔ p.eval a = 0`.

The `degree`-flavoured duplicates live in `M:Mathlib/LinearAlgebra/Lagrange.lean` (namespace `Polynomial`,
`variable {R : Type*} [CommRing R] [IsDomain R] {f g : R[X]}`):

| line | name | statement |
|---|---|---|
| 47 | `eq_zero_of_degree_lt_of_eval_finset_eq_zero` | `(s : Finset R) (degree_f_lt : f.degree < #s) (eval_f : ∀ x ∈ s, f.eval x = 0) : f = 0` |
| 57 | `eq_of_degree_sub_lt_of_eval_finset_eq` | `(s : Finset R) (degree_fg_lt : (f - g).degree < #s) (eval_fg : ∀ x ∈ s, f.eval x = g.eval x) : f = g` |
| 64 | `eq_of_degrees_lt_of_eval_finset_eq` | `(s : Finset R) (degree_f_lt : f.degree < #s) (degree_g_lt : g.degree < #s) (eval_fg : ∀ x ∈ s, f.eval x = g.eval x) : f = g` |
| 74 | `eq_of_degree_le_of_eval_finset_eq` | `(s) (h_deg_le : f.degree ≤ #s) (h_deg_eq : f.degree = g.degree) (hlc : f.leadingCoeff = g.leadingCoeff) (h_eval : ∀ x ∈ s, f.eval x = g.eval x) : f = g` |
| 93 | `eq_zero_of_degree_lt_of_eval_index_eq_zero` | `{ι} {v : ι → R} (s : Finset ι) (hvs : Set.InjOn v s) (degree_f_lt : f.degree < #s) (eval_f : ∀ i ∈ s, f.eval (v i) = 0) : f = 0` |
| 102 | `eq_of_degree_sub_lt_of_eval_index_eq` | indexed variant of line 57 |
| 110 | `eq_of_degrees_lt_of_eval_index_eq` | indexed variant of line 64 |
| 116 | `eq_of_degree_le_of_eval_index_eq` | indexed variant of line 74 |

### 1.4 "Number of points of a Finset where a non-zero polynomial vanishes"

**Mathlib has no lemma stated as `(S.filter fun x => p.eval x = 0).card ≤ p.natDegree`** (searched
`filter.*eval.*= 0`, `filter.*IsRoot`, `card_eval`, `card_zeros` across `M:Mathlib`: only the
Schwartz–Zippel file matches). It is a two-line consequence of `card_le_degree_of_subset_roots` +
`mem_roots`. The exact statement already exists in CompPoly (a transitive dependency):

- `C:CompPoly/ToMathlib/Polynomial/Roots.lean:37`
  ```lean
  lemma card_eval_zero_le_natDegree [CommRing R] [IsDomain R]
      {ι : Type*} [DecidableEq R] (s : Finset ι) (a : ι → R)
      (hinj : Set.InjOn a s) (v : R[X]) (hv : v ≠ 0) :
      {i ∈ s | v.eval (a i) = 0}.card ≤ v.natDegree
  ```
  (namespace `Polynomial`; proof is 4 lines over `card_le_degree_of_subset_roots`; no `sorry`.)

With `ι := R`, `a := id`, this is exactly the plain-counting form
`#{x ∈ S | p.eval x = 0} ≤ p.natDegree` for an **arbitrary** finite challenge set `S` — the recommended
shape for all single-challenge information-theoretic lemmas (see §6.5).

Probability-flavoured univariate forms that already exist (uniform over the *whole* field only):

- `A:ArkLib/Data/Probability/Instances.lean:47`
  ```lean
  lemma prob_polynomial_eval_eq_le
      {R : Type} [CommRing R] [NoZeroDivisors R] [Fintype R] [SampleableType R]
      {d : ℕ} {p q : Polynomial R} (hne : p ≠ q) (hp : p.natDegree ≤ d) (hq : q.natDegree ≤ d) :
      Pr{let γ ← $ᵗ R}[p.eval γ = q.eval γ] ≤ (d : ℝ≥0∞) / Fintype.card R
  ```
- `A:ArkLib/Data/Probability/Instances.lean:31` `prob_schwartz_zippel_single_variable`, `:67`
  `prob_degreeLE_eval_eq_le` (same content, `MvPolynomial (Fin 1) R` resp. `Polynomial.degreeLE R d`).
- `V:VCVio/OracleComp/Constructions/SampleableType/SchwartzZippel.lean:25`
  ```lean
  lemma prEvent_eval_eq_zero_le_div
      {F : Type} [CommRing F] [IsDomain F] {ι : Type} [Finite ι]
      {S : ι → Set F} [∀ i, Fintype ↥(S i)]
      [SampleableType (∀ i, ↥(S i))]
      (f : MvPolynomial ι F) (hf : f ≠ 0)
      (d m : ℕ) (hd : f.totalDegree ≤ d)
      (hm : ∀ i, m ≤ (S i).toFinset.card) :
      Pr{let x ← $ᵗ (∀ i, ↥(S i))}[MvPolynomial.eval (fun i => (↑(x i) : F)) f = 0] ≤
        (d : ℝ≥0∞) / m
  ```
  This one **does** handle sampling from strict subsets `S i ⊂ F` (as subtypes) — the VCVio-native
  truncated-challenge Schwartz–Zippel. `:62` `prEvent_eval_eq_zero_univ_le_div` is the whole-field case.

---

## 2. Roots of unity and the vanishing polynomial

### 2.1 `IsPrimitiveRoot`

File `M:Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean`.

- line 63:
  ```lean
  @[mk_iff IsPrimitiveRoot.iff_def]
  structure IsPrimitiveRoot (ζ : M) (k : ℕ) : Prop where
    pow_eq_one : ζ ^ k = 1
    dvd_of_pow_eq_one : ∀ l : ℕ, ζ ^ l = 1 → k ∣ l
  ```
  (`M` is a `CommMonoid`.)
- line 107 `IsPrimitiveRoot.mk_of_lt (ζ : M) (hk : 0 < k) (h1 : ζ ^ k = 1) (h : ∀ l : ℕ, 0 < l → l < k → ζ ^ l ≠ 1) : IsPrimitiveRoot ζ k`
- line 122 `IsPrimitiveRoot.pow_eq_one_iff_dvd (h : IsPrimitiveRoot ζ k) (l : ℕ) : ζ ^ l = 1 ↔ k ∣ l`
- line 126 `IsPrimitiveRoot.isUnit (h : IsPrimitiveRoot ζ k) (h0 : k ≠ 0) : IsUnit ζ`
- line 132 `IsPrimitiveRoot.pow_ne_one_of_pos_of_lt (h : IsPrimitiveRoot ζ k) (h0 : l ≠ 0) (hl : l < k) : ζ ^ l ≠ 1`
- line 135 `IsPrimitiveRoot.ne_one (h : IsPrimitiveRoot ζ k) (hk : 1 < k) : ζ ≠ 1`
- line 138 `IsPrimitiveRoot.pow_inj (h : IsPrimitiveRoot ζ k) ⦃i j : ℕ⦄ (hi : i < k) (hj : j < k) (H : ζ ^ i = ζ ^ j) : i = j`
- line 211 `IsPrimitiveRoot.orderOf (ζ : M) : IsPrimitiveRoot ζ (orderOf ζ)`; line 217 `eq_orderOf (h : IsPrimitiveRoot ζ k) : k = orderOf ζ`
- line 220 `IsPrimitiveRoot.iff (hk : 0 < k) : IsPrimitiveRoot ζ k ↔ ζ ^ k = 1 ∧ ∀ l : ℕ, 0 < l → l < k → ζ ^ l ≠ 1`
- line 191 `pow_of_coprime`, line 245 `pow_of_dvd`, line 364 `inv (h : IsPrimitiveRoot ζ k) : IsPrimitiveRoot ζ⁻¹ k`
- line 444 `IsPrimitiveRoot.geom_sum_eq_zero [IsDomain R] {ζ : R} (hζ : IsPrimitiveRoot ζ k) (hk : 1 < k) : ∑ i ∈ range k, ζ ^ i = 0`
- line 572 `IsPrimitiveRoot.eq_pow_of_pow_eq_one {k : ℕ} [NeZero k] {ζ ξ : R} (h : IsPrimitiveRoot ζ k) (hξ : ξ ^ k = 1) : ∃ i < k, ζ ^ i = ξ`
  (every k-th root of unity is a power of ζ — `R` a commutative domain)
- line 599 `IsPrimitiveRoot.nthRoots_eq {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n) {α a : R} (e : α ^ n = a) : nthRoots n a = (Multiset.range n).map (ζ ^ · * α)`
- line 672 `IsPrimitiveRoot.card_nthRoots_one {ζ : R} {n : ℕ} (h : IsPrimitiveRoot ζ n) : Multiset.card (nthRoots n (1 : R)) = n`
- line 690 `IsPrimitiveRoot.nthRoots_one_nodup {ζ : R} {n : ℕ} (h : IsPrimitiveRoot ζ n) : (nthRoots n (1 : R)).Nodup`
- line 695 `IsPrimitiveRoot.card_nthRootsFinset {ζ : R} {n : ℕ} (h : IsPrimitiveRoot ζ n) : #(nthRootsFinset n (1 : R)) = n`
- line 523 `IsPrimitiveRoot.zpowers_eq {k : ℕ} [NeZero k] {ζ : Rˣ} (h : IsPrimitiveRoot ζ k) : Subgroup.zpowers ζ = rootsOfUnity k R`

`nthRoots` / `nthRootsFinset` (file `M:Mathlib/Algebra/Polynomial/Roots.lean`):

- line 377 `def nthRoots (n : ℕ) (a : R) : Multiset R := roots ((X : R[X]) ^ n - C a)`
- line 381 `theorem mem_nthRoots {n : ℕ} (hn : 0 < n) {a x : R} : x ∈ nthRoots n a ↔ x ^ n = a`
- line 394 `theorem card_nthRoots (n : ℕ) (a : R) : Multiset.card (nthRoots n a) ≤ n`
- line 417 `def nthRootsFinset (n : ℕ) {R : Type*} (a : R) [CommRing R] [IsDomain R] : Finset R`
- line 427 `theorem mem_nthRootsFinset {n : ℕ} (h : 0 < n) (a : R) {x : R} : x ∈ nthRootsFinset n a ↔ x ^ (n : ℕ) = a`
- line 352 `theorem card_roots_X_pow_sub_C {n : ℕ} (hn : 0 < n) (a : R) : Multiset.card (roots ((X : R[X]) ^ n - C a)) ≤ n`

### 2.2 Factorisation of `X^n − 1`

- `M:Mathlib/RingTheory/Polynomial/Cyclotomic/Basic.lean:118` (namespace `Polynomial`, `[CommRing R] [IsDomain R]`):
  ```lean
  theorem X_pow_sub_one_eq_prod {ζ : R} {n : ℕ} (hpos : 0 < n) (h : IsPrimitiveRoot ζ n) :
      X ^ n - 1 = ∏ ζ ∈ nthRootsFinset n (1 : R), (X - C ζ)
  ```
- `M:Mathlib/FieldTheory/KummerExtension.lean:86` (root namespace; indexed by exponents — usually the
  more convenient form, and it also covers cosets `α·⟨ζ⟩`):
  ```lean
  lemma X_pow_sub_C_eq_prod {R : Type*} [CommRing R] [IsDomain R]
      {n : ℕ} {ζ : R} (hζ : IsPrimitiveRoot ζ n) {α a : R} (hn : 0 < n) (e : α ^ n = a) :
      (X ^ n - C a) = ∏ i ∈ Finset.range n, (X - C (ζ ^ i * α))
  ```
- `M:Mathlib/LinearAlgebra/Lagrange.lean:605`
  ```lean
  @[simp] theorem nodal_subgroup_eq_X_pow_card_sub_one [IsDomain R]
      (G : Subgroup Rˣ) [Fintype G] :
      nodal (G : Set Rˣ).toFinset ((↑) : Rˣ → R) = X ^ (Fintype.card G) - 1
  ```
- `C:CompPoly/ToMathlib/Polynomial/CosetLagrange.lean:52,54,59` (namespace `Polynomial`, `[Field F]`):
  ```lean
  def rootsOfUnityCoset (s ω : F) (n : ℕ) : Fin n → F := fun i => s * ω ^ (i : ℕ)

  theorem rootsOfUnityCoset_injective {s ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hs : s ≠ 0) :
      Function.Injective (rootsOfUnityCoset s ω n)

  theorem nodal_rootsOfUnityCoset {s ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n) (hn : 0 < n) :
      nodal univ (rootsOfUnityCoset s ω n) = X ^ n - C (s ^ n)
  ```

### 2.3 "p vanishes on all n-th roots of unity ⟺ X^n − 1 ∣ p"

**Not a named Mathlib lemma** at the pin (searched `X_pow_sub_one_dvd`, `nodal.*∣`,
`prod_X_sub_C_dvd`, `dvd_iff_forall_isRoot`). The ingredients in Mathlib:

- `M:Mathlib/Algebra/Polynomial/Div.lean:627` `theorem dvd_iff_isRoot : X - C a ∣ p ↔ IsRoot p a` (`[CommRing R]`)
- `M:Mathlib/Algebra/Polynomial/RingDivision.lean:293`
  `theorem isCoprime_X_sub_C_of_isUnit_sub {R} [CommRing R] {a b : R} (h : IsUnit (a - b)) : IsCoprime (X - C a) (X - C b)`
- `M:Mathlib/Algebra/Polynomial/RingDivision.lean:302`
  `theorem pairwise_coprime_X_sub_C {K} [Field K] {I : Type v} {s : I → K} (H : Function.Injective s) : Pairwise (IsCoprime on fun i : I => X - C (s i))`
- `M:Mathlib/RingTheory/Coprime/Lemmas.lean:101` `Finset.prod_dvd_of_coprime`, `:116` `Fintype.prod_dvd_of_coprime`
- `M:Mathlib/Algebra/Polynomial/Roots.lean:845`
  ```lean
  theorem _root_.Multiset.prod_X_sub_C_dvd_iff_le_roots {p : R[X]} (hp : p ≠ 0) (s : Multiset R) :
      (s.map fun a => X - C a).prod ∣ p ↔ s ≤ p.roots
  ```
- `M:Mathlib/Algebra/Polynomial/Roots.lean:834`
  `theorem prod_multiset_X_sub_C_dvd (p : R[X]) : (p.roots.map fun a => X - C a).prod ∣ p`

The assembled statement **exists in the dependencies** (no `sorry` in either file):

- `C:CompPoly/ToMathlib/Polynomial/Roots.lean:27`
  ```lean
  lemma prod_X_sub_C_dvd [Field R]
      {ι : Type*} (s : Finset ι) (a : ι → R) (hinj : Set.InjOn a s)
      (p : R[X]) (hr : ∀ i ∈ s, p.eval (a i) = 0) :
      (∏ i ∈ s, (X - C (a i))) ∣ p
  ```
- `A:ArkLib/Data/Polynomial/FiniteDomainQuotient.lean:34,37` (namespace `Polynomial`, `[Field F]`):
  ```lean
  def ZeroOn (S : Finset F) (f : F[X]) : Prop := ∀ x ∈ S, f.eval x = 0

  theorem zeroOn_iff_nodal_dvd {S : Finset F} {f : F[X]} :
      ZeroOn S f ↔ Lagrange.nodal S id ∣ f
  ```
  and, same file:
  ```lean
  -- :50
  theorem ZeroOn.existsUnique_quotient {S : Finset F} {f : F[X]} (hf : ZeroOn S f) :
      ∃! q : F[X], f = q * Lagrange.nodal S id ∧ q.natDegree = f.natDegree - S.card
  -- :63
  theorem zeroOn_iff_existsUnique_quotient_natDegree_le {S : Finset F} {f : F[X]} {d : ℕ}
      (hfdeg : f.natDegree ≤ d) :
      ZeroOn S f ↔ ∃! q : F[X], f = q * Lagrange.nodal S id ∧ q.natDegree ≤ d - S.card
  -- :77
  theorem sub_mul_nodal_ne_zero {S : Finset F} {f : F[X]} (hf : ¬ ZeroOn S f)
      (q : F[X]) : f - q * Lagrange.nodal S id ≠ 0
  -- :84
  theorem natDegree_sub_mul_nodal_le {S : Finset F} {f q : F[X]} {d : ℕ}
      (hcard : S.card ≤ d) (hf : f.natDegree ≤ d) (hq : q.natDegree ≤ d - S.card) :
      (f - q * Lagrange.nodal S id).natDegree ≤ d
  -- :97  (whole-field uniform challenge only)
  theorem prob_eval_eq_mul_nodal_le {F : Type} [Field F] [Fintype F] [SampleableType F]
      {S : Finset F} {f q : F[X]} {d : ℕ} (hcard : S.card ≤ d)
      (hf : ¬ ZeroOn S f) (hfdeg : f.natDegree ≤ d)
      (hqdeg : q.natDegree ≤ d - S.card) :
      Pr{let x ← $ᵗ F}[f.eval x = q.eval x * (Lagrange.nodal S id).eval x] ≤
        (d : ℝ≥0∞) / Fintype.card F
  -- :113
  theorem Lagrange.eval_nodal_subgroup {F : Type*} [Field F] (H : Subgroup Fˣ) [Fintype H] (x : F) :
      (nodal (H : Set Fˣ).toFinset ((↑) : Fˣ → F)).eval x = x ^ Fintype.card H - 1
  ```

What is still missing is the one-line glue "for `IsPrimitiveRoot ω n`, `(∀ i < n, p.eval (ω^i) = 0) ↔ (X^n − 1) ∣ p`".
It follows from `X_pow_sub_C_eq_prod hω hn (one_pow n)` (with `α = 1`) + `Polynomial.prod_X_sub_C_dvd`
(injectivity from `IsPrimitiveRoot.pow_inj`) in one direction and `eval` of a multiple in the other.
See gap G1 in §9.

### 2.4 `modByMonic` / `divByMonic`

File `M:Mathlib/Algebra/Polynomial/Div.lean`, namespace `Polynomial`, `[Ring R]` unless noted. Notation
(lines 146, 149): `p /ₘ q` = `divByMonic`, `p %ₘ q` = `modByMonic`.

| line | name | statement |
|---|---|---|
| 151 | `degree_modByMonic_lt` | `[Nontrivial R] : ∀ (p : R[X]) {q : R[X]} (_hq : Monic q), degree (p %ₘ q) < degree q` |
| 175 | `natDegree_modByMonic_lt` | `(p : R[X]) {q : R[X]} (hmq : Monic q) (hq : q ≠ 1) : natDegree (p %ₘ q) < q.natDegree` |
| 214 | `modByMonic_eq_self_iff` | `[Nontrivial R] (hq : Monic q) : p %ₘ q = p ↔ degree p < degree q` |
| 242 | `modByMonic_eq_sub_mul_div` | `∀ p q : R[X], p %ₘ q = p - q * (p /ₘ q)` |
| 265 | `modByMonic_add_div` | `(p q : R[X]) : p %ₘ q + q * (p /ₘ q) = p` |
| 276 | `divByMonic_eq_zero_iff` | `[Nontrivial R] (hq : Monic q) : p /ₘ q = 0 ↔ degree p < degree q` |
| 303 | `degree_divByMonic_le` | `(p q : R[X]) : degree (p /ₘ q) ≤ degree p` |
| 337 | `natDegree_divByMonic` | `(f : R[X]) {g : R[X]} (hg : g.Monic) : natDegree (f /ₘ g) = natDegree f - natDegree g` |
| 356 | `div_modByMonic_unique` | `{f g} (q r : R[X]) (hg : Monic g) (h : r + g * q = f ∧ degree r < degree g) : f /ₘ g = q ∧ f %ₘ g = r` |
| 404 | `modByMonic_eq_zero_iff_dvd` | `(hq : Monic q) : p %ₘ q = 0 ↔ q ∣ p` |
| 453 | `mul_divByMonic_cancel_left` | `(p : R[X]) {q : R[X]} (hmo : q.Monic) : q * p /ₘ q = p` |
| 605 | `modByMonic_X_sub_C_eq_C_eval` | `[CommRing R] (p : R[X]) (a : R) : p %ₘ (X - C a) = C (p.eval a)` |
| 620 | `mul_divByMonic_eq_iff_isRoot` | `(X - C a) * (p /ₘ (X - C a)) = p ↔ IsRoot p a` |
| 627 | `dvd_iff_isRoot` | `X - C a ∣ p ↔ IsRoot p a` |
| 633 | `X_sub_C_dvd_sub_C_eval` | `X - C a ∣ p - C (p.eval a)` |

`X_sub_C_dvd_sub_C_eval` is the algebraic core of KZG single-point opening
(`p(X) − p(a) = (X − a)·q(X)`), and `div_modByMonic_unique` gives uniqueness of the KZG witness.

Monicity of the divisors we need: `M:Mathlib/Algebra/Polynomial/Monic.lean:440`
`theorem monic_X_pow_sub_C {R : Type*} [Ring R] (a : R) {n : ℕ} (h : n ≠ 0) : (X ^ n - C a).Monic`;
`:436` `theorem monic_X_pow_sub {n : ℕ} (H : degree p < n) : Monic (X ^ n - p)`;
`M:Mathlib/Algebra/Polynomial/Roots.lean:816` `monic_multisetProd_X_sub_C`, `:819` `monic_prod_X_sub_C`;
`M:Mathlib/LinearAlgebra/Lagrange.lean:562` `theorem nodal_monic : (nodal s v).Monic`.

### 2.5 Degree lemmas for sums and products

`M:Mathlib/Algebra/Polynomial/Degree/Defs.lean` (namespace `Polynomial`, `[Semiring R]`):

- 329 `degree_add_le (p q : R[X]) : degree (p + q) ≤ max (degree p) (degree q)`
- 340 `natDegree_add_le (p q : R[X]) : natDegree (p + q) ≤ max (natDegree p) (natDegree q)`
- 343 `natDegree_add_le_of_degree_le {p q : R[X]} {n : ℕ} (hp : natDegree p ≤ n) …`
- 387 `degree_sum_le (s : Finset ι) (f : ι → R[X]) : …`
- 396 `degree_mul_le (p q : R[X]) : degree (p * q) ≤ degree p + degree q`
- 466 `natDegree_mul_le {p q : R[X]} : natDegree (p * q) ≤ natDegree p + natDegree q`
- 472 `natDegree_mul_le_of_le (hp : natDegree p ≤ m) (hg : natDegree q ≤ n) : natDegree (p * q) ≤ m + n`
- 476 `natDegree_pow_le {p : R[X]} {n : ℕ} : (p ^ n).natDegree ≤ n * p.natDegree`
- 481 `natDegree_pow_le_of_le (n : ℕ) (hp : natDegree p ≤ m) : natDegree (p ^ n) ≤ n * m`
- 523 `degree_sub_le`, 530 `natDegree_sub_le (p q : R[X]) : natDegree (p - q) ≤ max (natDegree p) (natDegree q)`, 533 `natDegree_sub_le_of_le`
- 139 `natDegree_le_iff_degree_le {n : ℕ} : natDegree p ≤ n ↔ degree p ≤ n`; 142 `natDegree_lt_iff_degree_lt (hp : p ≠ 0) : p.natDegree < n ↔ p.degree < ↑n`
- 168 `natDegree_C`, 268 `natDegree_X`

`M:Mathlib/Algebra/Polynomial/BigOperators.lean`:

- 61 `natDegree_sum_le (f : ι → S[X]) : natDegree (∑ i ∈ s, f i) ≤ s.fold max 0 (natDegree ∘ f)`
- 65 `natDegree_sum_le_of_forall_le {n : ℕ} (f : ι → S[X]) (h : ∀ i ∈ s, natDegree (f i) ≤ n) : natDegree (∑ i ∈ s, f i) ≤ n`
- 137 `natDegree_prod_le : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree`
- 146 `degree_prod_le : (∏ i ∈ s, f i).degree ≤ ∑ i ∈ s, (f i).degree`
- 200 `natDegree_prod' (h : (∏ i ∈ s, (f i).leadingCoeff) ≠ 0) : (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree`
- 217 `natDegree_prod_of_monic (h : ∀ i ∈ s, (f i).Monic) : (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree`
- 367 `natDegree_prod (h : ∀ i ∈ s, f i ≠ 0) : (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree` (no zero divisors)

Others: `M:Mathlib/Algebra/Polynomial/Degree/Operations.lean:328` `natDegree_mul' (h : leadingCoeff p * leadingCoeff q ≠ 0) : natDegree (p * q) = natDegree p + natDegree q`;
`:760` `natDegree_X_sub_C (x : R) : (X - C x).natDegree = 1`; `:767` `degree_X_pow_sub_C (hn : 0 < n) (a : R) : ((X : R[X]) ^ n - C a).degree = n`;
`:770` `natDegree_X_pow_sub_C (a : R) : (X ^ n - C a).natDegree = n`; `:804` `X_pow_sub_C_ne_zero {n : ℕ} (hn : 0 < n) (a : R) : (X : R[X]) ^ n - C a ≠ 0`; `:808` `X_sub_C_ne_zero (r : R) : X - C r ≠ 0`;
`M:Mathlib/Algebra/Polynomial/Degree/Lemmas.lean:33` `natDegree_comp_le : natDegree (p.comp q) ≤ natDegree p * natDegree q`, `:88` `natDegree_C_mul_le (a : R) (f : R[X]) : (C a * f).natDegree ≤ f.natDegree`, `:372` `natDegree_comp`;
`M:Mathlib/Algebra/Polynomial/Monic.lean:138` `Monic.natDegree_mul`, `:151` `Monic.natDegree_mul' (hp : p.Monic) (hq : q ≠ 0)`, `:200` `Monic.natDegree_pow`;
`M:Mathlib/Algebra/Polynomial/Derivative.lean:181` `natDegree_derivative_le (p : R[X]) : p.derivative.natDegree ≤ p.natDegree - 1`.

The `compute_degree` / `monicity` tactics exist in Mathlib (`M:Mathlib/Tactic/ComputeDegree.lean`) and
discharge goals of the form `natDegree (explicit expression) ≤ d` — useful for the degree bookkeeping
of the quotient identity (gate degree × (n−1) etc.).

### 2.6 `Polynomial.eval` as a ring homomorphism

File `M:Mathlib/Algebra/Polynomial/Eval/Defs.lean`:

- 282 `eval_C : (C a).eval x = a`; 294 `eval_X : X.eval x = x`; 306 `eval_add`; 609 `eval_mul` (commutative semiring);
  621 `eval_pow (n : ℕ) : (p ^ n).eval x = p.eval x ^ n`; 757 `eval_neg`; 761 `eval_sub`;
  347 `eval_finsetSum (s : Finset ι) (g : ι → R[X]) (x : R) : …`; 670 `eval_prod {ι : Type*} (s : Finset ι) (p : ι → R[X]) (x : R) : …`;
  660 `eval_list_prod`; 665 `eval_multiset_prod`; 625 `eval_comp : (p.comp q).eval x = p.eval (q.eval x)`;
  698 `eval_geom_sum`.
- 613 `def evalRingHom : R → R[X] →+* R`; 617 `coe_evalRingHom (r : R) : (evalRingHom r : R[X] → R) = eval r`.

`eval_comp` with `q = C ω * X` is how a rotation `p(ω·X)` is expressed on polynomials
(`(p.comp (C ω * X)).eval x = p.eval (ω * x)`), needed for the shifted columns of the permutation,
LogUp and trash arguments.

---

## 3. Lagrange interpolation

File `M:Mathlib/LinearAlgebra/Lagrange.lean`, namespace `Lagrange`; `{F : Type*} [Field F] {ι : Type*} [DecidableEq ι]`,
`{s : Finset ι} {v : ι → F}`.

### 3.1 Definitions

```lean
-- :146
def basisDivisor (x y : F) : F[X] := C (x - y)⁻¹ * (X - C y)
-- :198
protected def basis (s : Finset ι) (v : ι → F) (i : ι) : F[X] :=
  ∏ j ∈ s.erase i, basisDivisor (v i) (v j)
-- :298
@[simps]
def interpolate (s : Finset ι) (v : ι → F) : (ι → F) →ₗ[F] F[X] where
  toFun r := ∑ i ∈ s, C (r i) * Lagrange.basis s v i
  …
-- :537   (only [CommRing R])
def nodal (s : Finset ι) (v : ι → R) : R[X] := ∏ i ∈ s, (X - C (v i))
-- :632
def nodalWeight (s : Finset ι) (v : ι → F) (i : ι) := ∏ j ∈ s.erase i, (v i - v j)⁻¹
```

### 3.2 Basis at nodes, degree, partition of unity

- 226 `eval_basis_self (hvs : Set.InjOn v s) (hi : i ∈ s) : (Lagrange.basis s v i).eval (v i) = 1`
- 235 `eval_basis_of_ne (hij : i ≠ j) (hj : j ∈ s) : (Lagrange.basis s v i).eval (v j) = 0`
- 240 `natDegree_basis (hvs : Set.InjOn v s) (hi : i ∈ s) : (Lagrange.basis s v i).natDegree = #s - 1`
- 251 `degree_basis (hvs : Set.InjOn v s) (hi : i ∈ s) : (Lagrange.basis s v i).degree = ↑(#s - 1)`
- 255 `sum_basis (hvs : Set.InjOn v s) (hs : s.Nonempty) : ∑ j ∈ s, Lagrange.basis s v j = 1`
- 219 `basis_ne_zero (hvs : Set.InjOn v s) (hi : i ∈ s) : Lagrange.basis s v i ≠ 0`

### 3.3 Interpolant: values, degree, uniqueness

- 318 `eval_interpolate_at_node (hvs : Set.InjOn v s) (hi : i ∈ s) : eval (v i) (interpolate s v r) = r i`
- 325 `degree_interpolate_le (hvs : Set.InjOn v s) : (interpolate s v r).degree ≤ ↑(#s - 1)`
- 335 `degree_interpolate_lt (hvs : Set.InjOn v s) : (interpolate s v r).degree < #s`
- 357 `interpolate_eq_iff_values_eq_on (hvs : Set.InjOn v s) : interpolate s v r = interpolate s v r' ↔ ∀ i ∈ s, r i = r' i`
- 361 `eq_interpolate {f : F[X]} (hvs : Set.InjOn v s) (degree_f_lt : f.degree < #s) : f = interpolate s v fun i => f.eval (v i)`
- 366 `eq_interpolate_of_eval_eq {f : F[X]} (hvs : Set.InjOn v s) (degree_f_lt : f.degree < #s) (eval_f : ∀ i ∈ s, f.eval (v i) = r i) : f = interpolate s v r`
- 374 **uniqueness / characteristic property**:
  ```lean
  theorem eq_interpolate_iff {f : F[X]} (hvs : Set.InjOn v s) :
      (f.degree < #s ∧ ∀ i ∈ s, eval (v i) f = r i) ↔ f = interpolate s v r
  ```
- 383 `def funEquivDegreeLT (hvs : Set.InjOn v s) : degreeLT F #s ≃ₗ[F] s → F` (evaluation on the nodes
  is a linear isomorphism from polynomials of degree `< #s`) — the "column ↔ polynomial" dictionary for
  PLONKish witness columns over the domain `H`.
- 452 `interpolate_eq_sum : interpolate s v r = ∑ i ∈ s, C (r i / ∏ j ∈ s.erase i, (v i - v j)) * (∏ j ∈ s.erase i, (X - C (v j)))`
- 507 `Polynomial.exists_eval_eq_iff {ι : Type*} [Finite ι] (x y : ι → F) : (∃ q : F[X], ∀ i, q.eval (x i) = y i) ↔ ∀ i j, x i = x j → y i = y j`

### 3.4 Nodal polynomial

- 548 `natDegree_nodal [Nontrivial R] : (nodal s v).natDegree = #s`; 559 `degree_nodal`; 552 `nodal_ne_zero`; 562 `nodal_monic`
- 565 `eval_nodal {x : R} : (nodal s v).eval x = ∏ i ∈ s, (x - v i)`
- 568 `eval_nodal_at_node {i : ι} (hi : i ∈ s) : eval (v i) (nodal s v) = 0`
- 572 `eval_nodal_not_at_node [Nontrivial R] [NoZeroDivisors R] {x : R} (hx : ∀ i ∈ s, x ≠ v i) : eval x (nodal s v) ≠ 0`
- 577 `nodal_eq_mul_nodal_erase [DecidableEq ι] {i : ι} (hi : i ∈ s) : nodal s v = (X - C (v i)) * nodal (s.erase i) v`
- 581 `X_sub_C_dvd_nodal (v : ι → R) {i : ι} (hi : i ∈ s) : X - C (v i) ∣ nodal s v`
- 589 `derivative_nodal [DecidableEq ι] : derivative (nodal s v) = ∑ i ∈ s, nodal (s.erase i) v`
- 599 `eval_nodal_derivative_eval_node_eq [DecidableEq ι] {i : ι} (hi : i ∈ s) : eval (v i) (derivative (nodal s v)) = eval (v i) (nodal (s.erase i) v)`
- 605 `nodal_subgroup_eq_X_pow_card_sub_one` (quoted in §2.2)

### 3.5 Barycentric forms (present)

- 635 `nodalWeight_eq_eval_nodal_erase_inv : nodalWeight s v i = (eval (v i) (nodal (s.erase i) v))⁻¹`
- 644 `nodalWeight_eq_eval_derivative_nodal (hi : i ∈ s) : nodalWeight s v i = (eval (v i) (Polynomial.derivative (nodal s v)))⁻¹`
- 648 `nodalWeight_ne_zero (hvs : Set.InjOn v s) (hi : i ∈ s) : nodalWeight s v i ≠ 0`
- 663 `basis_eq_prod_sub_inv_mul_nodal_div (hi : i ∈ s) : Lagrange.basis s v i = C (nodalWeight s v i) * (nodal s v / (X - C (v i)))`
- 668 `eval_basis_not_at_node (hi : i ∈ s) (hxi : x ≠ v i) : eval x (Lagrange.basis s v i) = eval x (nodal s v) * (nodalWeight s v i * (x - v i)⁻¹)`
- 679 first barycentric form:
  ```lean
  theorem eval_interpolate_not_at_node (hx : ∀ i ∈ s, x ≠ v i) :
      eval x (interpolate s v r) =
        eval x (nodal s v) * ∑ i ∈ s, nodalWeight s v i * (x - v i)⁻¹ * r i
  ```
- 693 second barycentric form:
  ```lean
  theorem eval_interpolate_not_at_node' (hvs : Set.InjOn v s) (hx : ∀ i ∈ s, x ≠ v i) :
      eval x (interpolate s v r) =
        (∑ i ∈ s, nodalWeight s v i * (x - v i)⁻¹ * r i) /
          ∑ i ∈ s, nodalWeight s v i * (x - v i)⁻¹
  ```

### 3.6 Specialisation to roots of unity (CompPoly, transitive dependency; no `sorry`)

`C:CompPoly/ToMathlib/Polynomial/CosetLagrange.lean`, namespace `Polynomial`, `[Field F]`:

```lean
-- :66
theorem nodalWeight_rootsOfUnityCoset {s ω : F} {n : ℕ} (hω : IsPrimitiveRoot ω n)
    (hn : (n : F) ≠ 0) (hs : s ≠ 0) (i : Fin n) :
    nodalWeight univ (rootsOfUnityCoset s ω n) i = rootsOfUnityCoset s ω n i / (n * s ^ n)
-- :84
theorem eval_basis_rootsOfUnityCoset {s ω x : F} {n : ℕ} (hω : IsPrimitiveRoot ω n)
    (hn : (n : F) ≠ 0) (hs : s ≠ 0) (i : Fin n) (hx : x ≠ rootsOfUnityCoset s ω n i) :
    (Lagrange.basis univ (rootsOfUnityCoset s ω n) i).eval x =
      (x ^ n - s ^ n) *
        (rootsOfUnityCoset s ω n i / (n * s ^ n) * (x - rootsOfUnityCoset s ω n i)⁻¹)
-- :99
theorem interpolate_rootsOfUnityCoset_periodic {s ω : F} {p m : ℕ} [NeZero p]
    (hω : IsPrimitiveRoot ω (p * m)) (hs : s ≠ 0) (hm : 0 < m) (g : Fin p → F) :
    interpolate univ (rootsOfUnityCoset s ω (p * m)) (fun i => g (Fin.ofNat p i)) =
      (interpolate univ (rootsOfUnityCoset (s ^ m) (ω ^ m) p) g).comp (X ^ m)
```

With `s = 1`, `eval_basis_rootsOfUnityCoset` is the halo2 formula
`L_i(x) = (x^n − 1)·ω^i / (n·(x − ω^i))`. This is the exact mathematical counterpart of the
Reference verifier's Lagrange evaluations (`l_0`, `l_last`, `l_blind`, public-input Lagrange values) —
see §8 for the local lemmas that already connect the executable code to `Lagrange.basis`.


---

## 4. Multisets and products

### 4.1 `∏ (X − C a)` over a multiset determines the multiset

`M:Mathlib/Algebra/Polynomial/Basic.lean:1048`
```lean
/-- The map sending a collection of roots into a polynomial, as a morphism. -/
@[simps] def ofMultiset [CommRing R] : AddChar (Multiset R) R[X] where
  toFun s := (s.map (fun a ↦ X - C a)).prod
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp
```
`M:Mathlib/Algebra/Polynomial/Roots.lean` (`[CommRing R] [IsDomain R]`):

- 333 `@[simp] theorem roots_multiset_prod_X_sub_C (s : Multiset R) : (s.map fun a => X - C a).prod.roots = s`
- 326 `theorem roots_prod_X_sub_C (s : Finset R) : (s.prod fun a => X - C a).roots = s.val`
- 341 `theorem roots_ofMultiset (s : Multiset R) : (ofMultiset s).roots = s`
- 349 **`theorem ofMultiset_injective : Function.Injective (ofMultiset (R := R))`** — this *is* "equal
  products of `(X − C a)` over two multisets ⇒ equal multisets".
- 816 `monic_multisetProd_X_sub_C (s : Multiset R) : Monic (s.map fun a => X - C a).prod`
- `M:Mathlib/Algebra/Polynomial/BigOperators.lean:329`
  `lemma natDegree_multiset_prod_X_sub_C_eq_card (s : Multiset R) : (s.map (X - C ·)).prod.natDegree = Multiset.card s`.

Evaluated (challenge) form — **not in Mathlib**, but a short corollary: for multisets `s t` with
`card s, card t ≤ n` and `s ≠ t`, `p := ofMultiset s − ofMultiset t ≠ 0` (by `ofMultiset_injective`),
`p.natDegree ≤ n` (`natDegree_sub_le` + `natDegree_multiset_prod_X_sub_C_eq_card`; in fact `≤ n − 1`
when `card s = card t`, both being monic of the same degree), so by
`Polynomial.card_eval_zero_le_natDegree` (CompPoly, §1.4)
`#{γ ∈ S | ∏_{a∈s}(γ − a) = ∏_{b∈t}(γ − b)} ≤ n` for any finset `S`. `eval` of the product is
`eval_multiset_prod` (`M:…/Eval/Defs.lean:665`). See gap G3.

### 4.2 `Polynomial.roots` of products, root multiplicity

`M:Mathlib/Algebra/Polynomial/Roots.lean`:

- 194 `theorem roots_mul {p q : R[X]} (hpq : p * q ≠ 0) : (p * q).roots = p.roots + q.roots`
- 199 `theorem roots.le_of_dvd (h : q ≠ 0) : p ∣ q → roots p ≤ roots q`
- 211 `@[simp] theorem roots_X_sub_C (r : R) : roots (X - C r) = {r}`
- 223 `@[simp] theorem roots_C (x : R) : (C x).roots = 0`
- 297 `theorem roots_multiset_prod (m : Multiset R[X]) : (0 : R[X]) ∉ m → m.prod.roots = m.bind roots`
- 301 `theorem roots_prod {ι : Type*} (f : ι → R[X]) (s : Finset ι) : s.prod f ≠ 0 → (s.prod f).roots = s.val.bind fun i => roots (f i)`
- 307 `@[simp] theorem roots_pow (p : R[X]) (n : ℕ) : (p ^ n).roots = n • p.roots`
- 360 `theorem roots_eq_of_degree_le_card_of_ne_zero {S : Finset R} (hS : ∀ x ∈ S, p.eval x = 0) (hcard : p.degree ≤ S.card) (hp : p ≠ 0) : p.roots = S.val`
- 828 `theorem prod_multiset_root_eq_finset_root [DecidableEq R] : (p.roots.map fun a => X - C a).prod = p.roots.toFinset.prod fun a => (X - C a) ^ rootMultiplicity a p`
- 856 `theorem exists_prod_multiset_X_sub_C_mul (p : R[X]) : ∃ q, (p.roots.map fun a => X - C a).prod * q = p ∧ Multiset.card p.roots + q.natDegree = p.natDegree ∧ q.roots = 0`
- 884 `theorem prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hp : p.Monic) (hroots : Multiset.card p.roots = p.natDegree) : (p.roots.map fun a => X - C a).prod = p`

`rootMultiplicity` (`M:Mathlib/Algebra/Polynomial/Div.lean`, `[CommRing R]`):

- 502 `def rootMultiplicity (a : R) (p : R[X]) : ℕ` ("The largest power of `X - C a` which divides `p`.")
- 516 `theorem rootMultiplicity_eq_multiplicity [DecidableEq R] (p : R[X]) (a : R) : rootMultiplicity a p = if p = 0 then 0 else multiplicity (X - C a) p`
- 532 `@[simp] theorem rootMultiplicity_C (r a : R) : rootMultiplicity a (C r) = 0`
- 542 `theorem pow_rootMultiplicity_dvd (p : R[X]) (a : R) : (X - C a) ^ rootMultiplicity a p ∣ p`
- 662 `theorem rootMultiplicity_eq_zero {p : R[X]} {x : R} (h : ¬IsRoot p x) : rootMultiplicity x p = 0`
- 666 `@[simp] theorem rootMultiplicity_pos' {p : R[X]} {x : R} : 0 < rootMultiplicity x p ↔ p ≠ 0 ∧ IsRoot p x`
- 670 `theorem rootMultiplicity_pos {p : R[X]} (hp : p ≠ 0) {x : R} : 0 < rootMultiplicity x p ↔ IsRoot p x`

`M:Mathlib/Algebra/Polynomial/RingDivision.lean`:

- 177 `theorem rootMultiplicity_X_sub_C_pow [Nontrivial R] (a : R) (n : ℕ) : rootMultiplicity a ((X - C a) ^ n) = n`
- 182 `theorem rootMultiplicity_X_sub_C_self [Nontrivial R] {x : R} : rootMultiplicity x (X - C x) = 1`
- 186 `theorem rootMultiplicity_X_sub_C [Nontrivial R] [DecidableEq R] {x y : R} : rootMultiplicity x (X - C y) = if x = y then 1 else 0`
- 306 `theorem rootMultiplicity_mul {p q : R[X]} {x : R} (hpq : p * q ≠ 0) : rootMultiplicity x (p * q) = rootMultiplicity x p + rootMultiplicity x q`

`M:Mathlib/Algebra/Polynomial/Roots.lean:96` `count_roots` (§1.3) links the two:
`p.roots.count a = rootMultiplicity a p`.

Derivative vs multiplicity (`M:Mathlib/Algebra/Polynomial/FieldDivision.lean`, `[CommRing R]`):

- 42 `rootMultiplicity_sub_one_le_derivative_rootMultiplicity_of_ne_zero (p : R[X]) (t : R) (hnezero : derivative p ≠ 0) : p.rootMultiplicity t - 1 ≤ p.derivative.rootMultiplicity t`
- 48 `derivative_rootMultiplicity_of_root_of_mem_nonZeroDivisors {p : R[X]} {t : R} (hpt : Polynomial.IsRoot p t) (hnzd : (p.rootMultiplicity t : R) ∈ nonZeroDivisors R) : (derivative p).rootMultiplicity t = p.rootMultiplicity t - 1`
  — the characteristic-aware statement (the hypothesis is "the multiplicity is not a zero divisor in
  `R`", i.e. `char ∤ multiplicity` in a field), usable in `ZMod p`. The `[CharZero R]` variants
  (`derivative_rootMultiplicity_of_root`, line 155) are **not** usable over a prime field.
- 134 `one_lt_rootMultiplicity_iff_isRoot {p : R[X]} {t : R} (h : p ≠ 0) : 1 < p.rootMultiplicity t ↔ p.IsRoot t ∧ (derivative p).IsRoot t`

### 4.3 Grand products and telescoping

`M:Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean` (namespace `Finset`):

- 560 `@[to_additive] theorem prod_range_succ (f : ℕ → M) (n : ℕ) : (∏ x ∈ range (n + 1), f x) = (∏ x ∈ range n, f x) * f n`
  (additive: `Finset.sum_range_succ`)
- 555 `prod_range_succ_comm`; 565 `prod_range_succ' (f : ℕ → M) : ∀ n : ℕ, (∏ k ∈ range (n + 1), f k) = (∏ k ∈ range n, f (k + 1)) * f 0`
- 580 `prod_range_add`; 587 `prod_range_one`
- 651 **`prod_range_induction`** (`[CommMonoid M]`; additive `Finset.sum_range_induction`):
  ```lean
  theorem prod_range_induction (f s : ℕ → M) (base : s 0 = 1)
      (n : ℕ) (step : ∀ k < n, s (k + 1) = s k * f k) :
      ∏ k ∈ Finset.range n, f k = s n
  ```
- 928 `lemma prod_range_div (f : ℕ → G) (n : ℕ) : (∏ i ∈ range n, f (i + 1) / f i) = f n / f 0` (`[CommGroup G]`; additive `Finset.sum_range_sub`)
- 935 `lemma prod_range_div' (f : ℕ → G) (n : ℕ) : (∏ i ∈ range n, f i / f (i + 1)) = f 0 / f n` (additive `Finset.sum_range_sub'`)
- 942 `lemma eq_prod_range_div (f : ℕ → G) (n : ℕ) : f n = f 0 * ∏ i ∈ range n, f (i + 1) / f i` (additive `Finset.eq_sum_range_sub`)
- 310 `prod_mul_distrib : ∏ x ∈ s, f x * g x = (∏ x ∈ s, f x) * ∏ x ∈ s, g x`
- 623 `prod_multiset_map_count [DecidableEq ι] (s : Multiset ι) {M : Type*} [CommMonoid M] (f : ι → M) : (s.map f).prod = ∏ m ∈ s.toFinset, f m ^ s.count m`
  (its `to_additive` twin `Finset.sum_multiset_map_count` — name confirmed by its use at
  `M:Mathlib/Analysis/Complex/Polynomial/GaussLucas.lean:86` — turns "sum over rows" into "sum over
  distinct values weighted by multiplicity"; needed for LogUp).
- 730 `prod_comp [DecidableEq κ] (f : κ → M) (g : ι → κ) : …`

`M:Mathlib/Algebra/BigOperators/Intervals.lean`: 213 `prod_range_succ_div_prod`, 217 `prod_range_succ_div_top` (`[CommGroup M]`),
60 `prod_Ico_consecutive`, 83 `prod_range_mul_prod_Ico`.
`M:Mathlib/Algebra/BigOperators/Group/Finset/Defs.lean`: 674 `prod_inv_distrib`, 678 `prod_div_distrib`, 457 `prod_bij`, 478 `prod_bij'`, 349 `prod_eq_multiset_prod`.
`M:Mathlib/Data/Fintype/BigOperators.lean:229` `Fin.prod_univ_eq_prod_range [CommMonoid α] (f : ℕ → α) (n : ℕ) : …`.
The additive names `Finset.sum_range_sub`, `Finset.sum_range_sub'`, `Finset.eq_sum_range_sub`,
`Finset.sum_range_succ_sub_sum`, `sum_range_induction` are confirmed by their uses elsewhere in
Mathlib (e.g. `M:Mathlib/Probability/Martingale/Centering.lean:105,164`,
`M:Mathlib/Analysis/SpecialFunctions/Stirling.lean:130`, `M:Mathlib/Probability/BorelCantelli.lean:89`).

**Caveat.** The `prod_range_div` family is stated in a `CommGroup`; a field is only a
`GroupWithZero`, and no `GroupWithZero` telescoping lemma was found (searched `prod_range_div₀`,
`telescop` under `Algebra/BigOperators`, `Algebra/GroupWithZero`, `Algebra/Field`). For the
permutation grand product use the **division-free** route, which is also what the verifier's
identity says: from `z(ω^{k+1})·den_k = z(ω^k)·num_k` for all `k < n` derive by induction
(`prod_range_succ`) `z(ω^n)·∏_{k<n} den_k = z(1)·∏_{k<n} num_k`. With `z(1) = 1` and `ω^n = 1` this
gives `∏ den = ∏ num` *without any non-vanishing assumption*. For LogUp the sum version
`Finset.sum_range_sub` (additive commutative group — a field qualifies) applies directly:
`∑_{k<n} (φ(ω^{k+1}) − φ(ω^k)) = φ(ω^n) − φ(1)`. (In halo2 the last rows are blinding rows, so the
ranges are `k < u` with `u = n − (blinding + 1)` and the boundary conditions are on `l_0` and
`l_last`; the algebra is identical.)

Multiset basics used above: `M:Mathlib/Data/Multiset/Count.lean:184`
`theorem Multiset.ext {s t : Multiset α} : s = t ↔ ∀ a, count a s = count a t`;
`M:Mathlib/Data/Multiset/Filter.lean:321` `count_map`;
`M:Mathlib/Algebra/BigOperators/Group/Multiset/Basic.lean:113` `prod_map_mul`, `:195` `prod_map_div`, `:87` `prod_hom`.

### 4.4 The two-challenge permutation fingerprint already exists in ArkLib

`A:ArkLib/Data/Polynomial/PermutationFingerprint.lean` (no `sorry`; `{U R : Type*} [Fintype U] [CommRing R]`):

```lean
-- :32
def fingerprint (W : U → R) (ι : U ↪ R) (σ : Equiv.Perm U) (β γ : R) : R :=
  (∏ u, (W u + β * ι u + γ)) - ∏ u, (W u + β * ι (σ u) + γ)
-- :37
noncomputable def polynomial (W : U → R) (ι : U ↪ R) (σ : Equiv.Perm U) :
    MvPolynomial (Fin 2) R :=
  (∏ u, (C (W u) + X 0 * C (ι u) + X 1)) -
    ∏ u, (C (W u) + X 0 * C (ι (σ u)) + X 1)
-- :44
theorem eval_polynomial (W : U → R) (ι : U ↪ R) (σ : Equiv.Perm U) (r : Fin 2 → R) :
    eval r (polynomial W ι σ) = fingerprint W ι σ (r 0) (r 1)
-- :50   (the verifier-side completeness direction)
theorem products_eq_of_invariant (W : U → R) (ι : U ↪ R) (σ : Equiv.Perm U)
    (hW : W ∘ σ = W) (β γ : R) :
    (∏ u, (W u + β * ι u + γ)) = ∏ u, (W u + β * ι (σ u) + γ)
-- :72
theorem totalDegree_polynomial_le (W : U → R) (ι : U ↪ R) (σ : Equiv.Perm U) :
    (polynomial W ι σ).totalDegree ≤ Fintype.card U - 1
-- :81   ({F} [Field F])
theorem invariant_of_polynomial_eq_zero (W : U → F) (ι : U ↪ F) (σ : Equiv.Perm U)
    (h : polynomial W ι σ = 0) : W ∘ σ = W
-- :112
theorem polynomial_ne_zero (W : U → F) (ι : U ↪ F) (σ : Equiv.Perm U)
    (hW : W ∘ σ ≠ W) : polynomial W ι σ ≠ 0
-- :117
theorem invariant_iff_fingerprint_eq_zero (W : U → F) (ι : U ↪ F) (σ : Equiv.Perm U) :
    W ∘ σ = W ↔ ∀ β γ, fingerprint W ι σ β γ = 0
-- :146  ({F : Type} [Field F] [Fintype F] [SampleableType F]; whole-field uniform (β,γ) only)
theorem prob_fingerprint_eq_zero_le (W : U → F) (ι : U ↪ F) (σ : Equiv.Perm U)
    (hW : W ∘ σ ≠ W) :
    Pr{let r ← $ᵗ (F × F)}[fingerprint W ι σ r.1 r.2 = 0] ≤
      (((Fintype.card U - 1 : ℕ) : ℝ≥0) / Fintype.card F : ℝ≥0)
```
and `A:ArkLib/Data/Polynomial/PermutationFingerprintDegree.lean:60`
`totalDegree_sub_permuted_prod_le [Fintype U] (W labels : U → R) (σ : Equiv.Perm U) : (… ).totalDegree ≤ Fintype.card U - 1`.

Instantiation for halo2: `U := Fin m × Fin n` (permutation columns × rows), `ι (i, j) := δ^i · ω^j`
(injectivity of `ι` is a hypothesis on the domain constants — it belongs in `KeyOf`), `W (i, j) :=`
value of column `i` at row `j`, `σ` the copy-constraint permutation. `W ∘ σ = W` is precisely
"all copy constraints hold". For **truncated** challenges the probability lemma (`:146`) does not
apply, but the counting form follows from `polynomial_ne_zero`, `totalDegree_polynomial_le`
and `MvPolynomial.card_filter_eval_eq_zero_le` (§1.2) with `n = 1`:
`#{(β, γ) ∈ S × S | fingerprint W ι σ β γ = 0} ≤ (|U| − 1)·|S|`. For different challenge sets
`S_β ≠ S_γ` use `schwartz_zippel_counting` (§1.2). This is gap G4 (small).

Note the `(|U| − 1)` numerator: ArkLib already proves the top-degree cancellation that makes the
bound `(m·n − 1)/|F|` rather than `m·n/|F|`. Whether the Reference verifier's permutation argument
(chunked into several grand-product polynomials, with blinding rows) matches this exact product
shape must be checked against `W/formal/Midfall/Reference/Exec/Permutation.lean` (not done here).

---

## 5. Rational functions, partial fractions, logarithmic derivatives, characteristic

### 5.1 `RatFunc`

`M:Mathlib/FieldTheory/RatFunc/Defs.lean:66`
```lean
structure RatFunc [CommRing K] : Type u where ofFractionRing ::
  toFractionRing : FractionRing K[X]
```
with scoped notation `K⟮X⟯` (line 70). `M:Mathlib/FieldTheory/RatFunc/Basic.lean`:
466 `instance instField [IsDomain K] : Field K⟮X⟯`; 604 `theorem algebraMap_injective : Function.Injective (algebraMap K[X] K⟮X⟯)`;
660 `instance : IsFractionRing K[X] K⟮X⟯`; 675 `theorem algebraMap_ne_zero {x : K[X]} (hx : x ≠ 0) : algebraMap K[X] K⟮X⟯ x ≠ 0`;
880 `def num`, 922 `def denom`, 932 `monic_denom`, 964 `num_div_denom`, 978 `isCoprime_num_denom`.
`M:Mathlib/FieldTheory/RatFunc/AsPolynomial.lean`: 51 `def C : K →+* K⟮X⟯`, 73 `def X : K⟮X⟯`,
145 `def eval (f : K →+* L) (a : L) (p : K⟮X⟯) : L := (num p).eval₂ f a / (denom p).eval₂ f a`,
183 `eval_add` and 202 `eval_mul` (both **conditional** on non-vanishing denominators),
263 `lemma transcendental_X : Transcendental K (X : K⟮X⟯)`.

**Recommendation:** avoid `RatFunc.eval` in the LogUp proof. It is defined through `num`/`denom`
(the reduced fraction) and is additive/multiplicative only under side conditions. Either (a) use
`RatFunc F` purely as *a field containing `F[X]`* (the partial-fraction lemmas below need nothing
else), or, better, (b) never leave `F[X]`, by clearing denominators (5.2, the `…_mul_prod_unique`
form).

### 5.2 Partial fraction decomposition — existence **and uniqueness** are in Mathlib

`M:Mathlib/Algebra/Polynomial/PartialFractions.lean` (513 lines; `variable {R : Type*} [CommRing R]`, namespace `Polynomial`).

Denominator-cleared forms (pure `R[X]`):
```lean
-- :150
theorem eq_quo_mul_prod_add_sum_rem_mul_prod [Nontrivial R] {ι : Type*} [DecidableEq ι]
    {s : Finset ι} (f : R[X]) {g : ι → R[X]} (hg : ∀ i ∈ s, (g i).Monic)
    (hgg : Set.Pairwise s fun i j => IsCoprime (g i) (g j)) :
    ∃ (q : R[X]) (r : ι → R[X]),
      (∀ i ∈ s, (r i).degree < (g i).degree) ∧
      f = q * (∏ i ∈ s, g i) + ∑ i ∈ s, r i * ∏ k ∈ s.erase i, g k
-- :196
theorem quo_mul_prod_add_sum_rem_mul_prod_unique {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {g : ι → R[X]} (hg : ∀ i ∈ s, (g i).Monic)
    (hgg : Set.Pairwise s fun i j => IsCoprime (g i) (g j))
    {q₁ q₂ : R[X]} {r₁ r₂ : ι → R[X]}
    (hr₁ : ∀ i ∈ s, (r₁ i).degree < (g i).degree) (hr₂ : ∀ i ∈ s, (r₂ i).degree < (g i).degree)
    (hf : q₁ * (∏ i ∈ s, g i) + ∑ i ∈ s, r₁ i * (∏ k ∈ s.erase i, g k) =
      q₂ * (∏ i ∈ s, g i) + ∑ i ∈ s, r₂ i * (∏ k ∈ s.erase i, g k)) :
    q₁ = q₂ ∧ ∀ i ∈ s, r₁ i = r₂ i
```
Field-of-fractions forms (`variable (K : Type*) [Field K] [Algebra R[X] K] [FaithfulSMul R[X] K]`,
line 412; `K := RatFunc F` qualifies):
```lean
-- :423
theorem div_prod_eq_quo_add_sum_rem_div (f : R[X]) {ι : Type*} {g : ι → R[X]} {s : Finset ι}
    (hg : ∀ i ∈ s, (g i).Monic) (hcop : Set.Pairwise ↑s fun i j => IsCoprime (g i) (g j)) :
    ∃ (q : R[X]) (r : ι → R[X]),
      (∀ i ∈ s, (r i).degree < (g i).degree) ∧
        ((↑f : K) / ∏ i ∈ s, ↑(g i)) = ↑q + ∑ i ∈ s, (r i : K) / (g i : K)
-- :445
theorem quo_add_sum_rem_div_unique {ι : Type*} {g : ι → R[X]} {s : Finset ι}
    (hg : ∀ i ∈ s, (g i).Monic) (hcop : Set.Pairwise ↑s fun i j => IsCoprime (g i) (g j))
    {q₁ q₂ : R[X]} {r₁ r₂ : ι → R[X]}
    (hr₁ : ∀ i ∈ s, (r₁ i).degree < (g i).degree)
    (hr₂ : ∀ i ∈ s, (r₂ i).degree < (g i).degree)
    (hf : ↑q₁ + ∑ i ∈ s, (r₁ i : K) / (g i : K) = ↑q₂ + ∑ i ∈ s, (r₂ i : K) / (g i : K)) :
    q₁ = q₂ ∧ ∀ i ∈ s, r₁ i = r₂ i
```
Also present: power versions `eq_quo_mul_prod_pow_add_sum_rem_mul_prod_pow` (:263),
`quo_mul_prod_pow_add_sum_rem_mul_prod_pow_unique` (:293),
`mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse` (:339), `quo_add_sum_rem_mul_pow_inverse_unique` (:376),
two-denominator `div_eq_quo_add_rem_div_add_rem_div` (:473), `quo_add_rem_div_add_rem_div_unique` (:490).

**Use for LogUp.** With `ι := F`, `s : Finset F` the set of all values that occur (in the inputs or
the table), `g a := X − C a` (monic by `monic_X_sub_C`, pairwise coprime by
`isCoprime_X_sub_C_of_isUnit_sub`, §2.3), `r₁ a := C (m₁ a)`, `r₂ a := C (m₂ a)` (degree `≤ 0 < 1`),
`q₁ = q₂ = 0`: an identity `∑_{a∈s} m₁(a)/(X − a) = ∑_{a∈s} m₂(a)/(X − a)` in `RatFunc F` (or its
denominator-cleared polynomial form) gives `C (m₁ a) = C (m₂ a)`, hence `m₁ a = m₂ a` in `F`
(`C_inj`). No characteristic assumption is needed at this step.

### 5.3 Linear independence of the `1/(X − a)`

`M:Mathlib/RingTheory/Algebraic/LinearIndependent.lean:28`
```lean
theorem Transcendental.linearIndependent_sub_inv
    {F E : Type*} [Field F] [Field E] [Algebra F E] {x : E} (H : Transcendental F x) :
    LinearIndependent F fun a ↦ (x - algebraMap F E a)⁻¹
```
Combined with `RatFunc.transcendental_X` (§5.1) it yields linear independence over `F` of
`{(X − C a)⁻¹ | a ∈ F}` in `RatFunc F`. This is an alternative (and shorter) route to the LogUp
uniqueness of 5.2: `∑_a (m₁ a − m₂ a)·(X − a)⁻¹ = 0 ⇒ ∀ a, m₁ a = m₂ a`
(`linearIndependent_iff'`). Either route works; 5.2 in denominator-cleared form avoids `RatFunc`
entirely and matches the verifier's identity (which is itself denominator-cleared).

### 5.4 Derivatives and logarithmic derivative

`M:Mathlib/Algebra/Polynomial/Derivative.lean` (`[CommSemiring R]` unless noted):

- 228 `theorem derivative_mul {f g : R[X]} : derivative (f * g) = derivative f * g + f * derivative g`
- 623
  ```lean
  theorem derivative_prod [DecidableEq ι] {s : Multiset ι} {f : ι → R[X]} :
      derivative (Multiset.map f s).prod =
        (Multiset.map (fun i => (Multiset.map f (s.erase i)).prod * derivative (f i)) s).sum
  ```
- 639 `theorem derivative_prod_finset [DecidableEq ι] {s : Finset ι} {f : ι → R[X]} : derivative (∏ b ∈ s, f b) = ∑ a ∈ s, (∏ b ∈ s.erase a, f b) * derivative (f a)`
- 661 `theorem derivative_X_sub_C (c : R) : derivative (X - C c) = 1`
- 698 `theorem eval_multiset_prod_X_sub_C_derivative [DecidableEq R] {S : Multiset R} {r : R} (hr : r ∈ S) : eval r (derivative (Multiset.map (fun a => X - C a) S).prod) = (Multiset.map (fun a => r - a) (S.erase r)).prod`
- 706 `theorem derivative_X_sub_C_pow (c : R) (m : ℕ) : derivative ((X - C c) ^ m) = C (m : R) * (X - C c) ^ (m - 1)`
- 100 `derivative_X_pow (n : ℕ) : derivative (X ^ n : R[X]) = C (n : R) * X ^ (n - 1)`, 112 `derivative_C`, 132 `derivative_sum`, 499 `derivative_pow`, 605 `derivative_comp`
- `M:Mathlib/LinearAlgebra/Lagrange.lean:589` `derivative_nodal` (§3.4)

`logDeriv`:

- `M:Mathlib/Analysis/Calculus/LogDeriv.lean:31` `def logDeriv (f : 𝕜 → 𝕜') := …` is **analytic**
  (`deriv f / f`, see `logDeriv_apply` at :34) — **not usable** over a finite field.
- `M:Mathlib/FieldTheory/Differential/Basic.lean:29` `def Differential.logDeriv : R := a′ / a` is
  algebraic (`[Field R] [Differential R]`), with `logDeriv_mul` (:39), `logDeriv_div` (:44),
  `logDeriv_pow` (:49), `logDeriv_multisetProd` (:62), `logDeriv_prod` (:74). **No `Differential`
  instance on `RatFunc K` was found** (searched `Differential (RatFunc`, `Differential K⟮X⟯`,
  `Derivation.*RatFunc` in `M:Mathlib`: no hits), so this API is not directly applicable either.

**Conclusion:** the "LogUp = logarithmic derivative of the grand product" narrative should *not* be
formalised through `logDeriv`. The soundness of LogUp needs only (i) partial-fraction uniqueness
(5.2/5.3) and (ii) the characteristic fact (5.5). The log-derivative viewpoint is motivation, not a
proof step.

### 5.5 Characteristic lemmas ("a natural number below p is non-zero in the field")

`M:Mathlib/Algebra/CharP/Defs.lean:47`
```lean
@[mk_iff]
class _root_.CharP (R : Type*) [AddMonoidWithOne R] (p : outParam ℕ) : Prop where
  cast_eq_zero_iff (R p) : ∀ x : ℕ, (x : R) = 0 ↔ p ∣ x
```
- `CharP.cast_eq_zero_iff (R p) : ∀ x : ℕ, (x : R) = 0 ↔ p ∣ x` (the class field; explicit `R p`)
- `M:Mathlib/Algebra/CharP/Defs.lean:60` `@[simp] lemma CharP.cast_eq_zero : (p : R) = 0`
- `:62` `lemma CharP.cast_eq_mod (k : ℕ) : (k : R) = (k % p : ℕ)`
- `:305` `lemma NeZero.of_not_dvd [CharP R p] (h : ¬p ∣ n) : NeZero (n : R)`
- `M:Mathlib/Algebra/CharP/Basic.lean:53` `lemma CharP.natCast_eq_natCast : (a : R) = b ↔ a ≡ b [MOD p]` (`[AddMonoidWithOne R] [CharP R p] [IsRightCancelAdd R]`)
- `:60` **`lemma CharP.natCast_injOn_Iio : (Set.Iio p).InjOn ((↑) : ℕ → R)`** — natural numbers below
  the characteristic are determined by their image in `R`. This is exactly the step
  "multiplicities agree in `F` ⇒ multiplicities agree in `ℕ`" of LogUp soundness, under the
  hypothesis `number of rows (× number of lookup inputs) < p`.
- `M:Mathlib/Data/ZMod/Basic.lean:110` `instance charP (n : ℕ) : CharP (ZMod n) n`
- `:518` `theorem ZMod.natCast_eq_zero_iff (a b : ℕ) : (a : ZMod b) = 0 ↔ b ∣ a`
  (the name in the brief exists at the pin; the older `ZMod.natCast_zmod_eq_zero_iff_dvd` /
  `natCast_self_eq_zero` did not show up in the grep of `Data/ZMod` and `Algebra/CharP`)
- `:506` `theorem ZMod.natCast_eq_natCast_iff (a b c : ℕ) : (a : ZMod c) = (b : ZMod c) ↔ a ≡ b [MOD c]`; `:509` `natCast_eq_natCast_iff'` (`↔ a % c = b % c`)
- `:144` `theorem ZMod.natCast_self (n : ℕ) : (n : ZMod n) = 0`; `:88` `val_natCast (n a : ℕ) : (a : ZMod n).val = a % n`;
  `:1008` `val_cast_of_lt {n : ℕ} {a : ℕ} (h : a < n) : (a : ZMod n).val = a`; `:204` `natCast_zmod_val`; `:625` `val_injective`; `:60` `val_lt`
- `M:Mathlib/Data/ZMod/Defs.lean:162` `theorem ZMod.card (n : ℕ) [Fintype (ZMod n)] : Fintype.card (ZMod n) = n`
- `M:Mathlib/Algebra/Field/ZMod.lean:30` `instance : Field (ZMod p)` (docstring: "Field structure on `ZMod p` if `p` is prime"); `:39` `instance : IsDomain (ZMod p)`
- Lean core: `Nat.eq_zero_of_dvd_of_lt (w : a ∣ b) (h : b < a) : b = 0`
  (`Init/Data/Nat/Lemmas.lean:1711` in toolchain v4.36.0)

There is **no** ready-made `Nat.cast_ne_zero_of_lt_char`-style lemma (searched
`cast_ne_zero_of_lt`, `natCast_ne_zero_of_lt`); the two-liner is
`fun h => hk0 (Nat.eq_zero_of_dvd_of_lt ((CharP.cast_eq_zero_iff F p k).mp h) hkp)`.
`(n : F) ≠ 0` for the domain size `n = 2^k` is needed by `eval_basis_rootsOfUnityCoset` (§3.6) and is
already proved locally for the scalar field (`two_ne_zero_of_twoAdicity`, `nInv_mul`, §8).

---

## 6. Probability

### 6.1 Mathlib `PMF` (what exists at the pin, and a trap)

`M:Mathlib/Probability/ProbabilityMassFunction/Basic.lean`:

- 45 `def PMF.{u} (α : Type u) : Type u := { f : α → ℝ≥0∞ // HasSum f 1 }`
- 63 `theorem tsum_coe (p : PMF α) : ∑' a, p a = 1`; 120 `coe_le_one`
- 137 `def toOuterMeasure (p : PMF α) : OuterMeasure α := OuterMeasure.sum fun x : α => p x • dirac x`
- 142 `theorem toOuterMeasure_apply : p.toOuterMeasure s = ∑' x, s.indicator p x`
- 153 `@[simp] theorem toOuterMeasure_apply_finset (s : Finset α) : p.toOuterMeasure s = ∑ x ∈ s, p x`
- 194 `toOuterMeasure_mono`; 204 `toOuterMeasure_apply_fintype`; 213 `def toMeasure [MeasurableSpace α] (p : PMF α) : Measure α`;
  273 `toMeasure_apply_eq_toOuterMeasure`; 279 `toMeasure_apply_finset`; 332 `instance toMeasure.isProbabilityMeasure`

`M:Mathlib/Probability/ProbabilityMassFunction/Monad.lean`: 40 `def pure`, 104 `def bind (p : PMF α) (f : α → PMF β) : PMF β`,
112 `theorem bind_apply (b : β) : p.bind f b = ∑' a, p a * f a b`, 123 `pure_bind`, 128 `bind_pure`, 143 `bind_comm`,
154 `toOuterMeasure_bind_apply`, 171 `toMeasure_bind_apply`, 182 `instance : Monad PMF`.
`M:Mathlib/Probability/ProbabilityMassFunction/Constructions.lean`: 44 `def map`, 111 `def seq`, 163 `def ofFinset`,
203 `def ofFintype`, 246 `def normalize`, 266 `def filter`, 298 `def bernoulli`.

**Trap — `PMF.uniformOfFinset` / `PMF.uniformOfFintype` no longer exist as PMFs.** At the pinned
Mathlib, `M:Mathlib/Probability/Distributions/Uniform.lean` defines (namespace `MeasureTheory.Measure`):
```lean
-- :198
def uniformOfFinset (s : Finset α) : Measure α :=
  ∑ a ∈ s, (s.card⁻¹ : ℝ≥0∞) • dirac a
-- :243
theorem uniformOfFinset_apply :
    uniformOfFinset s t = #{x ∈ s | x ∈ t} / #s
```
and the old names survive only as *deprecated aliases* (since 2026-10-04) onto these `Measure`
declarations: `PMF.uniformOfFintype := uniformOfFinset` (:265),
`PMF.uniformOfFinset_apply := uniformOfFinset_apply_singleton` (:216),
`PMF.toOuterMeasure_uniformOfFinset_apply := uniformOfFinset_apply` (:253), etc. `grep` finds no
`def uniformOfFinset` / `def uniformOfFintype` in namespace `PMF` anywhere in `M:Mathlib`. A spec
written against `PMF.uniformOfFintype` (as in older Mathlib and older ArkLib/VCVio) **would not
mean what it used to** at this pin. ArkLib lists `PMF.uniformOfFintype` among retired notions
(`A:scripts/RetiredProbabilitySweep.lean:54`); neither ArkLib nor VCVio sources use
`uniformOfFintype`/`uniformOfFinset` otherwise (grep).

The Mathlib uniform notions that are live at the pin:

- `MeasureTheory.Measure.uniformOfFinset` (above): "probability of an event under the uniform
  distribution as a ratio of cardinalities" is literally `uniformOfFinset_apply`.
- `M:Mathlib/Probability/UniformOn.lean:60` `def ProbabilityTheory.uniformOn (s : Set Ω) : Measure Ω := Measure.count[|s]`;
  `:83` `theorem uniformOn_univ [Fintype Ω] {s : Set Ω} : uniformOn Set.univ s = Measure.count s / Fintype.card Ω`;
  `:109` `lemma uniformOn_apply_finset [DecidableEq Ω] {s t : Finset Ω} : uniformOn (s : Set Ω) (t : Set Ω) = #(s ∩ t) / #s`;
  `:113` `isProbabilityMeasure_uniformOn`; `:178` `uniformOn_union`, `:184` `uniformOn_compl`.
  **VCVio's `SampleableType` law is stated with `uniformOn Set.univ`** (6.3).

Union bound (any measure / outer measure), `M:Mathlib/MeasureTheory/OuterMeasure/Basic.lean`:
49 `measure_mono (h : s ⊆ t) : μ s ≤ μ t`; 64 `measure_iUnion_le [Countable ι] (s : ι → Set α) : μ (⋃ i, s i) ≤ ∑' i, μ (s i)`;
78 `measure_biUnion_finset_le (I : Finset ι) (s : ι → Set α) : μ (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, μ (s i)`;
86 `measure_union_le (s t : Set α) : μ (s ∪ t) ≤ μ s + μ t`.
`M:Mathlib/MeasureTheory/Measure/Typeclasses/Probability.lean`: 39 `prob_le_one`, 92 `prob_add_prob_compl`, 155 `prob_compl_eq_one_sub`.

Product distributions for independent challenges exist in Mathlib as `Measure.prod` / `Measure.pi`
(not examined), but nothing in the dependency stack uses them for protocol challenges; VCVio gets
independence by sequencing draws in the monad (6.3). Not recommended as the statement language.

### 6.2 Plain counting

The counting statements have the shape `(S.filter bad).card ≤ d` (single challenge from an
arbitrary finset `S`), or the multi-challenge `Fintype.piFinset` form of `schwartz_zippel_counting`
(§1.2): `(filter bad (piFinset S)).card * m ≤ d * ∏ i, (S i).card`. Advantages: no measure theory,
no `ℝ≥0∞`, no `SampleableType`/`Fintype` instances on the field, arbitrary `S ⊆ F` (truncated
challenges) for free, and Mathlib/CompPoly/VCVio/ArkLib already provide every counting primitive
needed (§1.2, §1.4).

### 6.3 VCVio probabilities at the pin

VCVio at `f1e63c78` is **measure-based** (not PMF-based): `𝒟[mx]` (`evalDist`) is a `Measure`, and
event probability is `prEvent`, defined in the PolyFun package
(`L/PolyFun/PolyFun/Control/Monad/Measure/Event.lean`: `prEvent_def` :48, `prEvent_mono` :193,
`prEvent_bind` :218, `prEvent_map` :286, `prEvent_le_one` :411; `prFail` laws :473–:555), with
VCVio's notation `Pr{ doSeq }[ event ]` (`V:VCVio/EvalDist/ProbabilityNotation.lean:36`:
`syntax (name := prEventStx) "Pr{" doSeq "}[" term "]" : term`). Values are in `ℝ≥0∞`.

Uniform sampling (`V:VCVio/OracleComp/Constructions/SampleableType/Basic.lean`):
```lean
-- :51
class SampleableType (β : Type) where
  selectElem : ProbComp β
  evalDist_selectElem_eq_uniform :
    ∀ [MeasurableSpace β] [MeasurableSingletonClass β],
      𝒟[selectElem] = uniformOn Set.univ
-- :61
def uniformSample (β : Type) [h : SampleableType β] : ProbComp β := h.selectElem
-- :65
notation:90 "$ᵗ " α:91 => uniformSample α
```
Instances exist for `Fin n` (`[NeZero n]`, :119), products (:140), `FinEnum` types (:179),
`ZMod n` through `FinEnum (ZMod n)` (:214), `Vector α n` (:273), `Fin n → α` (:279), etc.
`SampleableType` takes `β : Type` (universe 0).

Bridges between **counting and `Pr`** (`V:VCVio/OracleComp/Constructions/SampleableType/Measure.lean`, namespace `SampleableType`):
```lean
-- :89
theorem prEvent_uniformSample {α : Type} [SampleableType α] [_root_.Fintype α]
    (p : α → Prop) [DecidablePred p] :
    Pr{let x ← $ᵗ α}[p x] = (Finset.univ.filter p).card / (Fintype.card α : ENNReal)
-- :226   (variable {α : Type} [SampleableType α] [Fintype α] (p : α → Prop) [DecidablePred p])
theorem prEvent_uniformSample_le_div_iff {c : ℕ} :
    Pr{let x ← $ᵗ α}[p x] ≤ c / (Fintype.card α : ℝ≥0∞) ↔
      (Finset.univ.filter p).card ≤ c
-- :204
theorem prEvent_uniformSample_apply_eq_le {α β : Type} [SampleableType α] {f : α → β}
    (hf : Function.Injective f) (b : β) :
    Pr{let x ← $ᵗ α}[f x = b] ≤ (Nat.card α : ℝ≥0∞)⁻¹
-- :169
theorem prEvent_uniformSample_exists_eq_le {α : Type} [SampleableType α] [_root_.Fintype α]
    {q : ℕ} (f : _root_.Fin q → α) : Pr{let x ← $ᵗ α}[∃ i, f i = x] ≤ q / Fintype.card α
-- :266   double counting
theorem natCast_mul_prEvent_le_sum_prEvent_of_le_card_filter {α ι : Type} [SampleableType α]
    (t : Finset ι) (bad : α → Prop) (rel : ι → α → Prop) (k : ℕ)
    (h : ∀ x, bad x → k ≤ (t.filter fun l ↦ rel l x).card) :
    (k : ℝ≥0∞) * Pr{let x ← $ᵗ α}[bad x] ≤ ∑ l ∈ t, Pr{let x ← $ᵗ α}[rel l x]
```
Also `:59` `evalDist_uniformSample_le_of_encard_le`, `:69` `evalDist_uniformSample_eq_encard_div`,
`:320` `prEvent_uniformSample_equiv (e : α ≃ β) (p : β → Prop)`.

Sampling from an **arbitrary finset** (`V:VCVio/OracleComp/Constructions/UniformSelectMeasure.lean`, namespace `ProbComp`):
```lean
-- :72
theorem prEvent_uniformSelectFinset (s : Finset α) (p : α → Prop) [DecidablePred p] :
    Pr{let x ← ($ s : OptionT ProbComp α)}[p x] = ({x ∈ s | p x}.card : ℝ≥0∞) / s.card
-- :80
theorem prEvent_uniformSelectMultiset (s : Multiset α) (p : α → Prop) [DecidablePred p] :
    Pr{let x ← ($ s : OptionT ProbComp α)}[p x] = (Multiset.countP p s : ℝ≥0∞) / Multiset.card s
```

Independent challenges / products (`…/SampleableType/Measure.lean`):
```lean
-- :352
theorem prEvent_uniformSample_prod (p : α × β → Prop) :
    Pr{let z ← $ᵗ (α × β)}[p z] = Pr{let x ← $ᵗ α; let y ← $ᵗ β}[p (x, y)]
-- :357
theorem prEvent_uniformSample_prod_le_of_forall_fst (p : α × β → Prop) {ε : ℝ≥0∞}
    (h : ∀ x, Pr{let y ← $ᵗ β}[p (x, y)] ≤ ε) :
    Pr{let z ← $ᵗ (α × β)}[p z] ≤ ε
-- :367  …_of_forall_snd (symmetric)
-- :433
theorem prEvent_uniformSample_finSnoc_le_add {n : ℕ}
    (event : (_root_.Fin (n + 1) → α) → Prop)
    (bad : (_root_.Fin n → α) → Prop) {ε : ℝ≥0∞}
    (h : ∀ y, ¬ bad y → Pr{let x ← $ᵗ α}[event (Fin.snoc y x)] ≤ ε) :
    Pr{let z ← $ᵗ (_root_.Fin (n + 1) → α)}[event z] ≤
      Pr{let y ← $ᵗ (_root_.Fin n → α)}[bad y] + ε
```

Union bound and sequential composition (`V:VCVio/EvalDist/ProbabilityBounds.lean`; generic monad `m`
with `[Monad m] [LawfulMonad m] [EvalDistSemantics m] [LawfulEvalDistSemantics m]`):
```lean
-- :68
theorem prEvent_or_le (mx : m α) (p q : α → Prop) :
    Pr{let x ← mx}[p x ∨ q x] ≤ Pr{let x ← mx}[p x] + Pr{let x ← mx}[q x]
-- :75
theorem prEvent_exists_finset_le {ι : Type} (s : Finset ι) (mx : m α) (p : ι → α → Prop) :
    Pr{let x ← mx}[∃ i ∈ s, p i x] ≤ ∑ i ∈ s, Pr{let x ← mx}[p i x]
-- :109
theorem prEvent_exists_le_card_mul {ι : Type} [Fintype ι] (mx : m α) (p : ι → α → Prop)
    {ε : ℝ≥0∞} (h : ∀ i, Pr{let x ← mx}[p i x] ≤ ε) :
    Pr{let x ← mx}[∃ i, p i x] ≤ Fintype.card ι * ε
-- :209
theorem prEvent_bind_le_of_forall_le (mx : m α) (f : α → m β) (q : β → Prop) {ε : ℝ≥0∞}
    (h : ∀ a, Pr{let y ← f a}[q y] ≤ ε) :
    Pr{let y ← mx >>= f}[q y] ≤ ε
-- :342   "bad event + ε" — the round-by-round composition step
theorem prEvent_bind_le_prEvent_add (mx : m α) (f : α → m β)
    (p : α → Prop) (q : β → Prop) {ε : ℝ≥0∞}
    (h : ∀ a, ¬ p a → Pr{let y ← f a}[q y] ≤ ε) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[p a] + ε
```
Schwartz–Zippel in `Pr` form: §1.4 (`prEvent_eval_eq_zero_le_div` handles subtypes `↥(S i)`).

ArkLib's protocol layer demands `[∀ i, SampleableType (pSpec.Challenge i)]`
(e.g. `A:ArkLib/Commitments/Functional/Basic.lean:84`), i.e. each challenge is uniform over a
**type**; its `soundness` / `knowledgeSoundness` / `rbrSoundness` / `rbrKnowledgeSoundness`
definitions are at `A:ArkLib/OracleReduction/Security/Basic.lean:266,353` and
`A:ArkLib/OracleReduction/Security/RoundByRound.lean:464,487` (not analysed here — another report's topic).

### 6.4 Truncated challenges

In the VCVio/ArkLib language a truncated challenge is a challenge **type** `Ch` with
`[SampleableType Ch]` (e.g. `Fin (2^128)`, `BitVec 128`, or the oracle's output type) together with
a decoding map `dec : Ch → F`; the bad event is `bad (dec c)`. Then:

- if `dec` is injective (a 128-bit truncation embedded in a 255-bit field):
  `#{c | bad (dec c)} = #{x ∈ S | bad x}` with `S := Finset.univ.image dec`, and the counting lemma
  for the finset `S` applies verbatim, with denominator `|Ch| = |S|`;
- if `dec` is a reduction of a wide hash output mod `p` (non-injective, nearly uniform): the bound
  picks up the maximal fibre size, `#{c | bad (dec c)} ≤ (max fibre) · #{x ∈ S | bad x}`; e.g. with
  `|Ch| = 2^512` and `p ≈ 2^255`, `max fibre ≤ ⌈2^512 / p⌉`. This needs a small local lemma (gap G9).

In both cases the *information-theoretic* lemma is the same counting statement over a finset
`S ⊆ F`. Which case applies to the Reference transcript (Keccak/Poseidon squeeze → scalar) is a
property of `W/formal/Midfall/Reference/Exec/Transcript.lean`; it was not determined in this report.

**Warning (see §8.9 and §9, G7).** This subsection covers truncation of a *challenge*. The Reference
also truncates each *power* of the batching challenges `x1` and `x4` separately
(`truncatedPowers`), which is a different matter: the weights are then not a polynomial in the
challenge and no counting bound follows from root counting.

### 6.5 Recommendation: state the information-theoretic lemmas by plain counting

State every per-argument soundness lemma (gates/quotient, permutation, LogUp, trash, linearisation,
multi-open batching) in the form

```lean
-- single challenge
theorem <arg>_bad_card_le {F} [Field F] [DecidableEq F] (S : Finset F) (…fixed prover data…)
    (hfalse : ¬ <claim>) (hdeg : …) :
    (S.filter fun x => <verifier check passes at x>).card ≤ d
-- several challenges, possibly from different sets
theorem <arg>_bad_card_mul_le … (S : Fin k → Finset F) (m : ℕ) (hm : ∀ i, m ≤ (S i).card) :
    ((Fintype.piFinset S).filter fun x => <check passes at x>).card * m ≤ d * ∏ i, (S i).card
```
(schematic shapes, not existing declarations). Reasons, all checked against the pinned sources above:

1. **Common denominator of everything available.** Mathlib's root bound
   (`card_le_degree_of_subset_roots`), CompPoly's `card_eval_zero_le_natDegree`, VCVio's
   `schwartz_zippel_counting`, ArkLib's `card_filter_eval_eq_zero_le` are counting statements; the
   `Pr` lemmas of ArkLib/VCVio are *derived* from them.
2. **Conversion to VCVio is one rewrite.** For a challenge type:
   `SampleableType.prEvent_uniformSample_le_div_iff` (an `↔`). For a finset:
   `ProbComp.prEvent_uniformSelectFinset` (an `=`). For ratios: `ENNReal.div_le_div_of_mul_le` (§1.2).
3. **Truncated challenge sets need an arbitrary `S`.** The existing `Pr` lemmas in ArkLib
   (`prob_polynomial_eval_eq_le`, `prob_eval_eq_mul_nodal_le`, `prob_fingerprint_eq_zero_le`) are all
   over `$ᵗ F` with `[Fintype F] [SampleableType F]` — whole field only. Reusing them would bake in
   full-field challenges.
4. **Robust to upstream churn.** The probability layer has just changed representation upstream
   (PMF → Measure; `PMF.uniformOfFintype` retired, 6.1). Counting statements are insulated from
   that; only a thin adapter layer has to follow.
5. **No universe/instance friction.** `SampleableType` is `Type`-only and needs enumeration
   structure on the sampled type; an abstract `[Field F]` in the algebra layer should not carry it.

The composition layer (round-by-round / state-restoration soundness, Fiat–Shamir in the ROM) then
lives in VCVio's `Pr{…}[…]` over `ℝ≥0∞`, using `prEvent_or_le`, `prEvent_exists_finset_le`,
`prEvent_bind_le_prEvent_add` (6.3) to add up the per-round counting bounds. Provide once, locally,
two adapters (proposals, not existing lemmas — gap G9):

```lean
-- adapter A: challenge type with injective decoding
theorem prEvent_dec_le_of_card_le {Ch F : Type} [SampleableType Ch] [Fintype Ch] [DecidableEq F]
    (dec : Ch → F) (hdec : Function.Injective dec) (bad : F → Prop) [DecidablePred bad] {d : ℕ}
    (h : ((Finset.univ.image dec).filter bad).card ≤ d) :
    Pr{let c ← $ᵗ Ch}[bad (dec c)] ≤ d / (Fintype.card Ch : ℝ≥0∞)
-- adapter B: the same with a fibre bound `∀ x, (univ.filter (dec · = x)).card ≤ k`,
--            concluding `≤ (k * d) / (Fintype.card Ch : ℝ≥0∞)`
```

### 6.6 `sorry` audit of the files cited in §§1–6

`grep -c sorry` returns `0` for each of:
`V:ToMathlib/Algebra/MvPolynomial/SchwartzZippel.lean`,
`V:VCVio/OracleComp/Constructions/SampleableType/{Basic,Measure,SchwartzZippel}.lean`,
`V:VCVio/OracleComp/Constructions/UniformSelectMeasure.lean`, `V:VCVio/EvalDist/ProbabilityBounds.lean`,
`L/PolyFun/PolyFun/Control/Monad/Measure/Event.lean`,
`A:ArkLib/ToMathlib/MvPolynomial/SchwartzZippel.lean`, `A:ArkLib/Data/MvPolynomial/Interpolation.lean`,
`A:ArkLib/Data/Probability/Instances.lean`, `A:ArkLib/Data/Polynomial/FiniteDomainQuotient.lean`,
`A:ArkLib/Data/Polynomial/PermutationFingerprint.lean`, `A:ArkLib/Data/Polynomial/PermutationFingerprintDegree.lean`,
`C:CompPoly/ToMathlib/Polynomial/Roots.lean`, `C:CompPoly/ToMathlib/Polynomial/CosetLagrange.lean`.
Whole-tree counts of `.lean` files containing the string `sorry`: `V:VCVio` + `V:ToMathlib`: 0 of 694
(count taken over `V:VCVio` and `V:ToMathlib` directories); `C:CompPoly`: 1 of 401; `A:ArkLib`: 13 of 1213.
**Limitation:** this is a textual, per-file check (and the string may also occur in comments). It
does not establish that the *transitive proof closure* of a cited theorem is `sorry`-free. The
policy "no theorem with `sorry` in its closure" has to be enforced at build time with
`#print axioms` (expecting only `propext`, `Classical.choice`, `Quot.sound`) on each imported
lemma; this report did not run Lean (research-only rules).

---

## 7. Groups and pairings

### 7.1 What Mathlib offers (and what it does not)

**No pairing-friendly curve, no Weil/Tate pairing, no BLS12-381.** `grep -rli "weil pairing\|weilPairing\|tate pairing\|BLS12"`
over `M:Mathlib` returns nothing. (ArkLib has `A:ArkLib/Data/EllipticCurve/BN254.lean` and CompPoly
has `C:CompPoly/Fields/BLS12_381/Basic.lean` — the *scalar field* only; neither was analysed here.)
What Mathlib does offer is the generic algebra to *state* an abstract pairing:

Prime-order groups are cyclic (`M:Mathlib/GroupTheory/SpecificGroups/Cyclic/Subgroup.lean`, all `@[to_additive]`):

- 96 `theorem zpowers_eq_top_of_prime_card {p : ℕ} [hp : Fact p.Prime] (h : Nat.card G = p) {g : G} (hg : g ≠ 1) : zpowers g = ⊤`
- 103 `theorem mem_zpowers_of_prime_card {p : ℕ} [hp : Fact p.Prime] (h : Nat.card G = p) {g g' : G} (hg : g ≠ 1) : g' ∈ zpowers g`
- 108 `mem_powers_of_prime_card` (same with `Submonoid.powers`), 115 `powers_eq_top_of_prime_card`
- 122 `theorem isCyclic_of_prime_card {p : ℕ} [hp : Fact p.Prime] (h : Nat.card α = p) : IsCyclic α`
- 138 `theorem orderOf_eq_card_of_forall_mem_zpowers {g : α} (hx : ∀ x, x ∈ zpowers g) : orderOf g = Nat.card α`
- 37 `theorem IsCyclic.exists_generator [Group α] [IsCyclic α] : ∃ g : α, ∀ x, x ∈ zpowers g`
- `M:Mathlib/GroupTheory/SpecificGroups/Cyclic/Basic.lean:71` `def IsCyclic.commGroup [Group α] [IsCyclic α] : CommGroup α`
- `M:Mathlib/Algebra/Group/DivInvMonoid.lean:193` `class IsCyclic (G : Type*) [Pow G ℤ] : Prop`

Isomorphism with `ZMod n` (`M:Mathlib/GroupTheory/SpecificGroups/Cyclic.lean`):

- 519 `noncomputable def zmodAddEquivOfGenerator : ZMod n ≃+ G` (context: `[AddGroup G] {g : G} (hg : ∀ x, x ∈ zmultiples g) {n : ℕ} (hn : Nat.card G = n)`)
- 527 `theorem zmodAddEquivOfGenerator_apply_intCast (i : ℤ) : zmodAddEquivOfGenerator hg hn i = i • g`
- 539 `theorem zmodAddEquivOfGenerator_apply_one : zmodAddEquivOfGenerator hg hn 1 = g`
- 552 `noncomputable def zmodAddCyclicAddEquiv [AddGroup G] (h : IsAddCyclic G) : ZMod (Nat.card G) ≃+ G`
- 573 `noncomputable def zmodMulEquivOfGenerator : Multiplicative (ZMod n) ≃* G`; 601 `zmodCyclicMulEquiv`
- 618 `noncomputable def mulEquivOfPrimeCardEq {p : ℕ} [Group G] [Group G'] [Fact p.Prime] (hG : Nat.card G = p) (hH : Nat.card G' = p) : G ≃* G'`

`ZMod n`-module structure on an `n`-torsion abelian group (`M:Mathlib/Algebra/Module/ZMod.lean`):

- 44 `abbrev AddCommGroup.zmodModule {G : Type*} [AddCommGroup G] (h : ∀ (x : G), n • x = 0) : Module (ZMod n) G`
  (a reducible non-instance; 25 `AddCommMonoid.zmodModule` is the `[NeZero n]` monoid version)
- 63 `theorem ZMod.map_smul (f : F) (c : ZMod n) (x : M) : f (c • x) = c • f x` — **every additive
  homomorphism between `ZMod n`-modules is `ZMod n`-linear**
- 81 `def AddMonoidHom.toZModLinearMap (f : M →+ M₁) : M →ₗ[ZMod n] M₁`; 90 `toZModLinearMapEquiv : (M →+ M₁) ≃+ (M →ₗ[ZMod n] M₁)`
- `M:Mathlib/Data/ZMod/Basic.lean:1229` `lemma ZModModule.char_nsmul_eq_zero (x : G) : n • x = 0` (for `[Module (ZMod n) G]`)
- `M:Mathlib/Algebra/Module/NatInt.lean:114` `lemma Nat.cast_smul_eq_nsmul (n : ℕ) (b : M) : (n : R) • b = n • b`;
  `:171` `lemma Int.cast_smul_eq_zsmul (n : ℤ) (b : M) : (n : R) • b = n • b`
- `M:Mathlib/GroupTheory/OrderOfElement.lean:1207` `theorem pow_card_eq_one' {G : Type*} [Group G] {x : G} : x ^ Nat.card G = 1`
  (additive `card_nsmul_eq_zero'`); `:517` `orderOf_eq_prime_iff : orderOf x = p ↔ x ^ p = 1 ∧ x ≠ 1`

Consequence worth recording: **a `Module (ZMod p) (Additive G)` instance carries no information
beyond the group law.** For any such instance,
`a • x = ((a.val : ℕ) : ZMod p) • x = a.val • x` (`ZMod.natCast_zmod_val` + `Nat.cast_smul_eq_nsmul`),
i.e. `a • Additive.ofMul g = Additive.ofMul (g ^ a.val)`. So taking the module structure as a
typeclass *argument* (as ArkLib and `AdmissiblePairing` do) introduces no hidden freedom, and an
instance always exists for a group of order `p` (`AddCommGroup.zmodModule` with
`card_nsmul_eq_zero'`). No Mathlib `Subsingleton (Module (ZMod n) M)` instance was found by grep;
the fact is the two-line rewrite above.

Bilinear maps (`M:Mathlib/LinearAlgebra/BilinearMap.lean`): a bilinear map is a curried linear map
`M →ₗ[R] N →ₗ[R] P`:

- 208 `theorem LinearMap.map_zero₂ (f : M →ₛₗ[ρ₁₂] N →ₛₗ[σ₁₂] P) (y) : f 0 y = 0`
- 211 `map_neg₂ … : f (-x) y = -f x y`; 214 `map_sub₂ … : f (x - y) z = f x z - f y z`; 217 `map_add₂ … : f (x₁ + x₂) y = f x₁ y + f x₂ y`
- 220 `theorem map_smul₂ (f : M₂ →ₗ[R] N₂ →ₛₗ[σ₁₂] P₂) (r : R) (x y) : f (r • x) y = r • f x y`
- 226 `map_sum₂ {ι : Type*} (f : M →ₛₗ[ρ₁₂] N →ₛₗ[σ₁₂] P) (t : Finset ι) (x : ι → M) (y) : …`
- 317 `def LinearMap.mk₂ (f : M → Nₗ → Pₗ) (H1 : ∀ m₁ m₂ n, f (m₁ + m₂) n = f m₁ n + f m₂ n) …` (constructor from the four bilinearity laws)
- 539 `protected abbrev LinearMap.BilinForm : Type _ := LinearMap.BilinMap R M R` (scalar-valued; **not**
  the right shape for a pairing into `Gₜ`)
- second-argument linearity is ordinary `map_add`, `map_smul`, `map_sum` of the inner linear map.

Non-degeneracy notions: `M:Mathlib/LinearAlgebra/SesquilinearForm/Basic.lean:527` `def LinearMap.SeparatingLeft`,
`:542` `SeparatingRight`, `:546` `Nondegenerate`; `M:Mathlib/LinearAlgebra/PerfectPairing/Basic.lean:39` `class LinearMap.IsPerfPair`
(for `p : M →ₗ[R] N →ₗ[R] R`, scalar-valued). For one-dimensional `ZMod p`-spaces all of these are
equivalent to `e g₁ g₂ ≠ 0` on generators, which is what the repository and ArkLib use.

### 7.2 The repository's pairing class (copied)

`W/formal/Midfall/Reference/Common/Curve.lean` (93 lines; imports `Mathlib.Algebra.Module.LinearMap.Basic`,
`Mathlib.Algebra.Group.Equiv.TypeTags`, `ArkLib.Data.GroupTheory.PrimeOrder`), lines 42–93:

```lean
namespace Midfall

/-- The scalar field of an admissible pairing of characteristic `p`.
    For BLS12-381 this is CompPoly's `BLS12_381.ScalarField = ZMod r`. -/
abbrev Fr (p : ℕ) := ZMod p                                                  -- :46

/-- An asymmetric pairing with exactly the structure ArkLib's KZG theorems
    assume: three prime-order groups over `ZMod p`, a bilinear (by type) map,
    and non-degeneracy on the chosen generators. -/
class AdmissiblePairing {p : outParam ℕ} [Fact (Nat.Prime p)] (G₁ G₂ : Type*)   -- :51
    (Gₜ : outParam Type*)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] where
  /-- The pairing: bilinear by type. -/
  e : (Additive G₁) →ₗ[ZMod p] (Additive G₂) →ₗ[ZMod p] (Additive Gₜ)
  /-- Distinguished generator of `G₁` (the SRS base). -/
  g₁ : G₁
  /-- Distinguished generator of `G₂` (the SRS base). -/
  g₂ : G₂
  /-- `g₁` is not the identity. -/
  hG₁ : g₁ ≠ 1
  /-- `g₂` is not the identity. -/
  hG₂ : g₂ ≠ 1
  /-- Non-degeneracy on the generators: `e(g₁, g₂) ≠ 1` (written `≠ 0` in the
      additive form of `Gₜ`). -/
  hNonDeg : e (Additive.ofMul g₁) (Additive.ofMul g₂) ≠ 0
  /-- Decidable equality on `G₁` and `Gₜ`. … (computability requirement: `DualMSM.check` and
      `MSMKZG.check` return `Bool`) -/
  decEqG₁ : DecidableEq G₁
  decEqGₜ : DecidableEq Gₜ

namespace AdmissiblePairing
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type*}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  {P : AdmissiblePairing G₁ G₂ Gₜ}
end AdmissiblePairing                                                        -- (empty: no lemmas)

end Midfall
```
The file states **no lemmas** (its docstring: "Main statements: None (definitions only)"); the
`AdmissiblePairing` namespace is empty.

`PrimeOrderWith` comes from ArkLib (`A:ArkLib/Data/GroupTheory/PrimeOrder.lean`, 51 lines, whole content):
```lean
class PrimeOrder (G : Type*) [Group G] where                                -- :20
  p : ℕ
  [hPrime : Fact (Nat.Prime p)]
  hCard : Nat.card G = p
-- instances (namespace PrimeOrder): Fact (Nat.Prime (PrimeOrder.p G)) (:29);
--   IsCyclic G := isCyclic_of_prime_card PrimeOrder.hCard (:32); CommGroup G := IsCyclic.commGroup (:35)
class PrimeOrderWith (G : Type*) [Group G] (p : outParam ℕ) [Fact (Nat.Prime p)] where   -- :40
  hCard : Nat.card G = p
-- instance : PrimeOrder G (:47)
```
(The `Module (ZMod p) (Additive G₁)` arguments need `AddCommMonoid (Additive G₁)`; that comes from
the `CommGroup G` instance at `PrimeOrder.lean:35`, built from the given `Group` by `IsCyclic.commGroup`.)

`W/formal/Midfall/Spec/Assumptions/Pairing.lean` (88 lines; namespace `Midfall.Assumptions`) contains
**no pairing assumption** — despite its name it only fixes the two BLS12-381 moduli:
```lean
abbrev r : ℕ := BLS12_381.scalarFieldSize                                    -- :56
-- CompPoly already provides `Fact (Nat.Prime scalarFieldSize)`
theorem fr_eq_compPoly : (Fr r) = (BLS12_381.ScalarField) := rfl             -- :63
def pBase : ℕ :=                                                             -- :70
  0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab
def pBaseKats_ok : Bool :=                                                   -- :81
  pBase < 2 ^ 381 && pBase ≥ 2 ^ 380 && pBase % 4 = 3 &&
  pBase % 0x100000000 = 0xffffaaab &&
  r < 2 ^ 255 && r ≥ 2 ^ 254 && r % 4 = 1
#guard pBaseKats_ok                                                          -- :87
```
Its docstring says: "Everything else is stated over an abstract `AdmissiblePairing` … because no
Lean library has BLS12-381 (CompPoly has only the scalar field, ArkLib and Mathlib have no pairing)",
and that primality of `pBase` and the two-adicity of `r` are in `BasePrime.lean` and `TwoAdicity.lean`.

### 7.3 Comparison with ArkLib's KZG and VCVio

ArkLib KZG parameters (`A:ArkLib/Commitments/Functional/KZG/Basic.lean:43–52`):
```lean
variable {G : Type} [Group G] {p : outParam ℕ} [hp : Fact (Nat.Prime p)] [Fact (0 < p)]
  [PrimeOrderWith G p] {g : G}
variable {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [DecidableEq G₁] {g₁ : G₁}
  {G₂ : Type} [Group G₂] [PrimeOrderWith G₂ p] {g₂ : G₂}
  {Gₜ : Type} [Group Gₜ] [PrimeOrderWith Gₜ p] [DecidableEq Gₜ]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  (pairing : (Additive G₁) →ₗ[ZMod p] (Additive G₂) →ₗ[ZMod p] (Additive Gₜ))
```
with `commit` (:58), `generateOpening` (:63), `verifyOpening` (:72), `commit_eq` (:79),
`ne_one_of_pairing_ne_zero (hpair : pairing g₁ g₂ ≠ 0) : g₁ ≠ 1` (:125). `AdmissiblePairing` is this
parameter list bundled into a class, **with three differences to bridge**:

| | ArkLib KZG | `AdmissiblePairing` |
|---|---|---|
| universes | `G₁ G₂ Gₜ : Type` (universe 0) | `Type*` |
| extra hypotheses | `[Fact (0 < p)]`, `[DecidableEq G₁]`, `[DecidableEq Gₜ]` as instance arguments | `decEqG₁`, `decEqGₜ` as class *fields* (need `letI`/local instances to feed ArkLib); `0 < p` from primality |
| generators | implicit variables `{g₁ : G₁} {g₂ : G₂}`, non-degeneracy as hypothesis `hpair : pairing g₁ g₂ ≠ 0` (where used) | fields `g₁ g₂ hG₁ hG₂ hNonDeg` |

To apply an ArkLib KZG theorem to an `AdmissiblePairing` the security layer must therefore
instantiate at `Type` (or ArkLib's theorem must be universe-generalised), and supply
`Fact (0 < p)` and the two `DecidableEq` instances from the class fields.

ArkLib group lemmas usable as-is (`A:ArkLib/Commitments/Functional/KZG/Algebra.lean`, namespace `Groups`,
`{G : Type} [Group G] {p : outParam ℕ} [Fact (Nat.Prime p)] [PrimeOrderWith G p]`):

- 43 `def PowerSrs.tower (g : G) (τ : ZMod p) (n : ℕ) : Vector G (n + 1) := .ofFn (fun i => g ^ (τ.val ^ i.val))`
- 48 `def PowerSrs.generate (n : ℕ) (τ : ZMod p) : Vector G₁ (n + 1) × Vector G₂ 2 := (tower g₁ τ n, tower g₂ τ 1)`
- 73 `lemma orderOf_eq_prime_of_ne_one (x : G) (hx : x ≠ 1) : orderOf x = p`
- 82 `lemma zmod_eq_zero_of_gpow_eq_one {g : G} (hord : orderOf g = p) {a : ZMod p} (ha : g ^ a.val = 1) : a = 0`
- 95 `lemma gpow_eq_of_nat_cast_eq {g : G} (hord : orderOf g = p) (a b : ℕ) (hab : ((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p)) : g ^ a = g ^ b`
- 105 `lemma gpow_div_eq {g : G} (hord : orderOf g = p) (a b : ZMod p) : g ^ a.val / g ^ b.val = g ^ (a - b).val`
- 112 `lemma gpow_val_mul_eq {g : G} (hord : orderOf g = p) (a b : ZMod p) : g ^ (a.val * b.val) = g ^ (a * b).val`
- 117 `lemma exists_zmod_power_of_generator {g : G} (hg : g ≠ 1) (hord : orderOf g = p) (x : G) : ∃ a : ZMod p, x = g ^ a.val`
  — "every group element has a discrete log", the lemma that turns a pairing equation into the
  exponent equations of `W/formal/Midfall/Reference/Theory/Lemmas.lean` (`rustEq`, §8.1).

ArkLib hardness assumptions (`A:ArkLib/Commitments/Functional/KZG/HardnessAssumptions.lean`):
`tSdhAssumption` (:107), `arsdhAssumption` (:176) with experiments `tSdhExperiment` (:89),
`arsdhExperiment` (:165) (signatures not copied; the AGM/KZG report covers them).

VCVio uses the **additive, module-first** style: groups are `[AddCommGroup G] [Module F G]` over a
field `F` and a pairing is `e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ`, e.g.
`V:VCVio/CryptoFoundations/HardnessAssumptions/PairingDLog.lean:36`:
```lean
@[expose] def experiment {F G₁ G₂ : Type} [Semiring F] [SampleableType F] [DecidableEq F]
    [AddCommMonoid G₁] [Module F G₁] [AddCommMonoid G₂] [Module F G₂]
    {q₁ q₂ : ℕ} (g₁ : G₁) (g₂ : G₂) (A : Adversary F G₁ G₂ q₁ q₂) : ProbComp Bool := do
  let x ← $ᵗ F
  let c ← A (fun i => x ^ (i : ℕ) • g₁) (fun j => x ^ (j : ℕ) • g₂)
  return decide (c = x)
```
and `V:VCVio/CryptoFoundations/GroupModel/{GenericSDH,GenericSXDH,GenericPairing,Instances}.lean`
take `(e : G₁ →ₗ[F] G₂ →ₗ[F] Gₜ) (g₁ : G₁) (g₂ : G₂)`. `AdmissiblePairing.e` is literally of this
type with `F := ZMod p`, `G₁ := Additive G₁`, etc., so VCVio's generic/algebraic-group-model
statements can be instantiated on an `AdmissiblePairing` with no translation of the pairing itself
(the scalar action is `•` on `Additive G`, which equals `g ^ a.val` by the remark in 7.1).

**Assessment.** The repository's class is the right statement vehicle: it is the meeting point of
ArkLib's KZG parameters and VCVio's linear-map pairings, and Mathlib has nothing more specific to
offer. What is missing locally is a small API on `AdmissiblePairing` (the namespace is empty):
`e` on `ofMul (g₁ ^ a.val)` and `ofMul (g₂ ^ b.val)` equals `(a * b) • e g₁ g₂`; injectivity of
`a ↦ a • e g₁ g₂` (from `hNonDeg` and the field structure of `ZMod p`); discrete-log existence in
`G₁`, `G₂`, `Gₜ` (from `exists_zmod_power_of_generator`); hence "pairing equation ⟺ scalar
equation". These are listed as gap G10 in §9.

---

## 8. Reusable lemmas already in this repository

Paths are under `W/formal/`. The existing `Midfall/Proofs/Algebra/**` tree proves a *refinement*
(`gen_algebra : Statements.Algebra Midfall.gen` — the generated contract accepts what the Reference
accepts); most of its ~250 files are about Yul code and machine words. The files below are the
ones with field-level mathematics that a security proof of `Reference.verify` can reuse. Every
statement is copied from the source.

### 8.1 `Midfall/Reference/Theory/Lemmas.lean` (176 lines, namespace `Midfall.Halo2.Spec.Lemmas`)

Docstring: "Nothing imports this file yet except the root `Midfall.lean`; it is not on the path to
the statements."

- 54 `def rustEq {R : Type*} [CommRing R] (xL xR s : R) : Prop := xL * s - xR = 0`
- 57 `def contractEq {R : Type*} [CommRing R] (xL xR s : R) : Prop := xR - s * xL = 0`
- 61 `theorem pairing_reorder {R : Type*} [CommRing R] (xL xR s : R) : rustEq xL xR s ↔ contractEq xL xR s`
- 81 `theorem rustEq_iff {R : Type*} [CommRing R] (xL xR s : R) : rustEq xL xR s ↔ xR = s * xL`
- 86 `theorem contractEq_iff {R : Type*} [CommRing R] (xL xR s : R) : contractEq xL xR s ↔ xR = s * xL`
- 98 `theorem zH_vanishes {F : Type*} [Field F] (ω : F) (n i : ℕ) (h : ω ^ n = 1) : (ω ^ i) ^ n = 1`
- 112 `theorem rotate_omega_eq {F : Type*} [Field F] (ω : F) (i rot : ℕ) : ω ^ (i + rot) = ω ^ i * ω ^ rot`
- 129 `theorem dualMsm_scale_check {R : Type*} [Field R] (xL xR s c : R) (hc : c ≠ 0) : rustEq (c * xL) (c * xR) s ↔ rustEq xL xR s`
- 146 `theorem contractEq_scale {R : Type*} [Field R] (xL xR s c : R) (hc : c ≠ 0) : contractEq (c * xL) (c * xR) s ↔ contractEq xL xR s`

These are *exponent-level* statements ("Writing left = xL*g1, right = xR*g1 and sG2 = s*g2,
bilinearity turns each product of pairings into one scalar equation"); the lift to an
`AdmissiblePairing` is announced in the docstring but **not proved anywhere in the file**. The
Rust check is recorded as `e(left, sG2) · e(right, -G2) = 1`. `dualMsm_scale_check` documents that
the scaling challenge must be non-zero — relevant to the accumulator/deferred-check soundness.

### 8.2 `Midfall/Reference/Exec/Domain.lean` (372 lines, namespace `Midfall.Halo2`)

**Definitions only; no lemma.** Relevant facts read off the definitions:

- 61 `structure EvaluationDomain (F : Type)` with fields `n k extendedK : Nat`, `omega omegaInv extendedOmega extendedOmegaInv gCoset gCosetInv : F`, `quotientPolyDegree : Nat`, `ifftDivisor extendedIfftDivisor : F`, `tEvaluations : Array F`, `barycentricWeight : F`.
- 125 `def EvaluationDomain.new (fc : FieldConsts F) (j k : Nat) : Except Fault (EvaluationDomain F)` — "Not called on the verdict path: the verifying key carries its domain as given". In a `new`-built domain `barycentricWeight` is `(n : F)⁻¹` (set to `Nat.cast n` at :160 then batch-inverted at :163–165).
- 235
  ```lean
  def EvaluationDomain.rotateOmega (d : EvaluationDomain F) (value : F) (rotation : Rotation) : F :=
    let r := rotation.int
    if 0 ≤ r then value * powVartime (d.getOmega) r.toNat
    else value * powVartime (d.getOmegaInv) (Int.natAbs r)
  ```
- 256
  ```lean
  def EvaluationDomain.lIRange (d : EvaluationDomain F) (x xn : F) (rotations : List Int) : Array F :=
    let results := (batchInvert ((rotations.map fun r =>
        x - d.rotateOmega 1 (Rotation.value r))).toArray).1.toList
    let common := (xn - 1) * d.barycentricWeight
    (List.zipWith (fun res r => d.rotateOmega (res * common) (Rotation.value r)) results rotations).toArray
  ```
  i.e. `l_r(x) = ω^r · (x^n − 1) · w / (x − ω^r)` with `w = barycentricWeight` and `xn` *supplied by
  the caller*. This is CompPoly's `eval_basis_rootsOfUnityCoset` at `s = 1` (§3.6) when `w = n⁻¹`,
  `xn = x^n`.
- Module docstring, "Assumptions": "The domain's fields are not tied to Rust's values: a verifying
  key may carry any `omega`, `omegaInv` and `barycentricWeight`"; and "`lIRange` returns 0 instead of
  1 when `x` is a domain point it is asked about, as Rust does; `Spec/Exclusions.lean` excludes that
  case (`EvalChallengeInDomain`)". **Consequence for the security spec:** `KeyOf circuit vk` must
  contain the domain facts (`omega` of exact order `2^k`, `omega * omegaInv = 1`,
  `barycentricWeight = (2^k)⁻¹`, `n = 2^k`) — or use the existing Boolean test `domainOk` (8.4).

### 8.3 `Midfall/Spec/Assumptions/TwoAdicity.lean` (785 lines)

Namespace `Midfall.Assumptions`, `variable {F : Type} [Field F]`:

- 98 `def orderExactly (x : F) (n : ℕ) : Prop := 0 < n ∧ x ^ n = 1 ∧ ∀ m : ℕ, 0 < m → m < n → x ^ m ≠ 1`
  — the repository's own "primitive root" predicate, deliberately **not** Mathlib's
  `IsPrimitiveRoot`/`orderOf` (docstring: so that `decide` can discharge exhibits).
- 102 `orderExactly.pos : 0 < n`; 104 `orderExactly.pow_eq_one : x ^ n = 1`; 106 `orderExactly.pow_ne_one {m} (h0 : 0 < m) (hm : m < n) : x ^ m ≠ 1`
- 110 `orderExactly.ne_zero : x ≠ 0`
- 116 `theorem orderExactly.dvd_of_pow_eq_one {x : F} {n : ℕ} (h : orderExactly x n) {m : ℕ} (hm : x ^ m = 1) : n ∣ m`
- 128 `theorem orderExactly.pow_eq_one_iff … {m : ℕ} : x ^ m = 1 ↔ n ∣ m`
- 133 `theorem orderExactly.pow_mod … {m : ℕ} : x ^ (m % n) = x ^ m`
- 141 `theorem orderExactly.pow_inj_on … {i j : ℕ} (hi : i < n) (hj : j < n) : x ^ i = x ^ j ↔ i = j`
- 171 `theorem orderExactly_twoPow {x : F} [Fintype F] {s : ℕ} (hs : 1 ≤ s) (h1 : x ^ 2 ^ s = 1) (h2 : x ^ 2 ^ (s - 1) ≠ 1) : orderExactly x (2 ^ s)`
- 207 `theorem eq_one_or_neg_one_of_sq_eq_one {F : Type} [Field F] {z : F} (hz : z ^ 2 = 1) : z = 1 ∨ z = -1`
- 527 `theorem pow_eq_pow_mod_of_pow_eq_one {F : Type} [Field F] (w : F) {n : ℕ} (_hn : 0 < n) (h : w ^ n = 1) (m : ℕ) : w ^ (m % n) = w ^ m`
- 536 `theorem rotate_omega_mod_form {F : Type} [Field F] (w : F) {n : ℕ} (hn : 0 < n) (h : w ^ n = 1) (i rot : ℕ) : w ^ ((i + rot) % n) = w ^ i * w ^ rot`
- 545 `theorem rotate_omega_neg {F : Type} [Field F] {w : F} {n : ℕ} (h : orderExactly w n) (j : ℕ) (_hj : 0 < j) (hj' : j < n) : w⁻¹ ^ j = w ^ (n - j)`
- 556 `theorem orderExactly.pow_two {F : Type} [Field F] {w : F} {k : ℕ} (h : orderExactly w (2 ^ k.succ)) : orderExactly (w ^ 2) (2 ^ k)`
- 568 `theorem twoPow_roots_are_powers {F : Type} [Field F] : ∀ (k : ℕ) (w : F), orderExactly w (2 ^ k) → ∀ (x : F), x ^ 2 ^ k = 1 → ∃ i : ℕ, i < 2 ^ k ∧ x = w ^ i`
- 639 **`theorem zH_vanishes_iff {F : Type} [Field F] {w : F} {k : ℕ} (h : orderExactly w (2 ^ k)) {x : F} : x ^ 2 ^ k = 1 ↔ ∃ i : ℕ, i < 2 ^ k ∧ x = w ^ i`**
- 648 `theorem xNotRoot_iff {F : Type} [Field F] {w : F} {k : ℕ} (h : orderExactly w (2 ^ k)) {x : F} : x ^ 2 ^ k ≠ 1 ↔ ∀ i : ℕ, i < 2 ^ k → x ≠ w ^ i`
- 769 `theorem lIRange_common_eq_zero {F : Type} [Field F] (d : EvaluationDomain F) (x : F) (hx : x ^ d.n = 1) : (x ^ d.n - 1) * d.barycentricWeight = 0`
- 780 `def gap_lIRange_closed_form : String` — a *recorded gap* ("the closed form needs batchInvert
  correctness …"); **it has since been closed** by `batchInvert_eq` and `Entry.lIRange_eq` (8.5,
  8.6). The module docstring's remark that "the bridge `powVartime x n = x ^ n` is not proved" is
  likewise stale: it is `Midfall.Proofs.powVartime_eq` (8.4).

Namespace `Midfall.Halo2.FieldConsts`:

- 235 `structure IsWellFormed {F : Type} [Field F] (fc : FieldConsts F) : Prop where root_order : orderExactly fc.rootOfUnity (2 ^ fc.s); zeta_order : orderExactly fc.zeta 3; numBits_gt_s : fc.s < fc.numBits`
- 241 `theorem isWellFormed_of … (hs : 1 ≤ fc.s) (hr1 : fc.rootOfUnity ^ 2 ^ fc.s = 1) (hr2 : fc.rootOfUnity ^ 2 ^ (fc.s - 1) ≠ 1) (hz1 : fc.zeta ^ 3 = 1) (hz2 : fc.zeta ≠ 1) (hnb : fc.s < fc.numBits) : fc.IsWellFormed`
- 268 `theorem IsWellFormed.orderExactly_shrink {F : Type} [Field F] {fc : FieldConsts F} (h : fc.IsWellFormed) {k : ℕ} (hk : k ≤ fc.s) : orderExactly (fc.rootOfUnity ^ 2 ^ (fc.s - k)) (2 ^ k)`
- 303 `theorem IsWellFormed.twoPow_lt_twoPow_numBits … (hk : k ≤ fc.s) : 2 ^ k < 2 ^ fc.numBits`

Facts at the real modulus (namespace `Midfall.Assumptions`, all by kernel `decide`):

- 323 `theorem r_sub_one_eq : r - 1 = 2 ^ 32 * rOddPart`; 326 `rOddPart_odd : rOddPart % 2 = 1`
- 329 `theorem twoAdicity_r : 2 ^ 32 ∣ r - 1 ∧ ¬ 2 ^ 33 ∣ r - 1`
- 347 `theorem orderExactly_dvd_r_sub_one {n : ℕ} (x : Fr r) (h : orderExactly x n) : n ∣ r - 1`
- 352 `theorem twoPow_dvd_r_sub_one_iff (k : ℕ) : 2 ^ k ∣ r - 1 ↔ k ≤ 32`
- 367 `theorem no_orderExactly_above_twoAdicity {k : ℕ} (hk : 32 < k) : ¬ ∃ x : Fr r, orderExactly x (2 ^ k)`
- 381–400 `frRootOfUnity`, `frDelta` (with 391 `frDelta_eq : frDelta = 7 ^ 2 ^ 32`), `frZeta`, `frFc`
- 404 `frRoot_pow_top : frRootOfUnity ^ 2 ^ 32 = 1`; 406 `frRoot_pow_prev : frRootOfUnity ^ 2 ^ 31 = -1`; 410 `frZeta_cube`; 412 `frZeta_ne_one`
- 416 `theorem frFc_isWellFormed : frFc.IsWellFormed`
- 422 `theorem exists_orderExactly_twoPow {k : ℕ} (hk : k ≤ 32) : ∃ x : Fr r, orderExactly x (2 ^ k)`

**Bridge to Mathlib (gap G1).** `orderExactly x n` is exactly the hypothesis list of
`IsPrimitiveRoot.mk_of_lt (ζ : M) (hk : 0 < k) (h1 : ζ ^ k = 1) (h : ∀ l : ℕ, 0 < l → l < k → ζ ^ l ≠ 1) : IsPrimitiveRoot ζ k`
(`M:Mathlib/RingTheory/RootsOfUnity/PrimitiveRoots.lean:107`, §2.1), so
`orderExactly x n → IsPrimitiveRoot x n` is one line and unlocks `X_pow_sub_one_eq_prod`,
`nthRoots_one_nodup`, `card_nthRootsFinset`, `nodal_subgroup_eq_X_pow_card_sub_one`, etc.
`zH_vanishes_iff` above is the pointwise (non-polynomial) version of "the roots of `X^n − 1` are
the `ω^i`"; the polynomial version (`X^n − 1 ∣ p ⟺ p` vanishes on the domain) is not in the
repository.

### 8.4 `Midfall/Proofs/Domain.lean` (154 lines, namespace `Midfall.Proofs`)

- 54 **`theorem powVartime_eq {F : Type} [Field F] (x : F) (n : ℕ) : powVartime x n = x ^ n`**
- 65 `theorem repeatSquare_eq {F : Type} [Field F] : ∀ (i : ℕ) (x : F), EvaluationDomain.new.repeatSquare i x = x ^ 2 ^ i`
- 78 **`theorem domainOk_facts {d : EvaluationDomain (Fr p)} (h : domainOk d = true) : orderExactly d.omega (2 ^ d.k) ∧ d.omega * d.omegaInv = 1 ∧ d.barycentricWeight = ((2 ^ d.k : ℕ) : Fr p)⁻¹`**
  where `domainOk` is the planner's Boolean test (`Midfall/Gen/Plan/Protocol.lean:287`):
  ```lean
  def domainOk {F : Type} [Field F] [DecidableEq F] (d : EvaluationDomain F) : Bool :=
    let sq := fun i => EvaluationDomain.new.repeatSquare i d.omega
    decide (sq d.k = 1) && (d.k == 0 || decide (sq (d.k - 1) ≠ 1)) &&
      decide (d.omega * d.omegaInv = 1) && decide (d.barycentricWeight * ((2 ^ d.k : ℕ) : F) = 1)
  ```
  It does **not** mention `d.n`; whether `d.n = 2 ^ d.k` is tested elsewhere was not checked.
- 92 `theorem domainOk_le {d : EvaluationDomain (Fr r)} (h : domainOk d = true) : d.k ≤ 32`
- 97 `theorem domainOk_inv {d : EvaluationDomain (Fr p)} (h : domainOk d = true) : d.omegaInv = d.omega⁻¹`
- 104 **`theorem rotate_zpow {d : EvaluationDomain (Fr p)} (h : domainOk d = true) (i : Rotation) : d.rotateOmega 1 i = d.omega ^ i.int`** (integer power)
- 119 `theorem rotate_inj {d : EvaluationDomain (Fr p)} (h : domainOk d = true) {a b : Rotation} (he : d.rotateOmega 1 a = d.rotateOmega 1 b) : (2 ^ d.k : Int) ∣ a.int - b.int`
- 138 `def rotPoint (vk : VerifyingKey (Fr p) G) (x : Fr p) (i : Int) : Fr p := vk.domain.rotateOmega x (.value i)`
- 142 `theorem rotPoint_mul (vk : VerifyingKey (Fr p) G) (x : Fr p) (i : ℤ) : rotPoint vk x i = x * rotPoint vk 1 i`
- 149 `theorem rotPoint_inj {vk : VerifyingKey (Fr p) G} (h : domainOk vk.domain = true) {i j : ℤ} (e : rotPoint vk 1 i = rotPoint vk 1 j) : i % (2 ^ vk.domain.k : ℤ) = j % (2 ^ vk.domain.k : ℤ)`
- 48 `theorem r_frMod : r = Midfall.Ir.frMod`

### 8.5 `Midfall/Proofs/Algebra/Field/Interpolation.lean` (290 lines, namespace `Midfall.Proofs.Algebra`)

Imports `Mathlib.LinearAlgebra.Lagrange`. Ties the Reference's executable interpolation to Mathlib:

- 74 **`theorem batchInvert_eq [Field F] [DecidableEq F] (xs : Array F) : (batchInvert xs).1.toList = xs.toList.map (·⁻¹)`** ("0 stays 0, which is the field's `0⁻¹`")
- 96 `def hev [Field F] (x : F) (l : List F) : F := l.foldr (fun c acc => acc * x + c) 0` (Horner value, constant term first)
- 99 `theorem evaluate_eq [Field F] (c : Array F) (x : F) : evaluate c x = hev x c.toList`
- 50 `batch_passes`, 82 `reshape_map`, 104 `hev_step`, 115 `steps_eval`, 131 `hev_add`, 141 `def others`, 144 `others_length`, 150 `others_prod`, 156 `foldl_mul_prod`, 166 `go_eval` (loop invariants)
- 196 `theorem evalPolynomial_one [Field F] [DecidableEq F] (c : Array F) (x : F) (h : 0 < c.size) : evalPolynomial 1 c x = .ok (hev x c.toList)`
- 207 `theorem dup_iff [DecidableEq F] (l : List F) : (l.any fun x => (l.erase x).contains x) = true ↔ ¬ l.Nodup`
- 227 **`interp_eval`**:
  ```lean
  theorem interp_eval [Field F] [DecidableEq F] (n : Nat) (hn : 0 < n) (p e : Nat → F) (x : F)
      (hd : ((List.range n).map p).Nodup) : ∃ c : Array F,
      lagrangeInterpolate ((List.range n).map p).toArray ((List.range n).map e).toArray = .ok c ∧
        evalPolynomial 1 c x = .ok ((Lagrange.interpolate (Finset.range n) p e).eval x)
  ```
- 281 `theorem interp_dup [Field F] [DecidableEq F] (n : Nat) (p e : Nat → F) (hd : ¬ ((List.range n).map p).Nodup) : ∃ f, lagrangeInterpolate ((List.range n).map p).toArray ((List.range n).map e).toArray = .error f`

(Line numbers re-checked with `grep -n` against the file.)

### 8.6 `Midfall/Proofs/Algebra/Field/SetValue.lean` (192 lines) — the multi-open term

Namespace `Midfall.Proofs.Algebra`; imports `Midfall.Reference.Exec.Kzg.MultiOpen`. Lines: `Good` 52, `setVal` 57,
`lbas` 61, `invIn` 64, `nodup_points` 69, `prod_ne_zero_iff_good` 78, `back_step` 96, `barycentric` 104,
`setVal_one` 117, `good_one` 122, `refStep` 135, `fEval_eq` 145, `den_eq` 150, `refStep_ok` 160, `refStep_bad` 173.

```lean
def Good (n : Nat) (p : Nat → F) (x : F) : Prop :=
  (∀ j < n, x ≠ p j) ∧ ∀ j < n, ∀ k < n, j ≠ k → p j ≠ p k
/-- The term of a set: `(q - R(x)) / Π_j (x - p_j)` … -/
noncomputable def setVal (n : Nat) (p e : Nat → F) (q x : F) : F :=
  (q - (Lagrange.interpolate (Finset.range n) p e).eval x) * (∏ j ∈ Finset.range n, (x - p j))⁻¹
def lbas (n : Nat) (p : Nat → F) (j : Nat) : F := ∏ k ∈ (Finset.range n).erase j, (p j - p k)
def invIn (n : Nat) (p : Nat → F) (x : F) (i : Nat) : F := if i < n then x - p i else lbas n p (i - n)
theorem nodup_points (n : Nat) (p : Nat → F) :
    ((List.range n).map p).Nodup ↔ ∀ j < n, ∀ k < n, j ≠ k → p j ≠ p k
theorem prod_ne_zero_iff_good (n : Nat) (p : Nat → F) (x : F) :
    ∏ i ∈ Finset.range (2 * n), invIn n p x i ≠ 0 ↔ Good n p x
theorem back_step (a : Nat → F) (i : Nat) (h : ∏ k ∈ Finset.range (i + 2), a k ≠ 0) : …
theorem barycentric (n : Nat) (p e : Nat → F) (q x : F) (h : Good n p x) :
    q * ∏ j ∈ Finset.range n, (x - p j)⁻¹ -
      ∑ j ∈ Finset.range n, e j * (x - p j)⁻¹ * (lbas n p j)⁻¹ = setVal n p e q x
theorem setVal_one (p e : Nat → F) (q x : F) : setVal 1 p e q x = (q - e 0) * (x - p 0)⁻¹
theorem good_one (p : Nat → F) (x : F) : Good 1 p x ↔ x - p 0 ≠ 0
```
and, for the Reference (`{pr : ℕ} [Fact (Nat.Prime pr)]`):
```lean
def refStep (x2 x3 acc : Fr pr) : (Array (Fr pr) × Array (Fr pr)) × Fr pr → Except Fault (Fr pr) := …
theorem fEval_eq (pointSets qEvalSets : Array (Array (Fr pr))) (qs : List (Fr pr)) (x2 x3 : Fr pr) :
    MultiPrepare.fEval pointSets qEvalSets qs x2 x3 =
      ((pointSets.toList.zip qEvalSets.toList).zip qs).reverse.foldlM (refStep x2 x3) 0 := rfl
theorem den_eq (n : Nat) (p : Nat → Fr pr) (x : Fr pr) :
    ((List.range n).map p).toArray.foldl (fun a p => a * (x - p)) 1 = ∏ j ∈ Finset.range n, (x - p j)
theorem refStep_ok (n : Nat) (hn : 0 < n) (p e : Nat → Fr pr) (q x2 x3 acc : Fr pr) (h : Good n p x3) :
    refStep x2 x3 acc ((((List.range n).map p).toArray, ((List.range n).map e).toArray), q) =
      .ok (acc * x2 + setVal n p e q x3)
theorem refStep_bad (n : Nat) (hn : 0 < n) (p e : Nat → Fr pr) (q x2 x3 acc : Fr pr) (h : ¬ Good n p x3) :
    ∃ f, refStep x2 x3 acc ((((List.range n).map p).toArray, ((List.range n).map e).toArray), q) = .error f
```
**This is the executable-to-mathematics bridge for the SHPLONK-style multi-open:** the Reference's
`MultiPrepare.fEval` is a Horner fold in `x2` of the per-set terms
`setVal = (q_i(x3) − R_i(x3)) / Z_i(x3)` with `R_i` Mathlib's `Lagrange.interpolate` and
`Z_i(x3) = ∏_j (x3 − p_j)` (= `(Lagrange.nodal …).eval x3`, by `Lagrange.eval_nodal`). The security
proof's batched-opening lemma (gap G6) can be stated directly on `setVal`.

### 8.7 `Midfall/Proofs/Algebra/Stages/Entry/Lagrange.lean` and `Stages/Early.lean` — Lagrange values of the Reference in closed form

`Midfall/Proofs/Algebra/Stages/Early.lean` (namespace `Midfall.Proofs.Algebra.Stages`, `{F : Type} [Field F]`):

- 132 `def rowRootT (omega omegaInv : F) (l e : ℕ) : F := omegaInv ^ l * omega ^ e`
- 136 `def lagValueT (k : ℕ) (x w : F) : F := (x ^ 2 ^ k - 1) * ((2 ^ k : ℕ) : F)⁻¹ * ((x - w)⁻¹ * w)`
  — "`(x^n - 1) · n⁻¹ · w / (x - w)`": the barycentric value of the Lagrange basis polynomial of the
  domain point `w`. This is the right-hand side of CompPoly's `eval_basis_rootsOfUnityCoset` at
  `s = 1` (§3.6); the equation `lagValueT k x (ω^i) = (Lagrange.basis … i).eval x` is **not** proved
  in the repository (gap G2).
- 146 `def lagrangeValuesT [DecidableEq F] (k l : ℕ) (omega omegaInv x : F) (inst : List F) : Option (Lagr F)` (returns `none` when `x ^ 2 ^ k = 1`; fields `xn l0 lLast lBlind instEval`)
- 164 `def lagrangeT … : Option (Lagr (Fr q))`

`Midfall/Proofs/Algebra/Stages/Entry/Lagrange.lean` (namespace `…Stages.Entry` for the first group):

- 64 `def rowRoot (omega omegaInv : F) (i : ℤ) : F := if 0 ≤ i then omega ^ i.toNat else omegaInv ^ i.natAbs`
- 68 `theorem rotateOmega_eq [DecidableEq F] (d : EvaluationDomain F) (v : F) (i : ℤ) : d.rotateOmega v (.value i) = v * rowRoot d.omega d.omegaInv i`
  (unconditional: no hypothesis on the domain)
- 76 `theorem rowRoot_table {omega omegaInv : F} (h : omega * omegaInv = 1) (l e : ℕ) : rowRoot omega omegaInv ((e : ℤ) - l) = rowRootT omega omegaInv l e`
- 92 **`lIRange_eq`**:
  ```lean
  theorem lIRange_eq [DecidableEq F] {d : EvaluationDomain F} {k : ℕ}
      (hw : d.barycentricWeight = ((2 ^ k : ℕ) : F)⁻¹) (x : F) (rs : List ℤ) :
      (d.lIRange x (x ^ 2 ^ k) rs).toList =
        rs.map fun i => lagValueT k x (rowRoot d.omega d.omegaInv i)
  ```
  ("There is no condition on `x`: where `x` is a root, both sides have the inverse of 0, which is 0.")
- 105 `theorem lIRange_table … (h : d.omega * d.omegaInv = 1) (hw : …) (x : F) (l n : ℕ) : (d.lIRange x (x ^ 2 ^ k) ((List.range n).map fun i : ℕ => -((l : ℕ) : ℤ) + (i : ℤ))).toList = (List.range n).map fun e => lagValueT k x (rowRootT d.omega d.omegaInv l e)`
- 118 `theorem public_sum (v : ℕ → F) (l : List F) : (List.zip l ((List.range l.length).map v)).foldl (fun a e => a + e.1 * e.2) 0 = (l.zipIdx.map fun a => v a.2 * a.1).sum`
- 172 **`Entry.lagrangeTriple_eq`**:
  ```lean
  theorem Entry.lagrangeTriple_eq {k bf : ℕ} (hb : vk.cs.blindingFactors = .ok bf)
      (h : vk.domain.omega * vk.domain.omegaInv = 1)
      (hw : vk.domain.barycentricWeight = ((2 ^ k : ℕ) : Fr r)⁻¹) (x : Fr r) :
      lagrangeTriple vk x (x ^ 2 ^ k) =
        let v := fun e => lagValueT k x (rowRootT vk.domain.omega vk.domain.omegaInv (bf + 1) e)
        .ok ⟨v 0, ((List.range bf).map fun j => v (1 + j)).sum, v (bf + 1)⟩
  ```
  i.e. the Reference's `l_last = L_{-(bf+1)}(x)`, `l_blind = ∑_{j<bf} L_{-(bf)+j}(x)`, `l_0 = L_0(x)`
  (`lagrangeTriple` is `Midfall/Reference/Exec/Verifier.lean:296`).
- 159 `lagrange_none`, 211 `lagrange_values` — the same facts under the generator's plan
  (`Plan.of I z = .ok p`) and the first half of a Reference run (`FirstHalf …`); these are tied to
  the contract generator and are less directly reusable. Note these are stated at the concrete
  modulus `r` (`Fr r`), not at a generic `p`.

`Midfall/Proofs/Algebra/Stages/TranscriptVAlgebra.lean:77` `lIRange_size … : (d.lIRange x xn rs).size = …` (tail not copied) and `:90` `publicEval_run` (the instance evaluation of the Reference).

### 8.8 The typed stages: a closed form of what the Reference computes

The refinement proof factors through a "typed program" on field elements and group elements, and
its V-groups (`docs/STAGES.md` §6; not read in this report) prove that the **Reference** computes
the same values. For the security proof these are candidate *intermediate specifications* between
`Reference.verify` and the abstract protocol, with the caveat that they are stated for keys the
generator's planner accepts (`Plan.of I z = .ok p`) and at the concrete modulus `r`.

`Midfall/Proofs/Algebra/Stages/Opening.lean` (multi-open, group V6):

- 148 `def powT (trunc : Bool) (x : Fr r) (i : Nat) : Fr r := if trunc then truncate frFc.numBits (x ^ i) else x ^ i`
- 163 `theorem powT_list (trunc : Bool) (x : Fr r) (n : Nat) : (if trunc then truncatedPowers frFc.numBits x n else powers x n) = (List.range n).map (powT trunc x)`
- 187 `def setPointsT (x : Fr r) : Array (Array (Fr r)) := (p.sets.map fun s => (s.rots.map (rotPoint vk x)).toArray).toArray`
- 193 `def setEvalT (s : PointSet) : List (Fr r) := s.rots.map fun rot => (s.coms.zipIdx.map fun (c, i) => powT (cutT p) rd.x1 i * evalT p rd q c rot).sum`
- 204 `def fEvalT : Except Fault (Fr r) := MultiPrepare.fEval (setPointsT p vk rd.x) (setEvalsT p rd q) rd.qEvals rd.x2 rd.x3`
- 210 `def vT (fe : Fr r) : Fr r := ((List.range p.sets.length).map fun s => powT (cutT p) rd.x4 s * rd.qEvals.getD s 0).sum + powT (cutT p) rd.x4 p.sets.length * fe`
- 217 `def finalComT : G := (p.sets.zipIdx.map fun (S, s) => (S.coms.zipIdx.map fun (c, i) => gsmul (powT (cutT p) rd.x1 i * powT (cutT p) rd.x4 s) (comT p vk rd q lin c)).prod).prod * gsmul (powT (cutT p) rd.x4 p.sets.length) (rd.ptNamed p.protocol .fCom)`
- 225 `def pairT (fe : Fr r) : PairIn G := let pi := rd.ptNamed p.protocol .pi; { lhs := pi, rhs := finalComT p vk rd q lin * (gsmul (vT p rd fe) g)⁻¹ * gsmul rd.x3 pi }`
  — so the final check is `e(π, [τ]₂) = e(finalCom − v·G + x3·π, G₂)` in additive notation.
- 236 `def openingT : Option (PairIn G) := (fEvalT p vk rd q).toOption.map (pairT p vk g rd q lin)`
- 265 `theorem openingT_isSome_iff (hne : ∀ s ∈ p.sets, s.rots ≠ []) (hq : rd.qEvals.length = p.sets.length) : (openingT p vk g rd q lin).isSome ↔ ∀ s ∈ p.sets, Good s.rots.length (fun j => rotPoint vk rd.x (s.rots.getD j 0)) rd.x3`
- `Midfall/Proofs/Algebra/Stages/OpeningRef.lean`: 60 `dual_eval` (the two sides of the `DualMSM`),
  70 `structure V6Hyp`, 149 `opening_sound` ("if the typed opening has a value, the run of the
  Reference succeeds with it"), 160 `opening_complete` ("if the run of the Reference succeeds, the
  typed opening has its value"). Signatures not copied (they carry ~14 parameters).
- `Midfall/Proofs/Algebra/Stages/OpeningGroups.lean`: 86 `theorem gsmul_list_prod (s : Fr r) (l : List G) : gsmul s l.prod = (l.map (gsmul s)).prod`;
  92 `theorem gsmul_mul_scalar (s t : Fr r) (Q : G) : gsmul (s * t) Q = gsmul t (gsmul s Q)`; 97 `finalComT_eq_sets`.
  `gsmul` is `Midfall/Reference/Exec/Kzg/Msm.lean:68`
  (`def gsmul {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] (s : Fr p) (Q : G₁) : G₁`).
- `Midfall/Proofs/Algebra/Stages/OpeningMsm.lean`: `msm_eval_wf`, `eval_addMsm`, `eval_scale`, `vCalc_ok`, `finalCom_ok`, `eval_final` (MSM evaluation is a homomorphism; names from the module docstring).

`Midfall/Proofs/Algebra/Stages/Quotient.lean` (identities, groups V4/V5):
`IdIn` (78), `exprT` (158), `compT` (163), `gateIdsT` (178), `permIds` (184), `othersSum` (190),
`lookupVals` (203), `lookupIds` (217), `trashIds` (223), `identsT` (230, "all identities, in the
order of the Reference"), `quotientT` (259). Comparison with the Reference in
`Stages/QuotientV/{Identities,Linearize,Lookup,Linear,Collect,Shapes}.lean` (`partiallyVia_ok`,
`linearize_ok`, `linearize_err`, `lookup_ok` — names from docstrings; statements not read).
`Stages/Linearization.lean`: `linStage k x` = `(x^(2^k - 1), 1 - x^(2^k))`, "the Reference has the
same two values as `AlgebraRead.splittingFactor` and `1 - AlgebraRead.xn`
(`Reference/Exec/Verifier.lean:894-895`)".

**None of these files contains a statement of the form "identity holds at all domain points ⟹
quotient exists" or any polynomial-level (as opposed to evaluation-level) fact.** The whole
existing tree is evaluation-level: it says what numbers the verifier computes from the numbers it
reads. The polynomial layer (commitments ↔ polynomials, vanishing ⟹ divisibility, degree bounds,
Schwartz–Zippel) is entirely new work.

### 8.9 Identity shapes of the Reference (read from `Reference/Exec`, needed to size the gaps)

Copied from the port (formulas are in the code; line numbers of the `def`s):

- **Permutation** (`Midfall/Reference/Exec/Permutation.lean:375` `expressions`), with
  `chunkLen := csDegree - 2`, sets `z_0 … z_l`:
  1. `l0 * (1 - z_0(x))`
  2. `(z_l(x)^2 - z_l(x)) * lLast` — the last value is **0 or 1**, not `= 1`
  3. `(z_i(x) - z_{i-1}(ω^last·x)) * l0` for `i ≥ 1`
  4. per chunk: `(z_i(ωx)·∏_j (w_j(x) + β·σ_j(x) + γ) − z_i(x)·∏_j (w_j(x) + β·x·δ^{c·chunkLen + j} + γ)) * (1 - (lLast + lBlind))`
- **LogUp** (`Midfall/Reference/Exec/Logup.lean:255` `expressions`), with
  `compress es = fold (acc * θ + eval)`, `t := compress tableExpressions`, `f_j := compress input_j`:
  1. boundary `(l0 + lLast) * Z(x)`
  2. per chunk `c`: `h_c(x) * ∏_{j∈c}(f_j + β) − ∑_{j∈c} ∏_{j'≠j}(f_{j'} + β)` (the port computes the
     partial products as `product * (f_j+β)⁻¹` and **panics** if a factor is 0 — `logup.rs:460`)
  3. accumulator `((Z(ωx) − Z(x) − sel * ∑_c h_c(x)) * (t + β) + m(x)) * (1 − (lLast + lBlind))`
- **Trash** (`Midfall/Reference/Exec/Trash.lean:169` `expressions`):
  `compressed − (1 − q) * trashEval`, `compressed = fold (acc * trashChallenge + eval)` over the
  constraint expressions.
- **Multi-open** (`Midfall/Reference/Exec/Kzg/MultiOpen.lean`): `x1`, `x2` squeezed (:315–316); with
  `truncatedChallenges` the `x1` batching weights are `truncatedPowers fc.numBits x1 n` (:186),
  `x3 := truncate fc.numBits x3raw` (:342), the `x4` weights are `truncatedPowers fc.numBits x4 size`
  (:240, :250); `x2` enters by Horner (`acc * x2 + term`, :215) and is not truncated.
  `Midfall/Reference/Exec/Arith.lean:319`:
  ```lean
  def truncate {p : ℕ} [Fact (Nat.Prime p)] (numBits : Nat) (scalar : Fr p) : Fr p :=
    let nbBytes := divCeil (divCeil numBits 8) 2
    let bytes := ByteArray.mk (((frToRepr scalar).data.toList.take nbBytes).toArray)
    Nat.cast (bytesToNatLE bytes)
  def truncatedPowers {p : ℕ} [Fact (Nat.Prime p)] (numBits : Nat) (base : Fr p) (n : Nat) : List (Fr p) :=
    (powers base n).map (truncate numBits)                                   -- :342
  ```
  matching Rust `W/proofs/src/utils/arithmetic.rs:247-257`
  (`truncated_powers(base) = powers(base).map(truncate)`). **Each power is truncated separately**
  (low 16 bytes of `x^i mod p` for a 255-bit field), so in the deployed build
  (`formal/docs/SPEC.md:278`: "The Nightfall build enables `truncated-challenges` and
  `keccak-transcript`") the batching weights are `(1, trunc(x), trunc(x²), …)`, which is **not a
  polynomial in the challenge**. See §9, G7 — this is the most consequential finding of this report.

### 8.10 Upstream lemmas found late that belong with §1/§4 (batching)

`A:ArkLib/Data/Polynomial/GeneratorBatch.lean` (no `sorry`; namespace `Polynomial`, `{F : Type*} [Field F] {k d : ℕ}`):

- 29 `noncomputable abbrev generatorBatch (f : Fin k → F[X]) (w : Fin k → F) : F[X] := ∑ i, w i • f i`
- 32 `theorem generatorBatch_eval (f : Fin k → F[X]) (w : Fin k → F) (ζ : F) : (generatorBatch f w).eval ζ = ∑ i, w i * (f i).eval ζ`
- 49 `theorem zeroOn_generatorBatch {H : Finset F} {f : Fin k → F[X]} (hf : ∀ i, ZeroOn H (f i)) (w : Fin k → F) : ZeroOn H (generatorBatch f w)`
- 68 `theorem zeroOn_generatorBatch_dotProduct {H : Finset F} {f : Fin k → F[X]} {w : Fin k → F} {ζ : F} (hζ : ζ ∈ H) (h : ZeroOn H (generatorBatch f w)) : dotProduct w (fun i => (f i).eval ζ) = 0`
- 78
  ```lean
  theorem prob_zeroOn_generatorBatch_le_of_pointwise {F S : Type} [Field F]
      [SampleableType S] {k : ℕ}
      (G : CoreDefinitions.Generator S (Fin k) F) {ε : ℝ≥0∞}
      (hG : ∀ v : Fin k → F, v ≠ 0 →
        Pr{let s ← $ᵗ S}[dotProduct (G s) v = 0] ≤ ε)
      {H : Finset F} {f : Fin k → F[X]} (hf : ¬ ∀ i, ZeroOn H (f i)) :
      Pr{let s ← $ᵗ S}[ZeroOn H (generatorBatch f (G s))] ≤ ε
  ```
- 112 `noncomputable def powerBatch (f : Fin k → F[X]) (α : F) : F[X] := generatorBatch f (fun i => α ^ i.val)`; 116 `powerBatch_eval`; 132 `zeroOn_powerBatch`; 137 `natDegree_powerBatch_le`.

`A:ArkLib/Data/CodingTheory/ProximityGenerator/Basic.lean` (no `sorry` in the file):

- 65 `abbrev Generator (S ℓ F : Type) : Type := S → (ℓ → F)`
- 69 `def IsZeroEvadingGenerator {S : Type} [Nonempty S] [Fintype S] [SampleableType S] (G : Generator S ℓ F) (ε_ze : I) : Prop := (sSup {y | ∃ v : ℓ → F, v ≠ 0 ∧ y = Pr{let x ←$ᵗ S}[dotProduct (G x) v = 0]}) ≤ ENNReal.ofReal ε_ze`

`A:ArkLib/Data/CodingTheory/ProximityGenerator/ZeroEvading.lean` (no `sorry`; `{F : Type} [Field F] [Fintype F] [SampleableType F]`):

- 38 `abbrev powerBatchGenerator (F : Type) [Field F] (k : ℕ) : Generator F (Fin k) F := fun a i => univariatePowersGenerator F k a i.castSucc`
- 43 `theorem prob_dotProduct_powerBatchGenerator_eq_zero_le {k : ℕ} (v : Fin k → F) (hv : v ≠ 0) : Pr{let a ← $ᵗ F}[dotProduct (powerBatchGenerator F k a) v = 0] ≤ ((k - 1 : ℕ) : ℝ≥0∞) / Fintype.card F`
- 69 `theorem isZeroEvadingGenerator_of_prob_le … (hG : ∀ v : ℓ → F, v ≠ 0 → Pr{let s ← $ᵗ S}[dotProduct (G s) v = 0] ≤ (ε : ℝ≥0∞)) : IsZeroEvadingGenerator G (cappedError ε)`
- 83 `theorem isZeroEvadingGenerator_powerBatchGenerator (k : ℕ) : IsZeroEvadingGenerator (powerBatchGenerator F k) (cappedError ((k - 1 : ℕ) / Fintype.card F : ℝ≥0))`

This "batching = dot product with a generator; soundness = zero evasion of the generator" abstraction
is **exactly the right interface for the Reference's batching steps**, because it does not assume the
weights are powers. It is the form in which the truncated-powers problem (G7) can be isolated as a
single hypothesis. (Whole-field `$ᵗ F` for the powers lemma; the counting form over a finset is a
few lines from `card_eval_zero_le_natDegree`.)

`A:ArkLib/Data/Polynomial/AffineFactorBadChallenge.lean` (no `sorry`; `{U F : Type} [Field F]`):

- 25 `def BadChallenge (W label : U → F) (β γ : F) : Prop := ∃ u, W u + β * label u + γ = 0`
- 29 `factor_eq_zero_iff`, 35 `existsUnique_bad_gamma (W label : U → F) (u : U) (β : F) : …` ("for every factor and multiplicative challenge there is exactly one bad additive challenge")
- 65 `prob_badChallenge_le [Fintype U] (W label : U → F) : …` ("the chance of a zero factor among `|U|` factors is at most `|U| / |F|`"; statement tails not copied)

This is the "a grand-product factor vanishes" bad event needed for the halo2 permutation argument's
`z_last ∈ {0,1}` case (8.9) and for the LogUp denominators.

`C:CompPoly/ToMathlib/Polynomial/Roots.lean:48`
```lean
lemma prod_X_sub_C_dvd_prod_mul_sub [Field R] {ι : Type*} [DecidableEq ι]
    (s E : Finset ι) (hE : E ⊆ s) (a : ι → R) (hinj : Set.InjOn a s)
    (f b : R[X]) (hagree : ∀ i ∈ s \ E, f.eval (a i) = b.eval (a i)) :
    (∏ i ∈ s, (X - C (a i))) ∣ (∏ i ∈ E, (X - C (a i))) * (f - b)
```

---

## 9. Gaps: what must be proved locally, with difficulty estimates

Scale: **trivial** (< 20 lines), **easy** (20–100), **medium** (100–400), **hard** (> 400 or a
real mathematical obstacle). Estimates are for the *mathematical* lemma, stated over an abstract
field and plain functions/polynomials, excluding the refinement to `Reference.verify`.

| # | Lemma to prove locally | Ingredients found (section) | Difficulty |
|---|---|---|---|
| G1 | `orderExactly x n → IsPrimitiveRoot x n`; and for `ω` primitive `n`-th root: `(∀ i < n, p.eval (ω^i) = 0) ↔ (X^n − 1) ∣ p` | `IsPrimitiveRoot.mk_of_lt`, `X_pow_sub_one_eq_prod`, `nthRootsFinset`, `card_nthRootsFinset` (§2.1–2.2); CompPoly `prod_X_sub_C_dvd`; ArkLib `zeroOn_iff_nodal_dvd`, `ZeroOn.existsUnique_quotient`; `nodal_subgroup_eq_X_pow_card_sub_one` or CompPoly `nodal_rootsOfUnityCoset` (§2.3); local `zH_vanishes_iff`, `orderExactly.pow_inj_on` (§8.3) | trivial + easy |
| G2 | `lagValueT k x (ω^i) = (Lagrange.basis D id (ω^i)).eval x` for `D` the domain as a `Finset`, `x ∉ D`; hence `lagrangeTriple` = evaluations of `L_0`, `L_last`, `∑ L_blind`; and `publicEvalOf` = evaluation of the instance interpolant | CompPoly `eval_basis_rootsOfUnityCoset` at `s = 1` (§3.6); `lIRange_eq`, `lagrangeTriple_eq` (§8.7); `(2^k : F) ≠ 0` from `domainOk_facts` (weight is an inverse with `w * 2^k = 1`) | easy |
| G3 | Counting form of the univariate root bound over a finset, and of "∑ α^i·e_i = 0" (`powers` zero-evasion): `#{α ∈ S | ∑ i, α^i * e i = 0} ≤ k − 1` for `e ≠ 0` | CompPoly `card_eval_zero_le_natDegree` (§1.4); ArkLib `prob_dotProduct_powerBatchGenerator_eq_zero_le` is the whole-field `Pr` form (§8.10) | easy |
| G4 | **Permutation argument (halo2 shape, 8.9).** From identities 1–4 on the domain: `z_l(ω^u)·∏ L = ∏ R` (division-free telescoping across chunks and rows `< u`), `z_l(ω^u) ∈ {0,1}`; hence either a factor vanishes (`BadChallenge`) or the fingerprint is 0; conclude `W ∘ σ = W` on the usable rows unless `(β, γ)` is in a set of size `≤ (|U|−1)·|S| + |U|·|S|` | ArkLib `PermutationFingerprint.polynomial_ne_zero`, `totalDegree_polynomial_le`, `eval_polynomial`, `AffineFactorBadChallenge` (§4.4, §8.10); `card_filter_eval_eq_zero_le`/`schwartz_zippel_counting` (§1.2); `prod_range_succ`, `prod_range_induction` (§4.3); injectivity of `(i, j) ↦ δ^i·ω^j` must be a `KeyOf` field | medium |
| G5 | **LogUp (8.9 shape).** From boundary/helper/accumulator identities on the domain and non-vanishing denominators: `∑_{usable r} (sel_r·∑_j 1/(f_j(r)+β) − m_r/(t_r+β)) = 0`; if the weighted-multiset relation `∀ a, ∑_{(r,j): f_j(r)=a} sel_r = ∑_{r: t_r=a} m_r` (in `F`) fails, this holds for at most `(#cells − 1)` values of `β ∈ S`, plus `≤ #cells` values where a denominator vanishes; then lookup inclusion from the relation using `#cells < char F` | `Finset.sum_range_sub` (§4.3); `quo_add_sum_rem_div_unique` / `quo_mul_prod_add_sum_rem_mul_prod_unique` or `Transcendental.linearIndependent_sub_inv` + `RatFunc.transcendental_X` (§5.2–5.3); `Finset.sum_multiset_map_count` (§4.3); `CharP.natCast_injOn_Iio`, `ZMod.natCast_eq_zero_iff` (§5.5); `card_eval_zero_le_natDegree` | medium (single column); medium–hard with the `θ`-compression of tuples (a second Schwartz–Zippel step over `θ`, or a bivariate argument via `schwartz_zippel_counting`) |
| G6 | **Multi-open algebra.** From "for each point set `i`, `q_i − R_i` has the claimed evaluation relation at `x3`", i.e. `f(x3) = ∑_i x2^{·}·(q_i(x3) − R_i(x3))/Z_i(x3)` with `f` a polynomial: for all but `≤ D + ∑|set_i|` values of `x3 ∈ S` and `≤ (#sets − 1)` values of `x2`, each `Z_i ∣ q_i − R_i`, i.e. each `q_i` agrees with `R_i` on its points; then un-batch `q_i = ∑_k w_k(x1)·p_k` with the `x1` generator; and the `x4`-batched single-point KZG check | local `setVal`, `Good`, `refStep_ok`, `fEval_eq`, `barycentric`, `interp_eval` (§8.5–8.6); `Lagrange.interpolate`, `eq_interpolate_iff`, `nodal`, `eval_nodal` (§3); `dvd_iff_isRoot`, `X_sub_C_dvd_sub_C_eval`, `div_modByMonic_unique` (§2.4); CompPoly `prod_X_sub_C_dvd`, `prod_X_sub_C_dvd_prod_mul_sub`; ArkLib `zeroOn_iff_nodal_dvd`, `generatorBatch` (§8.10) | medium–hard (300–600 lines; pure algebra, no new idea) |
| **G7** | **Zero-evasion of the truncated-powers generator** `x ↦ (trunc(x^0), trunc(x^1), …, trunc(x^{k−1}))` used for the `x1` and `x4` batching when `truncatedChallenges` is on (the deployed build) | none: the weights are not a polynomial in `x`, so Schwartz–Zippel/root counting does not apply. For `k ≤ 2` the weights are `(1, trunc x)` and the bound is a fibre count (`≤ ⌈p/2^128⌉` preimages). For `k ≥ 3` I found no argument and no upstream lemma | **mathematical obstacle** — see below |
| G8 | **Vanishing/quotient argument.** (i) `y`-batching by Horner (`acc * y + v`): a nonzero vector of identity polynomials stays nonzero for all but `≤ m − 1` values of `y` — per evaluation point this is G3; at polynomial level use `generatorBatch`/coefficientwise; (ii) `C(x) = h(x)·(x^n − 1)` at a random `x ∈ S` ⇒ `C = h·(X^n − 1)` unless `x` is one of `≤ deg` roots; then G1; (iii) `h = ∑ X^{i(n−1)}·h_i` limbs (`linStage`); (iv) degree bound of the identity polynomial from the `Expression` tree | `card_eval_zero_le_natDegree`; ArkLib `prob_eval_eq_mul_nodal_le`, `natDegree_sub_mul_nodal_le`, `sub_mul_nodal_ne_zero` (§2.3) (whole-field `Pr`; reuse the `natDegree`/`ne_zero` lemmas, redo the count over `S`); `compute_degree`; `natDegree_mul_le` (`M:…/Degree/Defs.lean:466`), `natDegree_sum_le_of_forall_le` (`M:…/Polynomial/BigOperators.lean:65`), `natDegree_comp_le : natDegree (p.comp q) ≤ natDegree p * natDegree q` (`M:…/Degree/Lemmas.lean:33`) | (i)–(iii) easy–medium; (iv) medium (structural induction over `Expression`, with rotations as `p.comp (C (ω^k) * X)`) |
| G9 | Counting ↔ `Pr` adapters: injective decoding (adapter A) and bounded-fibre decoding (adapter B) of §6.5; `#{c | bad (dec c)} ≤ k·#{x ∈ image | bad x}` | `prEvent_uniformSample_le_div_iff`, `prEvent_uniformSample`, `prEvent_uniformSelectFinset` (§6.3); `Finset.card_image_of_injective` (`M:Mathlib/Data/Finset/Card.lean:257`), `Finset.filter_image` (`M:Mathlib/Data/Finset/Image.lean:460`), `Finset.card_biUnion_le` (`M:Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:1008`) | easy |
| G10 | `AdmissiblePairing` API: `e (ofMul (g₁^a.val)) (ofMul (g₂^b.val)) = (a*b) • e (ofMul g₁) (ofMul g₂)`; `c • e g₁ g₂ = 0 ↔ c = 0`; discrete logs exist in `G₁`, `G₂`; hence the `DualMSM` check `e(left, [τ]₂)·e(right, −g₂) = 1` ⟺ `rustEq xL xR τ` | `map_smul₂`, `map_smul`, `map_neg₂` (§7.1); `Nat.cast_smul_eq_nsmul`, `ZMod.natCast_zmod_val`; ArkLib `exists_zmod_power_of_generator`, `orderOf_eq_prime_of_ne_one` (§7.3); local `rustEq_iff`, `pairing_reorder`, `dualMsm_scale_check` (§8.1); `smul_eq_zero` in a module over a field | easy (80–150 lines) |
| G11 | Linearisation algebra: the opened value of the linearised commitment at `x` equals the batched identity at `x` (linear in the committed selector/quotient polynomials with coefficients that depend on `x`, `y`, evaluations) | `eval_finsetSum`, `eval_smul`, `eval_mul`, `evalRingHom` (§2.6); local typed stage `quotientT`, `linStage` (§8.8) | easy–medium |
| G12 | Trash argument: `compressed(r) = (1 − q(r))·trash(r)` on all rows ⇒ on rows with `q(r) = 1` every constraint is 0, unless `τ` is one of `≤ n·(m − 1)` values (union over rows of G3) | G3; `Finset.card_biUnion_le` (`M:Mathlib/Algebra/BigOperators/Group/Finset/Basic.lean:1008`) | easy |
| G13 | Rotations at polynomial level: `(p.comp (C (ω^k) * X)).eval x = p.eval (ω^k * x)`, and the row shift `ω^k·ω^j = ω^{(j+k) mod n}` | `eval_comp` (§2.6); local `rotate_zpow`, `rotPoint_mul`, `rotate_omega_mod_form`, `rotate_omega_neg` (§8.3–8.4) | trivial–easy |
| G14 | Telescoping in a field | use the division-free forms (§4.3) — no `GroupWithZero` lemma exists | trivial |

### G7 in detail (truncated powers)

Facts (all read from source, §8.9): with `truncatedChallenges` the Reference uses
`truncatedPowers fc.numBits x1 n` and `truncatedPowers fc.numBits x4 n`, defined as
`(powers base n).map (truncate numBits)`; `truncate` keeps the low
`divCeil (divCeil numBits 8) 2` bytes (16 bytes for a 255-bit field) of the canonical
representative. The Rust source says the same (`proofs/src/utils/arithmetic.rs:247-257`) and carries
its own warning comment at `:240-245` ("128 bits may not be enough entropy depending on the
application…"). `formal/docs/SPEC.md:278` states that the deployed (Nightfall) build enables
`truncated-challenges`. `formal/docs/accumulator-study.md:76-77` reports the same pattern for the
accumulator's batching scalars ("`rs = (r^i)_i`, each truncated to its low 16 bytes").

Consequences for the specification:

1. The batching soundness step is "for a fixed non-zero vector `v` of opening errors,
   `∑_i trunc(x^i)·v_i = 0` only for few `x`". With true powers this is a root count (`≤ k − 1`).
   With truncated powers the left side is not a polynomial in `x`, and I know of no elementary
   bound on the number of solutions for `k ≥ 3`; a heuristic count (treating `trunc(x^i)` as
   independent uniform 128-bit values) gives about `p / 2^128` solutions, i.e. probability
   `≈ 2^{-128}`, but that is a heuristic, not a proof. **I could not find any lemma, paper
   reference or note in the repository that justifies it** (I searched `formal/docs` for
   "truncated"; I did not search the literature).
2. Therefore the information-theoretic layer cannot be closed for the deployed feature set without
   either (a) an explicit, named hypothesis — recommended form, in counting style and compatible
   with ArkLib's `IsZeroEvadingGenerator` (§8.10):
   ```lean
   /-- Zero evasion of a weight generator over a challenge set, counting form. -/
   def ZeroEvadingOn {F : Type*} [Field F] [DecidableEq F] {k : ℕ}
       (G : F → Fin k → F) (S : Finset F) (d : ℕ) : Prop :=
     ∀ v : Fin k → F, v ≠ 0 → (S.filter fun x => ∑ i, G x i * v i = 0).card ≤ d
   ```
   (a *proposal*, not an existing definition) proved for `G x i = x ^ (i : ℕ)` with `d = k − 1`
   (G3) and **assumed** for `G x i = truncate nb (x ^ (i : ℕ))` with a stated `d`; or (b)
   restricting the headline theorem to `truncatedChallenges = false` and giving the truncated
   build a conditional corollary. Either way the hypothesis must be visible in the theorem
   statement and in the concrete error bound; it must not be hidden inside a definition.
3. The other truncation, `x3 := truncate fc.numBits x3raw`, is harmless: it is a genuine truncated
   *challenge* (the evaluation point ranges over the finset of 128-bit values), handled by
   counting over `S` and adapter B of §6.5 (fibres of `truncate` on the field have at most
   `⌈p / 2^128⌉` elements; exact fibre bound to be proved, easy).
4. `x2` is used by Horner (`acc * x2 + term`), a true polynomial in `x2`; `y`, `θ`, the trash
   challenge likewise (`acc * c + eval` folds, §8.9). Only the `x1`/`x4` weight lists (and the
   accumulator's `r`-powers, per `accumulator-study.md`) are affected.

### Things that are *not* gaps (available upstream, reuse directly)

- Multivariate Schwartz–Zippel, counting and `Pr` forms (§1.1–1.2).
- Univariate root bounds, `eq_zero_of_natDegree_lt_card_of_eval_eq_zero` etc. (§1.3).
- Lagrange interpolation, uniqueness, barycentric form, nodal polynomial (§3).
- `∏(X − C a)` injectivity on multisets (`ofMultiset_injective`, §4.1).
- Partial-fraction existence and uniqueness (§5.2); linear independence of `(X − a)⁻¹` (§5.3).
- Characteristic lemmas (§5.5).
- Union bound and bind/product rules for `Pr` (§6.3).
- Prime-order ⇒ cyclic, `ZMod p`-module structure, bilinear maps as curried linear maps (§7.1).
- Executable ↔ mathematics bridges for the Reference: `powVartime_eq`, `batchInvert_eq`,
  `interp_eval`, `lIRange_eq`, `rotate_zpow`, `fEval_eq`/`refStep_ok` (§8.4–8.7).

### Things to avoid

- `PMF.uniformOfFintype`/`PMF.uniformOfFinset` (deprecated aliases to `Measure` declarations at the pin, §6.1).
- `RatFunc.eval` (conditional homomorphism, §5.1) and `logDeriv` (analytic, or `Differential`-based
  with no `RatFunc` instance, §5.4).
- `CharZero`-only lemmas about derivatives and multiplicities (§4.2).
- `prod_range_div` in a field (needs `CommGroup`, §4.3).
- Whole-field `Pr{… ← $ᵗ F}` lemmas of ArkLib as the *statement* language of the IT layer (they
  cannot express truncated challenge sets, §6.5); reuse their algebraic lemmas instead
  (`polynomial_ne_zero`, `totalDegree_polynomial_le`, `natDegree_sub_mul_nodal_le`, …).

---

## 10. Summary of recommendations

1. **Statement language of the IT layer: plain counting over an arbitrary `Finset` of challenges**
   (§6.5), with two small adapters to VCVio's `Pr{…}[…]` (G9). All primitives exist at the pins.
2. **Batching steps: state them against a weight generator with a zero-evasion bound** (§8.10, G7),
   so that the true-powers case is a theorem and the truncated-powers case is one explicit
   hypothesis. Decide with the user whether the headline theorem covers the deployed
   (`truncatedChallenges = true`) build conditionally, or only the untruncated build.
3. **Domain: bridge `orderExactly` to `IsPrimitiveRoot` once (G1)** and take the domain facts from
   `domainOk_facts` (or put them in `KeyOf`), since the key's domain record is not tied to its `k`
   by the type (§8.2).
4. **LogUp via partial-fraction uniqueness in denominator-cleared form** (§5.2), never via
   `logDeriv`/`RatFunc.eval`; inclusion needs `#cells < char F` (`CharP.natCast_injOn_Iio`).
5. **Permutation via ArkLib's `PermutationFingerprint`** (§4.4) plus the `z_last ∈ {0,1}` case
   through `AffineFactorBadChallenge` (G4).
6. **Multi-open on top of the existing `setVal`/`refStep_ok`/`interp_eval`** (§8.5–8.6), which
   already equate the Reference's `fEval` with Mathlib's `Lagrange.interpolate`.
7. **Pairing: keep `AdmissiblePairing`**; add the small exponent API (G10); note the three
   interface differences with ArkLib's KZG variables (universe `Type`, `Fact (0 < p)`,
   `DecidableEq` as instances; §7.3).
8. **`sorry` policy:** every upstream file cited here is textually `sorry`-free (§6.6), but closure
   freedom must be checked with `#print axioms` in the compiled skeleton; this report ran no Lean.

### What was not verified

- No Lean was run: every statement is copied from source text; none was elaborated. Signatures
  marked "tail not copied" are incomplete by design.
- Implicit-variable contexts (`variable` lines) were read for the main lemmas but not for every
  item in the tables; instance arguments may differ slightly from what the one-line listings suggest.
- `docs/STAGES.md`, `Stages/QuotientV/*`, `Stages/OpeningRef/*` and `Schedule/*` were read only
  through module docstrings and declaration lists.
- Whether `domainOk` (or another planner test) pins `d.n = 2 ^ d.k`.
- How the Reference transcript maps hash output to a field challenge (fibre sizes for adapter B):
  `Midfall/Reference/Exec/Transcript.lean` was not read.
- No literature search was done for the soundness of truncated-power batching (G7).
