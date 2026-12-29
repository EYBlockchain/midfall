import MidfallSecurity.Opening.Rounds
import MidfallSecurity.Opening.Code.Grouping
import MidfallSecurity.Opening.Code.BuildQ
import MidfallSecurity.Opening.Code.FEval
import MidfallSecurity.Opening.Code.Final
import MidfallSecurity.Opening.Code.Run
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Opening.Guard: from the executable `multiPrepare` to the grouped formulas, and the layer's theorem

* What this file is: the link between the three phases of the Reference's multi-open
  (`phaseA`, `phaseB`, `phaseC`, `Reference/Exec/Kzg/MultiOpen.lean:297-379`) and the
  polynomial formulas of `Opening/Rounds` (R/05 §3.5, code lemmas 1-5), then `opening_sound`:
  for a grouping `Γ` that describes the run (`DescribesRun`), the pairing check under `SrsOf`
  gives true claims for every query, or a bad challenge of `Γ`, or the run's residual is a
  non-zero polynomial of degree at most `N` with `τ` as a root.
* Where it sits: imports `Opening/Rounds`, the Reference's `MultiOpen` and the code lemmas of
  `Opening/Code/` (`Grouping`, `BuildQ`, `FEval`, `Final`, `Run`); consumed by layer F.
* Status (2026-12-27, wave 2): proposal C10 applied. `phases_spec` now takes `hlab` (every
  `Linear` commitment has labels for its terms) and concludes `DescribesRun` for the grouping the
  run builds, `Grouped.ofRun` (a function of the queries and `polys`, so fixed before `x1`). Its
  proof is complete here: it reads the phases backwards (`Code/Run`) and uses the five code
  lemmas. Code lemma 1 (`grouping_sound`, `Code/Grouping`) is proved; code lemmas 2-5
  (`buildQ_sound`, `lagrangeInterpolate_sound`, `fEval_sound`, `finalCom_sound`, `vCalc_sound`)
  are stated with `sorry` bodies in their files and are being proved separately, so
  `phases_spec` depends on those five `sorry`s and on nothing else. `opening_sound_run` is the
  layer's headline without the external `hΓ`: `opening_sound` at `Γ := Grouped.ofRun …`, with
  `hΓ` from `phases_spec`. `opening_sound`, `opening_sound_core` and `opening_sound_of_guard`
  keep their wave-1b statements and proofs. `hlab` for the verifier's queries is
  `labelsCover_linearizeVia` (`Opening/Code/Labels`, chapter E §7.3).
* What it does not do: the dummy-query pass (`dummyQueries = false`, SPEC S12); bytes (layer A).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The group element a commitment reference denotes (a `Linear` one is its MSM). -/
def comValue : CommitmentReference (Fr p) G₁ → G₁
  | .onePiece _ com => com
  | .linear points scalars _ => msmSpecific scalars points

/-- **Explained queries**: one polynomial of degree `< N` per query whose commitment it gives, and
    the same polynomial for queries the verifier groups together (`kzgCommitBeq`). Equal group
    elements in different slots may carry different polynomials (R/05 §5.2). -/
structure ExplainedQueries (τ : Fr p) (N : ℕ) (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Prop where
  deg : ∀ k, (polys k).natDegree < N
  eq : ∀ k, comValue queries[k].commitment = commit (P := P) τ (polys k)
  slotwise : ∀ k k', kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)
      queries[k].commitment queries[k'].commitment = true → polys k = polys k'

/-- `Γ` **covers** the queries: each query is a claim of `Γ`, with its polynomial and value. -/
def Covers (Γ : Grouped p) (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Prop :=
  ∀ k, ∃ i j, queries[k].point ∈ Γ.pts i ∧ Γ.poly i j = polys k ∧
    Γ.val i j queries[k].point = queries[k].eval

/-- **Degree of the right side**: `Fin + x3·w − v` has degree at most `N` when every polynomial of
    the grouping, `f` and `w` have degree `< N`. -/
theorem natDegree_right_le (Γ : Grouped p) (w1 w4 : ℕ → Fr p) (x3 v : Fr p) (fp wp : (Fr p)[X])
    (N : ℕ) (hP : ∀ i j, (Γ.poly i j).natDegree < N) (hfd : fp.natDegree < N)
    (hwd : wp.natDegree < N) : (Γ.fin w1 w4 fp + C x3 * wp - C v).natDegree ≤ N := by
  -- Each summand is a scalar multiple of a polynomial of degree `< N`; the constant has degree 0.
  have hq : ∀ i, (Γ.q w1 i).natDegree ≤ N := fun i =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hP i j).le
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · unfold Grouped.fin
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hq i)
    · exact (natDegree_C_mul_le _ _).trans hfd.le
  · exact (natDegree_C_mul_le _ _).trans hwd.le
  · rw [natDegree_C]
    exact Nat.zero_le _

/-- **Degree of the opening residual.**  The residual is `Rp - X·wp`, where
    `Rp = fin + x3·wp - v`; both terms have degree at most `N` under the same hypotheses as
    `natDegree_right_le`. -/
theorem natDegree_residual_le (Γ : Grouped p) (w1 w4 : ℕ → Fr p) (x2 x3 : Fr p)
    (u : Fin Γ.m → Fr p) (fp wp : (Fr p)[X]) (N : ℕ)
    (hP : ∀ i j, (Γ.poly i j).natDegree < N) (hfd : fp.natDegree < N)
    (hwd : wp.natDegree < N) :
    (Γ.residual w1 w4 x2 x3 u fp wp).natDegree ≤ N := by
  let Rp := Γ.fin w1 w4 fp + C x3 * wp - C (Γ.v w1 w4 x2 x3 u)
  have hRd : Rp.natDegree ≤ N := natDegree_right_le Γ w1 w4 x3 _ fp wp N hP hfd hwd
  have hres : Γ.residual w1 w4 x2 x3 u fp wp = -(X * wp - Rp) := by
    simp only [Rp, Grouped.residual]
    ring
  rw [hres, natDegree_neg]
  refine (natDegree_sub_le _ _).trans (max_le ?_ hRd)
  exact natDegree_mul_le.trans (by have := natDegree_X_le (R := Fr p); omega)

/-- The values `u_i = q_i(x3)` the run reads before `x4` (`MultiOpen.lean:461-467`), as a vector of
    length `m`: entry `i` of `b.qEvalsOnX3`, `0` out of range. -/
def runU (b : MultiPrepare.PhaseB (Fr p) G₁) (m : ℕ) : Fin m → Fr p :=
  fun i => b.qEvalsOnX3.getD i 0

/-- **`Γ` describes the run** (proposal C3): `Γ` covers the queries with polynomials of degree
    `< N`, `x3` is the cut of the raw `x3` and is not an evaluation point of `Γ`, and the two sides
    of the run's final pairing input are the commitments of `wp` and of `Fin + x3·wp − v`, where
    `v` is computed from `Γ` and the values `runU b Γ.m` the run read. This is the conclusion of
    `phases_spec`, which proves it for the grouping the run builds (`Grouped.ofRun`, a function
    of the queries and their polynomials only, so fixed before `x1`; chapter E §5, §7.3). -/
def DescribesRun (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) (τ : Fr p) (N : ℕ)
    (polys : Fin queries.size → (Fr p)[X]) (fp wp : (Fr p)[X]) (Γ : Grouped p) : Prop :=
  Covers Γ queries polys ∧ (∀ i j, (Γ.poly i j).natDegree < N) ∧
    b.x3 = x3Of F fc b.x3raw ∧ b.x3 ∉ Γ.allPts ∧
    c.dual.left.eval = commit (P := P) τ wp ∧
    c.dual.right.eval = commit (P := P) τ
      (Γ.fin (weight F fc a.x1) (weight F fc c.x4) fp + C b.x3 * wp -
        C (Γ.v (weight F fc a.x1) (weight F fc c.x4) a.x2 b.x3 (runU b Γ.m)))

/-! ## The grouping the run builds (proposal C10) -/

/-- `comValue` is `refVal` of `Opening/Code/Base`: the two definitions are the same. -/
theorem comValue_eq_refVal (com : CommitmentReference (Fr p) G₁) :
    comValue com = refVal com := by
  cases com <;> rfl

omit [Fact (Nat.Prime p)] [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- A member of the array of queries has an index. -/
theorem exists_index {queries : Array (VerifierQuery (Fr p) G₁)} {q : VerifierQuery (Fr p) G₁}
    (h : q ∈ queries.toList) : ∃ k : Fin queries.size, queries[k] = q := by
  obtain ⟨n, hn, e⟩ := List.getElem_of_mem h
  exact ⟨⟨n, by simpa using hn⟩, by simpa using e⟩

/-- **The polynomial explaining a commitment of the grouping**: that of a query with this
    commitment (one is chosen), `0` when no query has it. -/
noncomputable def polyOf (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) (com : CommitmentReference (Fr p) G₁) : (Fr p)[X] :=
  open Classical in
  if h : ∃ k : Fin queries.size, queries[k].commitment = com then polys (Classical.choose h)
  else 0

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- What `polyOf` is when a query has the commitment: the polynomial of such a query. -/
theorem polyOf_spec {queries : Array (VerifierQuery (Fr p) G₁)}
    {polys : Fin queries.size → (Fr p)[X]} {com : CommitmentReference (Fr p) G₁}
    (h : ∃ k : Fin queries.size, queries[k].commitment = com) :
    ∃ k : Fin queries.size, queries[k].commitment = com ∧ polyOf queries polys com = polys k := by
  refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
  unfold polyOf
  rw [dite_eq_left h]

/-- **The `Grouped` of a grouping `(cm, ps)`, in the order of `buildQ`**: position `i` is the set
    `s = (setOrder ps).getD i 0`, with the points of `ps[s]`, one polynomial per commitment of
    the set (`members cm s`, explained by `polyOf`) and its evaluations at the positions of the
    points. -/
noncomputable def Grouped.ofArrays (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) (cm : Array (CD (Fr p) G₁))
    (ps : Array (Array (Fr p))) : Grouped p where
  m := ps.size
  pts i := (ps.getD ((setOrder ps).getD i 0) #[]).toList.toFinset
  n i := (members cm ((setOrder ps).getD i 0)).length
  poly i j := polyOf queries polys ((members cm ((setOrder ps).getD i 0))[j.1]'j.2).commitment
  val i j z := ((members cm ((setOrder ps).getD i 0))[j.1]'j.2).evals.getD
    ((ps.getD ((setOrder ps).getD i 0) #[]).toList.idxOf z) 0

/-- **The grouping the run builds** (proposal C10): `Grouped.ofArrays` of the result of the
    verifier's grouping of the queries (`constructIntermediateSets` with `kzgCommitBeq`), the
    empty grouping when it fails. A function of the queries and `polys` only, so it is fixed
    before `x1`, and its bad sets before their challenges. -/
noncomputable def Grouped.ofRun (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Grouped p :=
  match constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries with
  | .ok (cm, ps) => Grouped.ofArrays queries polys cm ps
  | .error _ => Grouped.ofArrays queries polys #[] #[]

/-- On a grouping that succeeds, `ofRun` is `ofArrays` of its result. -/
theorem Grouped.ofRun_eq {queries : Array (VerifierQuery (Fr p) G₁)}
    {polys : Fin queries.size → (Fr p)[X]} {cm : Array (CD (Fr p) G₁)}
    {ps : Array (Array (Fr p))}
    (h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries = .ok (cm, ps)) :
    Grouped.ofRun (G₂ := G₂) (Gₜ := Gₜ) queries polys = Grouped.ofArrays queries polys cm ps := by
  unfold Grouped.ofRun
  rw [h]

open Classical in
/-- **The grouping of the run covers the queries** (code lemma 1 read as `Covers`): each query
    is a claim of `ofArrays` at the position of its set, with the polynomial of its commitment and
    its value. Proof: the entry of the query's key (`IsGrouping.keys`), its set and the position
    of the set in `setOrder` (`order_eq`), the points of the set (`groupPoints_of_key`), the
    polynomial (`polyOf_spec`, `slotwise`), the value at the position of the point
    (`IsGrouping.evals`, `idxOf_map`). -/
theorem ofArrays_covers {queries : Array (VerifierQuery (Fr p) G₁)}
    {polys : Fin queries.size → (Fr p)[X]} {cm : Array (CD (Fr p) G₁)}
    {ps : Array (Array (Fr p))}
    (hnd : (Proofs.Grouping.names comKey queries.toList).Nodup)
    (hG : Proofs.Grouping.IsGrouping comKey queries.toList cm ps)
    (hsl : ∀ k k' : Fin queries.size, kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)
      queries[k].commitment queries[k'].commitment = true → polys k = polys k') :
    Covers (Grouped.ofArrays queries polys cm ps) queries polys := by
  intro k
  set L := Proofs.Grouping.names comKey queries.toList with hL
  have hq : queries[k] ∈ queries.toList := Array.getElem_mem_toList k.2
  have hqL : (comKey queries[k].commitment, queries[k].point) ∈ L := List.mem_map_of_mem hq
  have hkL : comKey queries[k].commitment ∈ Proofs.Grouping.keys L := Proofs.Grouping.mem_keys hqL
  have hkL' := hkL
  rw [← hG.keys] at hkL'
  obtain ⟨cd, hcd, hcdk'⟩ := List.mem_map.mp hkL'
  have hcdk : comKey cd.commitment = comKey queries[k].commitment := hcdk'
  have hset := Proofs.Grouping.numbers_mem_sets hkL
  have hs : cd.setIndex ∈ Proofs.Grouping.order L := by
    rw [Proofs.Grouping.mem_order, hG.index cd hcd, hcdk]
    exact List.idxOf_lt_length_of_mem hset
  have hord : setOrder ps = Proofs.Grouping.order L := hG.order_eq
  obtain ⟨i, hi, his⟩ := List.getElem_of_mem hs
  have hlen : (Proofs.Grouping.order L).length = ps.size := by
    rw [Proofs.Grouping.order, (Proofs.sortById_perm _ _).length_eq, List.length_range,
      hG.size_eq]
  have hσ : (setOrder ps).getD i 0 = cd.setIndex := by
    rw [hord, List.getD_eq_getElem _ _ hi, his]
  have hmem : cd ∈ members cm ((setOrder ps).getD i 0) := by
    rw [hσ]
    exact List.mem_filter.mpr ⟨hcd, by simp⟩
  have hkg : comKey queries[k].commitment ∈ Proofs.Grouping.groupKeys L cd.setIndex := by
    rw [← hG.keys_eq, ← hcdk]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hcd, by simp⟩)
  obtain ⟨j, hj, hjcd⟩ := List.getElem_of_mem hmem
  refine ⟨⟨i, (by rw [← hlen]; exact hi : i < ps.size)⟩, ⟨j, hj⟩, ?_, ?_, ?_⟩
  · -- The point is a point of the set.
    show queries[k].point ∈ (ps.getD ((setOrder ps).getD i 0) #[]).toList.toFinset
    rw [hσ, List.mem_toFinset, hG.getD, List.toList_toArray]
    exact ((Proofs.Grouping.groupPoints_of_key hnd hkg).2 _).mpr hqL
  · -- The polynomial of the entry is that of the query.
    show polyOf queries polys ((members cm ((setOrder ps).getD i 0))[j]'hj).commitment = polys k
    rw [hjcd]
    obtain ⟨q', hq', e⟩ := hG.src cd hcd
    obtain ⟨k', rfl⟩ := exists_index hq'
    obtain ⟨k'', hk'', hp⟩ := polyOf_spec (polys := polys) ⟨k', e.symm⟩
    rw [hp]
    apply hsl
    rw [kzgCommitBeq_eq_decide]
    exact decide_eq_true (by rw [hk'', hcdk])
  · -- The value of the entry at the position of the point is the query's.
    show ((members cm ((setOrder ps).getD i 0))[j]'hj).evals.getD
      ((ps.getD ((setOrder ps).getD i 0) #[]).toList.idxOf queries[k].point) 0 = queries[k].eval
    rw [hjcd, hσ, hG.getD, List.toList_toArray]
    have hidx : (Proofs.Grouping.groupPoints L cd.setIndex).idxOf queries[k].point =
        (Proofs.Grouping.numbers L (comKey queries[k].commitment)).idxOf
          ((Proofs.Grouping.points L).idxOf queries[k].point) := by
      obtain ⟨-, -, h2⟩ := Proofs.Grouping.mem_groupKeys hkg
      unfold Proofs.Grouping.groupPoints
      rw [h2, Proofs.Grouping.filterMap_getElem? _ queries[k].point
        fun m hm => Proofs.Grouping.lt_points hm]
      have hp0 := Proofs.Grouping.getD_idxOf (d := queries[k].point)
        (Proofs.Grouping.mem_points hqL)
      have hmap := Proofs.Grouping.idxOf_map
        (f := fun n => (Proofs.Grouping.points L).getD n queries[k].point)
        (Proofs.Grouping.mem_numbers.mpr (Proofs.Grouping.idxOf_mem_rowOf.mpr hqL))
        (fun x hx y hy e => by
          have hx' := Proofs.Grouping.lt_points hx
          have hy' := Proofs.Grouping.lt_points hy
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx',
            List.getElem?_eq_getElem hy', Option.getD_some] at e
          exact (Proofs.Grouping.firsts_nodup _).getElem_inj_iff.mp e)
      rwa [hp0] at hmap
    rw [hidx, Array.getD_eq_getD_getElem?, hG.evals cd hcd queries[k] hq hcdk.symm]
    rfl

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
open Classical in
/-- **The polynomials of the grouping of the run have the degrees of the queries'**: each is the
    polynomial of a query (`IsGrouping.src`, `polyOf_spec`). -/
theorem ofArrays_deg {queries : Array (VerifierQuery (Fr p) G₁)}
    {polys : Fin queries.size → (Fr p)[X]} {cm : Array (CD (Fr p) G₁)}
    {ps : Array (Array (Fr p))} {N : ℕ}
    (hG : Proofs.Grouping.IsGrouping comKey queries.toList cm ps)
    (hdeg : ∀ k, (polys k).natDegree < N) :
    ∀ i j, ((Grouped.ofArrays queries polys cm ps).poly i j).natDegree < N := by
  intro i j
  have hmem : ((members cm ((setOrder ps).getD i 0))[j.1]'j.2) ∈ cm.toList :=
    (List.mem_filter.mp (List.getElem_mem _)).1
  obtain ⟨q', hq', e⟩ := hG.src _ hmem
  obtain ⟨k', rfl⟩ := exists_index hq'
  obtain ⟨k'', -, hp⟩ := polyOf_spec (polys := polys) ⟨k', e.symm⟩
  exact (congrArg Polynomial.natDegree hp).trans_lt (hdeg k'')

/-- **The value of a commitment of the grouping is the commitment of its polynomial** (the
    algebraic model, `ExplainedQueries.eq`). -/
theorem refVal_commit {τ : Fr p} {N : ℕ} {queries : Array (VerifierQuery (Fr p) G₁)}
    {polys : Fin queries.size → (Fr p)[X]}
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N queries polys)
    {com : CommitmentReference (Fr p) G₁}
    (h : ∃ k : Fin queries.size, queries[k].commitment = com) :
    refVal com = commit (P := P) τ (polyOf queries polys com) := by
  obtain ⟨k, hk, hp⟩ := polyOf_spec (polys := polys) h
  rw [hp, ← hQ.eq k, hk, comValue_eq_refVal]

omit [Fact (Nat.Prime p)] in
/-- Two `mapIdx` over one list agree when the functions agree on its entries. -/
theorem mapIdx_congr_mem {α β : Type} (l : List α) (f g : ℕ → α → β)
    (h : ∀ j (hj : j < l.length), f j l[j] = g j l[j]) : l.mapIdx f = l.mapIdx g :=
  List.ext_getElem (by simp) fun j h1 _ => by
    simp only [List.getElem_mapIdx]
    exact h j (by simpa using h1)

/-- `gsmul` by a difference. -/
theorem gsmul_sub' (a b : Fr p) (Q : G₁) : gsmul a Q * (gsmul b Q)⁻¹ = gsmul (a - b) Q := by
  rw [mul_inv_eq_iff_eq_mul, ← gsmul_add, sub_add_cancel]

/-- `gsmul` of an inverse. -/
theorem gsmul_inv' (a : Fr p) (Q : G₁) : gsmul a Q⁻¹ = (gsmul a Q)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← gsmul_mul, inv_mul_cancel, gsmul_one_pt]

/-- Distinct entries have distinct positions. -/
theorem injOn_getD {a : Array (Fr p)} (h : a.toList.Nodup) :
    Set.InjOn (fun k => a.getD k 0) (Finset.range a.size) := by
  intro k hk k' hk' e
  simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
  have e' : a[k] = a[k'] := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk,
      Array.getElem?_eq_getElem hk', Option.getD_some] at e
    exact e
  have e'' : a.toList[k]'(by simpa using hk) = a.toList[k']'(by simpa using hk') := by
    simpa using e'
  exact h.getElem_inj_iff.mp e''

/-- **What the three phases compute** (R/05 §3.5; chapter E §5; restated by proposal C10).

    * In words: on a run of the three phases without fault, if the queries, `f_com` and `π` are
      explained by polynomials (the algebraic model) and every `Linear` commitment has labels for
      its terms, then the grouping the run builds (`Grouped.ofRun`, a function of the queries and
      `polys`) describes the run (`DescribesRun`): it covers the queries with polynomials of
      degree `< N`, `x3` is the cut of the raw `x3` and is not an evaluation point, the left side
      of the pairing input is `[wp(τ)]₁` and the right side `[(Fin + x3·wp − v)(τ)]₁`, with the
      `u_i` the run read.
    * Hypotheses: `hQ` (the algebraic model for the queries); `hlab` (proposal C10: `buildQ`
      drops the terms of a `Linear` commitment beyond its labels); `hf`, `hw` (`f_com`, `π`).
    * Does not say: anything about runs with the dummy-query pass (`dummyQueries = false`).
    * Proof: the phases read backwards (`phaseA_inv`, `phaseB_inv`, `phaseC_inv`); code lemma 1
      (`grouping_sound`, then `ofArrays_covers`, `ofArrays_deg`); code lemma 2 (`buildQ_sound`)
      for the batched commitments and evaluations; code lemma 4 (`fEval_sound`, through code
      lemma 3) for `x3 ∉ T` and `f_eval`; code lemma 5 for `finalCom` and `v`; then every group
      element is a multiple of `g₁` (`commit`), and the exponents are the evaluations at `τ`. -/
theorem phases_spec (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (t t₁ t₂ t₃ : Transcript)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false queries).run t = .ok (a, t₁))
    (hb : (phaseB g1 fc F a).run t₁ = .ok (b, t₂))
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t₂ = .ok (c, t₃))
    (τ : Fr p) (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N queries polys)
    (hlab : ∀ k : Fin queries.size, LabelsCover queries[k].commitment)
    (fp wp : (Fr p)[X]) (hf : b.fCom = commit (P := P) τ fp) (hw : c.pi = commit (P := P) τ wp) :
    DescribesRun (P := P) fc F queries a b c τ N polys fp wp
      (Grouped.ofRun (G₂ := G₂) (Gₜ := Gₜ) queries polys) := by
  classical
  -- Phase A: the grouping (code lemma 1) and `buildQ` (code lemma 2).
  obtain ⟨cm, ps, hcis, hbq⟩ := phaseA_inv ha
  obtain ⟨hnd, hG⟩ := grouping_sound queries cm ps hcis
  rw [Grouped.ofRun_eq hcis]
  have hsrc : ∀ cd ∈ cm.toList, ∃ k : Fin queries.size, queries[k].commitment = cd.commitment :=
    fun cd hcd => by
      obtain ⟨q, hq, e⟩ := hG.src cd hcd
      obtain ⟨k, rfl⟩ := exists_index hq
      exact ⟨k, e.symm⟩
  have hlab' : ∀ cd ∈ cm.toList, LabelsCover cd.commitment := fun cd hcd => by
    obtain ⟨k, hk⟩ := hsrc cd hcd
    rw [← hk]
    exact hlab k
  obtain ⟨hqcs, hqes, hpss, hbi⟩ :=
    buildQ_sound F fc a.x1 cm ps a.qComs a.qEvalSets a.pointSets hbq hlab'
  -- Phase B: `x3`, the `u_i`, `f_eval` (code lemma 4).
  obtain ⟨hx3, hlen, hfe⟩ := phaseB_inv hb
  obtain ⟨hpts, hfe'⟩ := fEval_sound a.pointSets a.qEvalSets b.qEvalsOnX3 a.x2 b.x3 b.fEval
    (by omega) (by omega) hfe
  -- Phase C: `finalCom`, `v` (code lemma 5), the pairing input.
  obtain ⟨hfc, hv, hleft, hright⟩ := phaseC_inv hc
  have hw' : ∀ m ∈ a.qComs.toList, m.Wf := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ps.size := by simpa [hqcs] using hi
    have h1 := (hbi i hi').2.1
    simpa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hi)] using h1
  obtain ⟨hCw, hCe⟩ := finalCom_sound F fc a.qComs b.fCom c.x4 c.finalCom hw' hfc
  have hv' := vCalc_sound F fc b.qEvalsOnX3 b.fEval c.x4 c.v hv
  set Γ := Grouped.ofArrays queries polys cm ps with hΓ
  set w1 := weight F fc a.x1 with hw1
  set w4 := weight F fc c.x4 with hw4
  let d0 : CD (Fr p) G₁ := CommitmentData.new (.linear #[] #[] #[]) .noLabel
  have hcom : ∀ f : (Fr p)[X], commit (P := P) τ f = gsmul (f.eval τ) P.g₁ := fun _ => rfl
  -- (1) The batched commitment of each set is the commitment of `q_i`.
  have hq : ∀ i : Fin ps.size,
      (a.qComs.getD i MSMKZG.init).eval = gsmul ((Γ.q w1 i).eval τ) P.g₁ := by
    intro i
    rw [(hbi i i.2).2.2.1, mapIdx_congr_mem _ _
      (fun j cd => gsmul (w1 j * (polyOf queries polys cd.commitment).eval τ) P.g₁) ?_]
    · rw [prod_mapIdx_gsmul, sum_mapIdx_fin d0 _ _ (Γ.n i) rfl]
      congr 1
      simp only [Grouped.q, eval_finsetSum, eval_mul, eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.getD_eq_getElem _ _ j.2]
      rfl
    · intro j hj
      have hmem := (List.mem_filter.mp (List.getElem_mem hj)).1
      rw [refVal_commit hQ (hsrc _ hmem), hcom, gsmul_mul_gsmul]
  -- (2) The final commitment is the commitment of `Fin`.
  let e1 : ℕ → Fr p := fun i => if h : i < ps.size then (Γ.q w1 ⟨i, h⟩).eval τ else 0
  have he1 : ∀ i (h : i < ps.size), e1 i = (Γ.q w1 ⟨i, h⟩).eval τ := fun i h => dite_eq_left h
  have hC : c.finalCom.eval = gsmul ((Γ.fin w1 w4 fp).eval τ) P.g₁ := by
    rw [hCe, hf, hcom, hqcs, mapIdx_congr_mem _ _ (fun i _ => gsmul (w4 i * e1 i) P.g₁) ?_]
    · rw [prod_mapIdx_gsmul, sum_mapIdx_fin MSMKZG.init _ _ ps.size (by simp [hqcs]),
        ← gsmul_mul_gsmul, ← gsmul_add]
      congr 1
      simp only [Grouped.fin, eval_add, eval_finsetSum, eval_mul, eval_C]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [he1 i i.2]; rfl
    · intro i hi
      have hi' : i < ps.size := by simpa [hqcs] using hi
      have h1 := hq ⟨i, hi'⟩
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hqcs ▸ hi'),
        Option.getD_some] at h1
      simp only [Array.getElem_toList]
      rw [h1, ← gsmul_mul_gsmul, he1 i hi']
      rfl
  -- (3) `f_eval` is the grouped formula: the interpolants and the vanishing products agree.
  have hr : ∀ i : Fin ps.size, interpAt (a.pointSets.getD i #[]) (a.qEvalSets.getD i #[]) b.x3 =
      (Γ.r w1 i).eval b.x3 := by
    intro i
    obtain ⟨-, hnd', hsz⟩ := hpts i (by rw [hpss]; exact i.2)
    have hqv := (hbi i i.2).2.2.2
    rw [(hbi i i.2).1] at hnd' hsz ⊢
    unfold interpAt
    congr 1
    unfold Grouped.r
    refine Lagrange.eq_interpolate_of_eval_eq _ (Set.injOn_id _) ?_ ?_
    · have h1 := Lagrange.degree_interpolate_lt
        (r := fun k => (a.qEvalSets.getD i #[]).getD k 0) (injOn_getD hnd')
      rw [Finset.card_range] at h1
      show _ < (((ps.getD ((setOrder ps).getD i 0) #[]).toList.toFinset).card : WithBot ℕ)
      rw [List.toFinset_card_of_nodup hnd', Array.length_toList]
      exact h1
    · intro z hz
      have hz' : z ∈ (ps.getD ((setOrder ps).getD i 0) #[]).toList := List.mem_toFinset.mp hz
      obtain ⟨ℓ, hℓ, rfl⟩ := List.getElem_of_mem hz'
      have hℓ' : ℓ < (ps.getD ((setOrder ps).getD i 0) #[]).size := by simpa using hℓ
      have hnode : (ps.getD ((setOrder ps).getD i 0) #[]).getD ℓ 0 =
          (ps.getD ((setOrder ps).getD i 0) #[]).toList[ℓ] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hℓ', Option.getD_some,
          Array.getElem_toList]
      have hn := Lagrange.eval_interpolate_at_node (s := Finset.range _)
        (v := fun k => (ps.getD ((setOrder ps).getD i 0) #[]).getD k 0)
        (fun k => (a.qEvalSets.getD i #[]).getD k 0) (injOn_getD hnd')
        (Finset.mem_range.mpr hℓ')
      rw [id, ← hnode, hn, hqv ℓ (by omega), sum_mapIdx_fin d0 _ _ (Γ.n i) rfl]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hnode]
      show _ = w1 j * ((members cm ((setOrder ps).getD i 0))[j.1]'j.2).evals.getD
        ((ps.getD ((setOrder ps).getD i 0) #[]).toList.idxOf
          (ps.getD ((setOrder ps).getD i 0) #[]).toList[ℓ]) 0
      rw [hnd'.idxOf_getElem ℓ hℓ, List.getD_eq_getElem _ _ j.2]
  have hvan : ∀ i : Fin ps.size, (Grouped.vanish (Γ.pts i)).eval b.x3 =
      ((a.pointSets.getD i #[]).toList.map (b.x3 - ·)).prod := by
    intro i
    have hnd' := (hpts i (by rw [hpss]; exact i.2)).2.1
    rw [(hbi i i.2).1] at hnd' ⊢
    unfold Grouped.vanish
    rw [eval_prod]
    simp only [eval_sub, eval_X, eval_C]
    exact List.prod_toFinset (fun z => b.x3 - z) hnd'
  have hfE : b.fEval = Γ.fEval w1 a.x2 b.x3 (runU b Γ.m) := by
    rw [hfe', hpss, Finset.sum_range]
    unfold Grouped.fEval
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hr i, hvan i, mul_div_assoc, div_eq_mul_inv]
    rfl
  -- (4) `v` is the grouped formula.
  have hvv : c.v = Γ.v w1 w4 a.x2 b.x3 (runU b Γ.m) := by
    rw [hv', sum_mapIdx_fin 0 b.qEvalsOnX3 _ ps.size (by omega), hlen, hqes, hfE]
    rfl
  -- The six facts of `DescribesRun`.
  unfold DescribesRun
  refine ⟨ofArrays_covers hnd hG hQ.slotwise, ofArrays_deg hG hQ.deg, hx3, ?_, ?_, ?_⟩
  · -- `x3` is no evaluation point (`fEval` did not divide by zero).
    intro hz
    obtain ⟨i, -, hz⟩ := Finset.mem_biUnion.mp hz
    have hz' : b.x3 ∈ (ps.getD ((setOrder ps).getD i 0) #[]).toList := List.mem_toFinset.mp hz
    rw [← (hbi i i.2).1] at hz'
    exact (hpts i (by rw [hpss]; exact i.2)).1 hz'
  · -- The left side is `π`.
    rw [hleft, hw, msm_eval_wf (m := MSMKZG.appendTerm MSMKZG.init 1 (commit (P := P) τ wp)
      (.custom "π")) ⟨rfl, rfl⟩]
    simp [MSMKZG.appendTerm, MSMKZG.init, gsmul_one]
  · -- The right side: `C + x3·π − v·g₁`, in exponents.
    have hRw : MSMKZG.Wf ({ scalars := #[b.x3, c.v], bases := #[c.pi, P.g₁⁻¹],
                            labels := #[.custom "π", .custom "-G"] } : MSMKZG (Fr p) G₁) :=
      ⟨rfl, rfl⟩
    rw [hright, eval_addMsm hCw hRw, msm_eval_wf hRw, hC, ← hvv, hw, hcom, hcom]
    simp only [List.zip_cons_cons, List.zip_nil_left, List.map_cons,
      List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    rw [gsmul_inv', eval_sub, eval_add, eval_mul, eval_C, eval_C, ← gsmul_sub', gsmul_add,
      gsmul_mul_gsmul, mul_assoc]

/-- **The deterministic chain of the layer, from the guard predicate.**

    * In words: if `Γ` describes the run (`DescribesRun`) and the guard holds at `τ`, then every
      queried value is true, or `x1`, `x2`, `x3raw` or `x4` is in the bad set of `Γ` (with the
      run's `u`), or the run's residual `A = Fin − v − (X − x3)·wp` is a non-zero polynomial of
      degree `≤ N` with `A(τ) = 0`. The common proof of `opening_sound` and
      `opening_sound_of_guard`.
    * Hypotheses: `hg` (the guard); `hfd`, `hwd` (degrees of the explaining polynomials of `f_com`
      and `π`); `hΓ`.
    * Does not say: that a `Γ` describing the run exists (that is `phases_spec`, for
      `Grouped.ofRun`); any probability.
    * Proof: `residual_dichotomy` with `Lp = wp`, `Rp = Fin + x3·wp − v`; `X·wp − Rp = −A`;
      `opening_core`; `Covers` turns `Γ.ClaimsTrue` into the first disjunct. -/
theorem opening_sound_core (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (τ : Fr p) (hg : GuardHolds τ c.dual)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (Γ : Grouped p) (hΓ : DescribesRun (P := P) fc F queries a b c τ N polys fp wp Γ) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) := by
  -- Unpack `hΓ`, then the dichotomy at `τ`, then the rounds read backwards.
  obtain ⟨hcov, hdeg, hx3, hT, hL, hR⟩ := hΓ
  rw [hx3] at hT hR
  set u := runU b Γ.m
  set w1 := weight F fc a.x1
  set w4 := weight F fc c.x4
  set x3 := x3Of F fc b.x3raw
  set Rp := Γ.fin w1 w4 fp + C x3 * wp - C (Γ.v w1 w4 a.x2 x3 u)
  have hRd : Rp.natDegree ≤ N := natDegree_right_le Γ w1 w4 x3 _ fp wp N hdeg hfd hwd
  have hdich := residual_dichotomy τ N c.dual wp Rp hL hR hwd hRd hg
  -- `X·wp − Rp` is minus the residual of `Opening/Rounds`.
  have hneg : X * wp - Rp = -(Γ.residual w1 w4 a.x2 x3 u fp wp) := by
    simp only [Rp, Grouped.residual]
    ring
  have hres : Γ.residual w1 w4 a.x2 x3 u fp wp = -(X * wp - Rp) := by
    rw [hneg, neg_neg]
  have hτ : (Γ.residual w1 w4 a.x2 x3 u fp wp).eval τ = 0 := by
    rcases hdich with h0 | ⟨_, h0, _⟩
    · rw [hres, h0, neg_zero, eval_zero]
    · rw [hres, eval_neg, h0, neg_zero]
  rcases opening_core Γ F fc τ a.x1 a.x2 b.x3raw c.x4 u fp wp hT hτ with
    hcl | h1 | h2 | h3 | h4 | hA
  · -- True claims of `Γ` are true queries, through `Covers`.
    left
    intro k
    obtain ⟨i, j, hz, hpoly, hval⟩ := hcov k
    rw [← hpoly, ← hval]
    exact hcl i j _ hz
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · -- A non-zero residual: minus the non-zero root `X·wp − Rp` of the dichotomy.
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, ?_, hτ⟩))))
    rw [hres, natDegree_neg]
    rcases hdich with h0 | ⟨_, _, hEd⟩
    · rw [h0, natDegree_zero]
      exact Nat.zero_le _
    · exact hEd

/-- **Opening soundness, deterministic (layer E's contribution to T3; restated by proposal C3).**

    * In words: let `Γ` describe the run (`DescribesRun`: it covers the queries and the two sides
      of the run's final pairing input are what `Γ`, the run's challenges, the values `u` the run
      read and the explaining polynomials `fp`, `wp` predict). If the final pairing check passes
      with the parameters of `τ`, then every queried value is the evaluation of its polynomial,
      or `x1`, `x2`, `x3raw` or `x4` is in the bad set of `Γ` (built from data fixed before that
      challenge when `Γ` is the run's grouping), or the run's residual
      `A = Fin − v − (X − x3)·wp`, a polynomial built from the explaining polynomials, the
      claimed values and the challenges and not from `τ`, is non-zero, of degree `≤ N`, and
      vanishes at `τ` (layer G's root event; SPEC V13).
    * Hypotheses: `hsrs` (arbitrary `params` make the check meaningless); `hfd`, `hwd` (the
      algebraic model's degree bounds for `f_com` and `π`); `hΓ`. The records `a`, `b`, `c` are
      meant to be those of one run of `phaseA`, `phaseB`, `phaseC`; the theorem holds for any
      records, and `hΓ` is where the run enters.
    * Does not say: that a `Γ` describing the run exists, or that the run's own grouping does
      (that is `phases_spec`, and `opening_sound_run` puts the two together); any
      probability: the counts are `atMost_bad1` … `atMost_bad4`, the root case is layer G's game.
    * Proof: `check_iff` gives `GuardHolds`; then `opening_sound_core`. -/
theorem opening_sound (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (τ : Fr p) (hsrs : SrsOf (P := P) τ params)
    (hcheck : DualMSM.check c.dual params = true)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (Γ : Grouped p) (hΓ : DescribesRun (P := P) fc F queries a b c τ N polys fp wp Γ) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) := by
  -- Strategy: the pairing check is the guard (`check_iff`); the rest is `opening_sound_core`.
  exact opening_sound_core fc F queries a b c τ ((check_iff τ params hsrs c.dual).1 hcheck) N polys
    fp wp hfd hwd Γ hΓ

/-- The `GuardHolds` form of `opening_sound`, for the accumulator (layer H): the inner guard is
    folded, not paired, so the hypothesis is the predicate, not `DualMSM.check`. Same reading,
    hypotheses and limits as `opening_sound` (restated by proposal C3). Proof:
    `opening_sound_core`. -/
theorem opening_sound_of_guard (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (τ : Fr p) (hg : GuardHolds τ c.dual)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (Γ : Grouped p) (hΓ : DescribesRun (P := P) fc F queries a b c τ N polys fp wp Γ) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) := by
  -- Strategy: the guard is given; `opening_sound_core`.
  exact opening_sound_core fc F queries a b c τ hg N polys fp wp hfd hwd Γ hΓ

/-- **Opening soundness on the run's own grouping (layer E's headline, wave 2).**

    * In words: on a run of the three phases without fault whose final pairing check passes with
      the parameters of `τ`, if the queries, `f_com` and `π` are explained by polynomials of
      degree `< N` and every `Linear` commitment has labels for its terms, then every queried
      value is the evaluation of its polynomial, or `x1`, `x2`, `x3raw` or `x4` is in the bad set
      of the grouping the run builds (`Grouped.ofRun`, fixed before `x1`), or the run's residual
      is a non-zero polynomial of degree `≤ N` with `τ` as a root.
    * Hypotheses: those of `opening_sound` but `hΓ`, and those of `phases_spec` (`hQ`, `hlab`,
      `hf`, `hw`).
    * Does not say: any probability; that `hlab` holds for the verifier's queries (an obligation
      of the assembly, chapter E §7.3).
    * Proof: `opening_sound` with `Γ := Grouped.ofRun …` and `hΓ := phases_spec …`. -/
theorem opening_sound_run (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (t t₁ t₂ t₃ : Transcript)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false queries).run t = .ok (a, t₁))
    (hb : (phaseB g1 fc F a).run t₁ = .ok (b, t₂))
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t₂ = .ok (c, t₃))
    (params : ParamsVerifierKZG G₁ G₂) (τ : Fr p) (hsrs : SrsOf (P := P) τ params)
    (hcheck : DualMSM.check c.dual params = true)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N queries polys)
    (hlab : ∀ k : Fin queries.size, LabelsCover queries[k].commitment)
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (hf : b.fCom = commit (P := P) τ fp) (hw : c.pi = commit (P := P) τ wp) :
    let Γ := Grouped.ofRun (G₂ := G₂) (Gₜ := Gₜ) queries polys
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) :=
  opening_sound fc F queries a b c params τ hsrs hcheck N polys fp wp hfd hwd _
    (phases_spec g1 fc F queries t t₁ t₂ t₃ a b c ha hb hc τ N polys hQ hlab fp wp hf hw)

end Midfall.Security.Opening
