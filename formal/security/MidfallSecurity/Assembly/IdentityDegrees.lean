import MidfallSecurity.Assembly.LayerOutcome
import MidfallSecurity.Assembly.OpeningDeg

/-!
# Assembly.IdentityDegrees: guards of the `y` and `x` rounds

This file discharges the two structural guards on the extracted environment used by
`Assembly.LayerOutcome.badChallenge_of_mem_badY` and
`Assembly.LayerOutcome.badChallenge_of_mem_badX`.

* `flatIdentities_length_le_idBound` / `yGuard_of_keyOf`: the length of `flatIdentities`
  is at most `idBound C` (purely structural; no key hypothesis is needed).
* `extractEnv_isPrimitiveRoot`: the generator of `extractEnv` is primitive, from
  `hK.domain.primitive`.
* `flatIdentities_natDegree_le_residualBound` / `xGuard_of_keyOf`: every flat identity
  has degree at most `residualBound C F N`, hence so does the residual.  The proof uses
  one additional bound on the circuit degree,
  `hdeg : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1)`.
  This bound is automatic when `F.outerSingleHCommitment = false` (the deployed profile,
  including `Features.solidity`), because then `quotientLimbsC C F + 1 = circDeg C`.
  It is proved as `xGuard_of_keyOf_of_outerSingle_false`.  For
  `F.outerSingleHCommitment = true`, `quotientLimbsC C F = 1`, and `residualBound` has no
  factor bounding `circDeg C`; `KeyOf` does not bound `C.cs.minimumDegree`, which can make
  `circDeg C` (and a lookup chunk's degree) arbitrarily large, so `hdeg` cannot be omitted
  from the general statement with the frozen definition of `residualBound`.

No `sorry`, no extra axioms.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening Midfall.Security.Vanishing
open Midfall.Security.Permutation Midfall.Security.Logup
open Midfall.Proofs.Algebra.Stages
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

private theorem sum_finRange_array {α : Type} (arr : Array α) (f : α → ℕ) :
    ((List.finRange arr.size).map fun i : Fin arr.size => f (arr[i.1]'i.2)).sum =
      (arr.toList.map f).sum := by
  have h1 : List.finRange arr.size = List.ofFn (fun i : Fin arr.size => i) := rfl
  have h2 : arr.toList = List.ofFn (fun i : Fin arr.size => arr[i.1]'i.2) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp [Array.getElem_toList]
  rw [h1, List.map_ofFn, h2, List.map_ofFn]
  rfl

theorem gateIdentities_length (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) :
    (gateIdentities env C.cs).length = gateCountC C := by
  unfold gateIdentities gateCountC
  simp only [List.length_flatMap, List.length_map]
  rfl

theorem permIdentitiesC_length_le (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    (permIdentitiesC env C polys ch).length ≤ 3 * permSetsC C + 1 := by
  unfold permIdentitiesC Permutation.permIdentities
  split_ifs with hK
  · simp
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_range]
    omega

theorem lookupPolys_length (P : Expression (Fr p) → Polynomial (Fr p))
    (θ β : Fr p) (l0 lLast lBlind Z Zω m : Polynomial (Fr p))
    (hs : List (Polynomial (Fr p))) (l : LogupChunkedArgument (Fr p))
    (h : hs.length = l.numChunks) :
    (lookupPolys P θ β l0 lLast lBlind Z Zω m hs l).length =
      l.numChunks + 2 := by
  unfold lookupPolys
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map]
  have hzip : (l.inputExpressionChunks.toList.zip hs).length = l.numChunks := by
    rw [List.length_zip, h]
    simp [LogupChunkedArgument.numChunks]
  omega

theorem lookupIdentitiesC_length_le (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    (lookupIdentitiesC env C polys ch).length ≤
      (C.cs.lookups.toList.map fun L => helperCount (circDeg C) L + 2).sum := by
  unfold lookupIdentitiesC
  simp only [List.length_flatMap]
  let lhs : Fin C.cs.lookups.size → ℕ := fun a =>
    (let L := C.cs.lookups[a.1]'a.2
     match L.chunkByDegree (circDeg C) with
     | .error _ => []
     | .ok cl =>
       let lags := lagPieces C
       let Z := polys (idxLookupAccC C a.1)
       let Zω := Z.comp (Polynomial.C C.ω * X)
       let m := polys (idxLookupMC C a.1)
       let hs : List (Polynomial (Fr p)) :=
         List.ofFn fun j : Fin cl.numChunks => polys (idxLookupHelperC C a.1 j.1)
       lookupPolys (denotePoly env) ch.θ ch.β lags.1 lags.2.1 lags.2.2 Z Zω m hs cl).length
  change ((List.finRange C.cs.lookups.size).map lhs).sum ≤ _
  let rhs : Fin C.cs.lookups.size → ℕ := fun a =>
    helperCount (circDeg C) (C.cs.lookups[a.1]'a.2) + 2
  have hpoint : ∀ a, lhs a ≤ rhs a := by
    intro a
    dsimp only [lhs, rhs]
    cases hck : (C.cs.lookups[a.1]'a.2).chunkByDegree (circDeg C) with
    | error _ => exact Nat.zero_le _
    | ok cl =>
      dsimp only
      let lags := lagPieces C
      let Z := polys (idxLookupAccC C a.1)
      let Zω := Z.comp (Polynomial.C C.ω * X)
      let m := polys (idxLookupMC C a.1)
      let hs : List (Polynomial (Fr p)) :=
        List.ofFn fun j : Fin cl.numChunks => polys (idxLookupHelperC C a.1 j.1)
      have hlen := lookupPolys_length (denotePoly env) ch.θ ch.β lags.1 lags.2.1
        lags.2.2 Z Zω m hs cl (by simp [hs, LogupChunkedArgument.numChunks])
      have hnum : helperCount (circDeg C) (C.cs.lookups[a.1]'a.2) = cl.numChunks := by
        simp [helperCount, hck]
      rw [hlen, hnum]
  refine (List.sum_le_sum fun a _ => hpoint a).trans (le_of_eq ?_)
  exact sum_finRange_array C.cs.lookups (fun L => helperCount (circDeg C) L + 2)

theorem trashIdentitiesC_length (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (r : Fr p) :
    (trashIdentitiesC env C polys r).length = C.cs.trashcans.size := by
  unfold trashIdentitiesC
  rw [trashIdentities]
  simp [List.length_ofFn, Array.length_toList]

theorem flatIdentities_length_le_idBound (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    (flatIdentities env C polys ch).length ≤ idBound C := by
  unfold flatIdentities idBound
  simp only [List.length_append]
  have hg := gateIdentities_length env C
  have hp := permIdentitiesC_length_le env C polys ch
  have hl := lookupIdentitiesC_length_le env C polys ch
  have ht := trashIdentitiesC_length env C polys ch.trash
  omega


/-! ## The extracted environment: primitive root and column degrees -/

theorem extractEnv_isPrimitiveRoot {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (chUser : Array (Fr p)) (inst : Array (Fr p)) :
    IsPrimitiveRoot (extractEnv (P := P) C τ N ms ρ chUser inst).ω C.n := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  simpa [extractEnv, Circuit.polyEnv] using hω

private theorem circDeg_eq_csDegree {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    circDeg C = vk.csDegree := by
  unfold circDeg
  rw [← hK.cs, hK.degree]

private theorem three_le_circDeg {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    3 ≤ circDeg C := by
  rw [circDeg_eq_csDegree hK]
  exact hK.shape.trace.degree

private theorem extractEnv_columns_natDegree_le
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (chUser : Array (Fr p)) (inst : Array (Fr p)) :
    (∀ c, ((extractEnv (P := P) C τ N ms ρ chUser inst).fixed c).natDegree ≤ N) ∧
      (∀ c, ((extractEnv (P := P) C τ N ms ρ chUser inst).advice c).natDegree ≤ N) ∧
      (∀ c, ((extractEnv (P := P) C τ N ms ρ chUser inst).inst c).natDegree ≤ N) := by
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  have hD : C.n ≤ N + 1 := Nat.le_trans hK.fits (Nat.le_succ N)
  have hadv : ∀ c, ((fun c =>
      match advicePos C.cs c with
      | some j => ρ.poly j
      | none => 0) c).natDegree ≤ N := by
    intro c
    dsimp only
    cases h : advicePos C.cs c with
    | some j => simpa using (repsPoly_natDegree_lt (P := P) hK ρ j).le
    | none => simp
  have h := natDegree_polyEnv_le C chUser inst
    (fun c => match advicePos C.cs c with
      | some j => ρ.poly j
      | none => 0) hω hD hadv
  unfold extractEnv
  exact h

private theorem le_foldr_max {l : List ℕ} {x : ℕ} (h : x ∈ l) :
    x ≤ l.foldr max 0 := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact le_trans (ih h) (le_max_right _ _)

private theorem gate_degree_le_maxExprDegC (C : Circuit (Fr p))
    {g : Gate (Fr p)} (hg : g ∈ C.cs.gates.toList)
    {e : Expression (Fr p)} (he : e ∈ g.polys.toList) :
    e.degree ≤ maxExprDegC C := by
  unfold maxExprDegC
  refine le_foldr_max (x := e.degree) ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  exact Or.inl (Or.inl ⟨g, hg, e, he, rfl⟩)

private theorem lookup_selector_degree_le_maxExprDegC (C : Circuit (Fr p))
    {L : LogupBatchedArgument (Fr p)} (hL : L ∈ C.cs.lookups.toList) :
    L.selector.degree ≤ maxExprDegC C := by
  unfold maxExprDegC
  refine le_foldr_max (x := L.selector.degree) ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons]
  exact Or.inl (Or.inr ⟨L, hL, Or.inl rfl⟩)

private theorem lookup_table_degree_le_maxExprDegC (C : Circuit (Fr p))
    {L : LogupBatchedArgument (Fr p)} (hL : L ∈ C.cs.lookups.toList)
    {e : Expression (Fr p)} (he : e ∈ L.tableExpressions.toList) :
    e.degree ≤ maxExprDegC C := by
  unfold maxExprDegC
  refine le_foldr_max (x := e.degree) ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons]
  refine Or.inl (Or.inr ⟨L, hL, ?_⟩)
  exact Or.inr (Or.inl ⟨e, he, rfl⟩)

private theorem lookup_input_degree_le_maxExprDegC (C : Circuit (Fr p))
    {L : LogupBatchedArgument (Fr p)} (hL : L ∈ C.cs.lookups.toList)
    {ins : Array (Expression (Fr p))} (hins : ins ∈ L.inputExpressions.toList)
    {e : Expression (Fr p)} (he : e ∈ ins.toList) :
    e.degree ≤ maxExprDegC C := by
  unfold maxExprDegC
  refine le_foldr_max (x := e.degree) ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons]
  refine Or.inl (Or.inr ⟨L, hL, ?_⟩)
  refine Or.inr (Or.inr ⟨ins, hins, ?_⟩)
  exact ⟨e, he, rfl⟩

private theorem trash_selector_degree_le_maxExprDegC (C : Circuit (Fr p))
    {t : TrashArgument (Fr p)} (ht : t ∈ C.cs.trashcans.toList) :
    t.selector.degree ≤ maxExprDegC C := by
  unfold maxExprDegC
  refine le_foldr_max (x := t.selector.degree) ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons]
  exact Or.inr ⟨t, ht, Or.inl rfl⟩

private theorem trash_constraint_degree_le_maxExprDegC (C : Circuit (Fr p))
    {t : TrashArgument (Fr p)} (ht : t ∈ C.cs.trashcans.toList)
    {e : Expression (Fr p)} (he : e ∈ t.constraintExpressions.toList) :
    e.degree ≤ maxExprDegC C := by
  unfold maxExprDegC
  refine le_foldr_max (x := e.degree) ?_
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_cons]
  exact Or.inr ⟨t, ht, Or.inr ⟨e, he, rfl⟩⟩


/-! ## Generic polynomial degree helpers -/

private theorem natDegree_comp_mul_X_le {f : Polynomial (Fr p)} {a : Fr p} {D : ℕ}
    (hf : f.natDegree ≤ D) :
    (f.comp (Polynomial.C a * X)).natDegree ≤ D := by
  calc (f.comp (Polynomial.C a * X)).natDegree
      ≤ f.natDegree * (Polynomial.C a * X).natDegree := natDegree_comp_le
    _ ≤ D * 1 := Nat.mul_le_mul hf
        ((natDegree_C_mul_le a X).trans natDegree_X_le)
    _ = D := by rw [mul_one]

private theorem natDegree_compP_le (P : Expression (Fr p) → Polynomial (Fr p))
    (θ : Fr p) (es : Array (Expression (Fr p))) {D : ℕ}
    (h : ∀ e ∈ es.toList, (P e).natDegree ≤ D) :
    (compP P θ es).natDegree ≤ D := by
  unfold compP
  have key : ∀ (S : Polynomial (Fr p)) (L : List (Expression (Fr p))),
      S.natDegree ≤ D → (∀ e ∈ L, (P e).natDegree ≤ D) →
      (L.foldl (fun s e => s * Polynomial.C θ + P e) S).natDegree ≤ D := by
    intro S L
    induction L generalizing S with
    | nil =>
      intro hS _
      simpa using hS
    | cons e L ih =>
      intro hS hL
      rw [List.foldl_cons]
      refine ih _ (by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_mul_C_le S θ).trans hS
        · exact hL e List.mem_cons_self) ?_
      intro e' he'
      exact hL e' (List.mem_cons_of_mem e he')
  exact key 0 es.toList (by simp) h

private theorem natDegree_densP_le (P : Expression (Fr p) → Polynomial (Fr p))
    (θ β : Fr p) (chunk : Array (Array (Expression (Fr p)))) {D : ℕ}
    (h : ∀ es ∈ chunk.toList, ∀ e ∈ es.toList, (P e).natDegree ≤ D) :
    ∀ q ∈ densP P θ β chunk, q.natDegree ≤ D := by
  intro q hq
  unfold densP at hq
  simp only [List.mem_map] at hq
  obtain ⟨es, hes, rfl⟩ := hq
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_compP_le P θ es (h es hes)
  · simp

private theorem natDegree_list_prod_le' {L : List (Polynomial (Fr p))} {D : ℕ}
    (h : ∀ f ∈ L, f.natDegree ≤ D) : (L.prod).natDegree ≤ L.length * D := by
  induction L with
  | nil => simp
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hfs := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    rw [List.prod_cons, List.length_cons, Nat.add_mul, one_mul, Nat.add_comm]
    refine (natDegree_mul_le).trans (Nat.add_le_add hf hfs)

private theorem natDegree_othersSum_le {L : List (Polynomial (Fr p))} {D : ℕ}
    (h : ∀ f ∈ L, f.natDegree ≤ D) : (othersSum L).natDegree ≤ L.length * D := by
  induction L with
  | nil => simp [othersSum]
  | cons f fs ih =>
    have hf := h f List.mem_cons_self
    have hfs := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    have hprod := natDegree_list_prod_le' (L := fs)
      (fun g hg => h g (List.mem_cons_of_mem f hg))
    rw [othersSum, List.length_cons, Nat.add_mul, one_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact hprod.trans (Nat.le_add_right _ _)
    · refine (natDegree_mul_le).trans ?_
      simpa [Nat.add_comm] using Nat.add_le_add hf hfs


/-! ## Permutation identity degrees -/

private theorem natDegree_lag_le {ω : Fr p} {n r : ℕ} (hω : IsPrimitiveRoot ω n)
    (hr : r < n) : (Permutation.lag ω n r).natDegree ≤ n := by
  unfold Permutation.lag
  have hinj : Set.InjOn (fun i => ω ^ i) (Finset.range n : Set ℕ) := fun a ha c hc hac =>
    hω.pow_inj (Finset.mem_range.1 ha) (Finset.mem_range.1 hc) hac
  have h := Lagrange.natDegree_basis (s := Finset.range n) (v := fun i => ω ^ i)
    (i := r) hinj (Finset.mem_range.mpr hr)
  rw [h, Finset.card_range]
  exact Nat.sub_le n 1

private theorem natDegree_lActive_le {ω : Fr p} {n u : ℕ} (hω : IsPrimitiveRoot ω n)
    (hu : u < n) : (Permutation.lActive ω n u).natDegree ≤ n := by
  unfold Permutation.lActive
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_lag_le hω hu
  · refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
    exact natDegree_lag_le hω (Finset.mem_Ico.mp hr).2

private theorem natDegree_prod_finset_le {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (Fr p)) {N : ℕ} (hf : ∀ j, (f j).natDegree ≤ N) :
    (∏ j ∈ s, f j).natDegree ≤ s.card * N := by
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ j ∈ s, (f j).natDegree ≤ ∑ _j ∈ s, N :=
        Finset.sum_le_sum fun j _ => hf j
    _ = s.card * N := by simp

private theorem natDegree_permIdentities_generic {m : ℕ}
    (ω δ β γ : Fr p) (n b ℓ K : ℕ) (P : PermPolys (Fr p) m)
    {N : ℕ} (hn : 0 < n) (hω : IsPrimitiveRoot ω n) (hb : b + 1 < n) (hN : 0 < N)
    (hcol : ∀ j : Fin m, (P.col j).natDegree ≤ N)
    (hsig : ∀ j : Fin m, (P.sigma j).natDegree ≤ N)
    (hz : ∀ a, (P.z a).natDegree ≤ N) :
    ∀ q ∈ Permutation.permIdentities ω δ n b ℓ K β γ P,
      q.natDegree ≤ (N + 1) * (n + 1) * (m + 1) := by
  intro q hq
  unfold Permutation.permIdentities at hq
  split_ifs at hq with hK
  · simp at hq
  · have hlag0 : (Permutation.lag ω n 0).natDegree ≤ n := natDegree_lag_le hω hn
    have hlagU : (Permutation.lag ω n (n - (b + 1))).natDegree ≤ n :=
      natDegree_lag_le hω (by omega)
    have hR : ∀ a b' : ℕ, a ≤ n + b' → b' ≤ 2 * N → a ≤ (N + 1) * (n + 1) * (m + 1) := by
      intro a b' hab hb'
      have h1 : (n + b') ≤ (n + 2 * N) := Nat.add_le_add_left hb' n
      have h2 : n + 2 * N ≤ (N + 1) * (n + 1) := by nlinarith
      have h3 : (N + 1) * (n + 1) ≤ (N + 1) * (n + 1) * (m + 1) := by
        refine Nat.le_mul_of_pos_right _ ?_
        omega
      omega
    rcases List.mem_append.1 hq with hq | hq
    · -- start, last, or link
      rcases List.mem_append.1 hq with hq | hq
      · -- start or last
        rcases List.mem_cons.1 hq with rfl | hq
        · -- idStart
          unfold Permutation.idStart
          refine (natDegree_mul_le).trans ?_
          have hz0 := hz 0
          have h1 : (1 - P.z 0).natDegree ≤ N := by
            have := (natDegree_sub_le (1 : Polynomial (Fr p)) (P.z 0)).trans
              (max_le (by simp) hz0)
            simpa using this
          have := Nat.add_le_add hlag0 h1
          exact hR _ _ this (by omega)
        · rcases List.mem_cons.1 hq with rfl | hq
          · -- idLast
            unfold Permutation.idLast
            refine (natDegree_mul_le).trans ?_
            have hzk := hz (K - 1)
            have h1 : (P.z (K - 1) * P.z (K - 1) - P.z (K - 1)).natDegree ≤ 2 * N := by
              refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
              · refine (natDegree_mul_le).trans ?_
                exact (Nat.add_le_add hzk hzk).trans (by omega)
              · exact hzk.trans (by omega)
            have hsum : (P.z (K - 1) * P.z (K - 1) - P.z (K - 1)).natDegree +
                (Permutation.lag ω n (n - (b + 1))).natDegree ≤ n + 2 * N := by
              have := Nat.add_le_add h1 hlagU
              omega
            exact hR _ _ hsum (by omega)
          · simp at hq
      · -- link
        obtain ⟨i, hi, hq⟩ := List.mem_map.1 hq
        rw [← hq]
        have hi' : i < K - 1 := List.mem_range.1 hi
        unfold Permutation.idLink
        refine (natDegree_mul_le).trans ?_
        have hz1 := hz (i + 1)
        have hz2 := hz (i + 1 - 1)
        have hcomp : ((P.z (i + 1 - 1)).comp
            (Polynomial.C (ω⁻¹ ^ (b + 1)) * X)).natDegree ≤ N := by
          refine natDegree_comp_mul_X_le hz2
        have h1 : (P.z (i + 1) - (P.z (i + 1 - 1)).comp
            (Polynomial.C (ω⁻¹ ^ (b + 1)) * X)).natDegree ≤ N := by
          exact (natDegree_sub_le _ _).trans (max_le hz1 hcomp)
        have hsum : (P.z (i + 1) - (P.z (i + 1 - 1)).comp
            (Polynomial.C (ω⁻¹ ^ (b + 1)) * X)).natDegree +
            (Permutation.lag ω n 0).natDegree ≤ n + N := by
          have := Nat.add_le_add h1 hlag0
          omega
        exact hR _ _ hsum (by omega)
    · -- product
      obtain ⟨a, ha, hq⟩ := List.mem_map.1 hq
      rw [← hq]
      have ha' : a < K := List.mem_range.1 ha
      unfold Permutation.idProduct
      refine (natDegree_mul_le).trans ?_
      have hlactive : (Permutation.lActive ω n (n - (b + 1))).natDegree ≤ n :=
        natDegree_lActive_le hω (by omega)
      have hchunkcard : (chunk ℓ m a).card ≤ m := by
        have := Finset.card_le_univ (chunk ℓ m a)
        simpa using this
      have hf1 : ∀ j, ((P.col j + Polynomial.C β * P.sigma j + Polynomial.C γ)).natDegree ≤ N := by
        intro j
        have h1 := hcol j; have h2 := hsig j
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (natDegree_add_le _ _).trans (max_le h1 ?_)
        exact (natDegree_C_mul_le β (P.sigma j)).trans h2
      have hf2 : ∀ j, ((P.col j + Polynomial.C (β * δ ^ (j : ℕ)) * X +
          Polynomial.C γ)).natDegree ≤ N := by
        intro j
        have h1 := hcol j
        refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
        refine (natDegree_add_le _ _).trans (max_le h1 ?_)
        have hx : (Polynomial.C (β * δ ^ (j : ℕ)) * X).natDegree ≤ 1 :=
          (natDegree_C_mul_le _ X).trans natDegree_X_le
        exact hx.trans hN
      have hp1 : (∏ j ∈ chunk ℓ m a,
          (P.col j + Polynomial.C β * P.sigma j + Polynomial.C γ)).natDegree ≤ m * N := by
        refine (natDegree_prod_finset_le (chunk ℓ m a) _ hf1).trans ?_
        exact Nat.mul_le_mul_right N hchunkcard
      have hp2 : (∏ j ∈ chunk ℓ m a,
          (P.col j + Polynomial.C (β * δ ^ (j : ℕ)) * X + Polynomial.C γ)).natDegree
            ≤ m * N := by
        refine (natDegree_prod_finset_le (chunk ℓ m a) _ hf2).trans ?_
        exact Nat.mul_le_mul_right N hchunkcard
      have hzcomp : ((P.z a).comp (Polynomial.C ω * X)).natDegree ≤ N :=
        natDegree_comp_mul_X_le (hz a)
      have hterm1 : ((P.z a).comp (Polynomial.C ω * X) *
          ∏ j ∈ chunk ℓ m a, (P.col j + Polynomial.C β * P.sigma j + Polynomial.C γ)).natDegree
            ≤ N + m * N := by
        exact natDegree_mul_le.trans (Nat.add_le_add hzcomp hp1)
      have hterm2 : (P.z a * ∏ j ∈ chunk ℓ m a,
          (P.col j + Polynomial.C (β * δ ^ (j : ℕ)) * X + Polynomial.C γ)).natDegree
            ≤ N + m * N := by
        exact natDegree_mul_le.trans (Nat.add_le_add (hz a) hp2)
      have hbig : ((P.z a).comp (Polynomial.C ω * X) *
          ∏ j ∈ chunk ℓ m a, (P.col j + Polynomial.C β * P.sigma j + Polynomial.C γ) -
          P.z a * ∏ j ∈ chunk ℓ m a,
            (P.col j + Polynomial.C (β * δ ^ (j : ℕ)) * X + Polynomial.C γ)).natDegree
            ≤ (m + 1) * N := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · refine hterm1.trans ?_
          have : N + m * N = (m + 1) * N := by rw [Nat.add_mul, one_mul, Nat.add_comm]
          exact this.le
        · refine hterm2.trans ?_
          have : N + m * N = (m + 1) * N := by rw [Nat.add_mul, one_mul, Nat.add_comm]
          exact this.le
      have hsum := Nat.add_le_add hbig hlactive
      have hgoal : (m + 1) * N + n ≤ (N + 1) * (n + 1) * (m + 1) := by
        have hm : 0 ≤ m := Nat.zero_le m
        nlinarith
      exact hsum.trans hgoal


/-! ## Bounding the size of lookup chunks -/

private theorem nextPowerOfTwo_le_two_mul (n : ℕ) (hn : 1 ≤ n) :
    nextPowerOfTwo n ≤ 2 * n := by
  unfold nextPowerOfTwo
  by_cases h : n ≤ 1
  · simp [h]
    omega
  · simp only [h, ↓reduceIte]
    have h2 : n - 1 ≠ 0 := by omega
    calc 2 ^ (Nat.log2 (n - 1) + 1) = 2 * 2 ^ Nat.log2 (n - 1) := by
          rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ 2 * (n - 1) := Nat.mul_le_mul_left 2 (Nat.log2_self_le h2)
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 (Nat.sub_le n 1)

private theorem rustChunks_go_chunk_size_le {α : Type} :
    ∀ (fuel n : ℕ) (xs : Array α) (acc : Array (Array α)),
      (∀ c ∈ acc, c.size ≤ n) →
      ∀ c ∈ rustChunks.go fuel n xs acc, c.size ≤ n := by
  intro fuel n xs acc h
  induction fuel generalizing xs acc with
  | zero =>
    simp only [rustChunks.go]
    exact h
  | succ fuel ih =>
    simp only [rustChunks.go]
    split
    · exact h
    · refine ih _ _ ?_
      intro c hc
      rcases Array.mem_push.1 hc with hc | rfl
      · exact h c hc
      · -- take has size ≤ n
        have : (xs.take n).size = min n xs.size := by simp
        omega

private theorem rustChunks_chunk_size_le {α : Type} {n : ℕ} {site : String}
    {xs : Array α} {chunks : Array (Array α)} (h : rustChunks n site xs = .ok chunks) :
    ∀ c ∈ chunks, c.size ≤ n := by
  unfold rustChunks at h
  split at h
  · cases h
  · cases h
    intro c hc
    exact rustChunks_go_chunk_size_le _ n xs #[] (by simp) c hc

private theorem chunkByDegree_chunk_size_le {F : Type} {l : LogupBatchedArgument F}
    {deg : ℕ} {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c)
    (hdeg : 2 ≤ deg) : ∀ x ∈ c.inputExpressionChunks, x.size ≤ 2 * deg := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, hnb, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, hchunks, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  have hnb_le : nb ≤ nextPowerOfTwo (deg - 1) := by
    unfold LogupBatchedArgument.nbParallelLookupsPerChunk at hnb
    dsimp only at hnb
    split at hnb
    · cases hnb
    · cases hnb
      have h1 : nextPowerOfTwo (deg - 1) + 1 - 1 = nextPowerOfTwo (deg - 1) := by omega
      rw [h1]
      exact Nat.div_le_self _ _
  have hpow : nextPowerOfTwo (deg - 1) ≤ 2 * deg := by
    have h1 := nextPowerOfTwo_le_two_mul (deg - 1) (by omega)
    omega
  intro x hx
  have hxc : x ∈ chunks := by simpa using hx
  have hxs := rustChunks_chunk_size_le hchunks x hxc
  omega


private theorem natDegree_list_sum_le' {L : List (Polynomial (Fr p))} {D : ℕ}
    (h : ∀ f ∈ L, f.natDegree ≤ D) : (L.sum).natDegree ≤ D := by
  induction L with
  | nil => simp
  | cons f fs ih =>
    rw [List.sum_cons]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact h f List.mem_cons_self
    · exact ih (fun g hg => h g (List.mem_cons_of_mem f hg))

private theorem natDegree_lookupPolys_le
    (P : Expression (Fr p) → Polynomial (Fr p)) (θ β : Fr p)
    (l0 lLast lBlind Z Zω m : Polynomial (Fr p))
    (hs : List (Polynomial (Fr p))) (l : LogupChunkedArgument (Fr p))
    {N AI AC S n : ℕ}
    (hl0 : l0.natDegree ≤ n) (hlLast : lLast.natDegree ≤ n)
    (hlBlind : lBlind.natDegree ≤ n)
    (hZ : Z.natDegree ≤ N) (hZω : Zω.natDegree ≤ N) (hm : m.natDegree ≤ N)
    (hhs : ∀ h ∈ hs, h.natDegree ≤ N)
    (hA_sel : (P l.selector).natDegree ≤ AC)
    (hA_table : ∀ e ∈ l.tableExpressions.toList, (P e).natDegree ≤ AC)
    (hA_input : ∀ c ∈ l.inputExpressionChunks.toList, ∀ es ∈ c.toList,
      ∀ e ∈ es.toList, (P e).natDegree ≤ AI)
    (hchunk : ∀ c ∈ l.inputExpressionChunks.toList, c.toList.length ≤ S)
    (hslen : hs.length = l.numChunks)
    (hN : 0 < N) :
    ∀ q ∈ lookupPolys P θ β l0 lLast lBlind Z Zω m hs l,
      q.natDegree ≤ n + 2 * N + S * AI + 2 * AC := by
  intro q hq
  unfold lookupPolys at hq
  simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_cons] at hq
  have hhelper : ∀ c ∈ l.inputExpressionChunks.toList.zip hs,
      (c.2 * (densP P θ β c.1).prod - othersSum (densP P θ β c.1)).natDegree
        ≤ N + S * AI := by
    intro c hc
    obtain ⟨hcin, hchs⟩ := List.of_mem_zip hc
    have hdens : ∀ f ∈ densP P θ β c.1, f.natDegree ≤ AI := by
      refine natDegree_densP_le P θ β c.1 ?_
      intro es hes e he
      exact hA_input c.1 hcin es hes e he
    have hlen : (densP P θ β c.1).length ≤ S := by
      have hlen' : (densP P θ β c.1).length = c.1.toList.length := by
        simp [densP]
      rw [hlen']
      exact hchunk c.1 hcin
    have hprod : ((densP P θ β c.1).prod).natDegree ≤ S * AI := by
      exact (natDegree_list_prod_le' hdens).trans (Nat.mul_le_mul_right AI hlen)
    have hothers : (othersSum (densP P θ β c.1)).natDegree ≤ S * AI := by
      refine (natDegree_othersSum_le hdens).trans ?_
      exact Nat.mul_le_mul_right AI hlen
    have hh := hhs c.2 hchs
    have hmul : (c.2 * (densP P θ β c.1).prod).natDegree ≤ N + S * AI :=
      natDegree_mul_le.trans (Nat.add_le_add hh hprod)
    refine (natDegree_sub_le _ _).trans (max_le hmul ?_)
    exact hothers.trans (Nat.le_add_left _ N)
  have hboundary : ((l0 + lLast) * Z).natDegree ≤ n + 2 * N + S * AI + 2 * AC := by
    have hsum : (l0 + lLast).natDegree ≤ n :=
      (natDegree_add_le _ _).trans (max_le hl0 hlLast)
    have hmul : ((l0 + lLast) * Z).natDegree ≤ n + N :=
      natDegree_mul_le.trans (Nat.add_le_add hsum hZ)
    omega
  have hzsum : (((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum).natDegree
      ≤ N := by
    refine natDegree_list_sum_le' ?_
    intro f hf
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hf
    exact hhs _ (List.of_mem_zip hc).2
  have hzsub : (Zω - Z).natDegree ≤ N :=
    (natDegree_sub_le _ _).trans (max_le hZω hZ)
  have hselmul : (P l.selector *
      ((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum).natDegree ≤ AC + N :=
    natDegree_mul_le.trans (Nat.add_le_add hA_sel hzsum)
  have hleft : (Zω - Z - P l.selector *
      ((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum).natDegree ≤ AC + N := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ hselmul)
    exact hzsub.trans (by omega)
  have hcomp : (compP P θ l.tableExpressions).natDegree ≤ AC := by
    refine natDegree_compP_le P θ l.tableExpressions ?_
    exact hA_table
  have htable : (compP P θ l.tableExpressions + Polynomial.C β).natDegree ≤ AC := by
    refine (natDegree_add_le _ _).trans (max_le hcomp ?_)
    simp
  have hright : ((Zω - Z - P l.selector *
      ((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum) *
      (compP P θ l.tableExpressions + Polynomial.C β)).natDegree ≤ 2 * AC + N := by
    refine natDegree_mul_le.trans ?_
    have := Nat.add_le_add hleft htable
    omega
  have hright2 : (((Zω - Z - P l.selector *
      ((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum) *
      (compP P θ l.tableExpressions + Polynomial.C β)) + m).natDegree ≤ 2 * AC + N := by
    refine (natDegree_add_le _ _).trans (max_le hright ?_)
    exact hm.trans (by omega)
  have hgate : (1 - (lLast + lBlind)).natDegree ≤ n := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · simp
    · refine (natDegree_add_le _ _).trans (max_le hlLast hlBlind)
  have hacc : (((Zω - Z - P l.selector *
      ((l.inputExpressionChunks.toList.zip hs).map Prod.snd).sum) *
      (compP P θ l.tableExpressions + Polynomial.C β) + m) *
        (1 - (lLast + lBlind))).natDegree ≤ n + 2 * N + S * AI + 2 * AC := by
    refine natDegree_mul_le.trans ?_
    have := Nat.add_le_add hright2 hgate
    omega
  rcases hq with hq | hq
  · rcases hq with hq | hq
    · rcases hq with hq | hq
      · rw [hq]
        exact hboundary
      · simp at hq
    · obtain ⟨c, hc, hqeq⟩ := hq
      rw [← hqeq]
      refine (hhelper c hc).trans ?_
      omega
  · rcases hq with hq | hq
    · rw [hq]
      exact hacc
    · simp at hq


private theorem foldl_max_getD_mono {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : Option ℕ),
      init.getD 0 ≤
        (l.foldl (fun a e => some (max (a.getD 0) (f e))) init).getD 1 := by
  intro l
  induction l with
  | nil =>
    intro init
    cases init with
    | none => simp
    | some m => simp
  | cons y ys ih =>
    intro init
    rw [List.foldl_cons]
    have hstep : init.getD 0 ≤
        (some (max (init.getD 0) (f y)) : Option ℕ).getD 0 := by
      simp [Nat.le_max_left]
    exact hstep.trans (ih (some (max (init.getD 0) (f y))))

private theorem foldl_max_getD_ge {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : Option ℕ) (x : α), x ∈ l →
      f x ≤ (l.foldl (fun a e => some (max (a.getD 0) (f e))) init).getD 1 := by
  intro l
  induction l with
  | nil => intro init x hx; simp at hx
  | cons y ys ih =>
    intro init x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · have hstep : f x ≤
          (some (max (init.getD 0) (f x)) : Option ℕ).getD 0 := by
        simp [Nat.le_max_right]
      exact hstep.trans (foldl_max_getD_mono f ys _)
    · exact ih _ x hx

private theorem foldl_g_isSome {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : Option ℕ), l ≠ [] →
      ∃ m, l.foldl (fun a e => some (max (a.getD 0) (f e))) init = some m := by
  intro l
  induction l with
  | nil => intro init h; exact absurd rfl h
  | cons y ys ih =>
    intro init _
    cases ys with
    | nil => exact ⟨_, rfl⟩
    | cons z zs =>
      rw [List.foldl_cons]
      exact ih (some (max (init.getD 0) (f y))) (by simp)

private theorem foldl_max_isSome_of_mem {α : Type} (f : α → ℕ) :
    ∀ (l : List α) (init : Option ℕ) (x : α), x ∈ l →
      ∃ m, l.foldl (fun a e => some (max (a.getD 0) (f e))) init = some m := by
  intro l
  induction l with
  | nil => intro init x hx; simp at hx
  | cons y ys ih =>
    intro init x hx
    rw [List.foldl_cons]
    rcases List.mem_cons.1 hx with rfl | hx
    · cases ys with
      | nil => exact ⟨_, rfl⟩
      | cons z zs => exact foldl_g_isSome f (z :: zs) _ (by simp)
    · exact ih _ x hx

private theorem nested_foldl_getD_mono {α : Type} (f : α → ℕ) :
    ∀ (yss : List (List α)) (init : Option ℕ),
      init.getD 0 ≤
        (yss.foldl (fun inner ys =>
          ys.foldl (fun a e => some (max (a.getD 0) (f e))) inner) init).getD 1 := by
  intro yss
  induction yss with
  | nil =>
    intro init
    cases init with
    | none => simp
    | some m => simp
  | cons z zs ih =>
    intro init
    rw [List.foldl_cons]
    cases z with
    | nil => simpa using ih init
    | cons y ys =>
      obtain ⟨m, hm⟩ := foldl_g_isSome f (y :: ys) init (by simp)
      have hstep : init.getD 0 ≤ m := by
        have := foldl_max_getD_mono f (y :: ys) init
        rw [hm] at this
        simpa using this
      have htail := ih (some m)
      rw [hm]
      exact hstep.trans (by simpa using htail)

private theorem foldl_nested_degree_ge {α : Type} (f : α → ℕ) :
    ∀ (xs : List (List α)) (init : Option ℕ) (x : α), x ∈ xs.flatten →
      f x ≤ (xs.foldl (fun inner ys =>
        ys.foldl (fun a e => some (max (a.getD 0) (f e))) inner) init).getD 1 := by
  intro xs
  induction xs with
  | nil => intro init x hx; simp at hx
  | cons ys yss ih =>
    intro init x hx
    rw [List.foldl_cons]
    simp only [List.flatten_cons, List.mem_append] at hx
    rcases hx with hx | hx
    · have hle := foldl_max_getD_ge f ys init x hx
      obtain ⟨m, hm⟩ := foldl_max_isSome_of_mem f ys init x hx
      have htail := nested_foldl_getD_mono f yss (some m)
      rw [hm] at hle ⊢
      exact hle.trans (by simpa using htail)
    · exact ih _ x hx

private theorem degree_le_maxDegreeNested_getD {F : Type}
    {L : Array (Array (Expression F))} {es : Array (Expression F)}
    (hes : es ∈ L.toList) {e : Expression F} (he : e ∈ es.toList) :
    e.degree ≤ (maxDegreeNested L).getD 1 := by
  have hg : ∀ (l : List (Expression F)) (init : Option ℕ),
      l.foldl (fun a e => match a with
        | none => some (Expression.degree e)
        | some m => some (max m (Expression.degree e))) init
      = l.foldl (fun a e => some (max (a.getD 0) (Expression.degree e))) init := by
    intro l
    induction l with
    | nil => intro init; rfl
    | cons y ys ih =>
      intro init
      rw [List.foldl_cons]
      cases init with
      | none => simpa using ih (some (Expression.degree y))
      | some m => simpa using ih (some (max m (Expression.degree y)))
  have houter : maxDegreeNested L =
      L.toList.foldl (fun inner ys =>
        ys.toList.foldl (fun a e => some (max (a.getD 0) (Expression.degree e))) inner) none := by
    unfold maxDegreeNested
    rw [← Array.foldl_toList]
    congr 1
    funext inner ys
    rw [← Array.foldl_toList]
    exact hg ys.toList inner
  let xs := L.toList.map Array.toList
  have hxmem : e ∈ xs.flatten := by
    apply List.mem_flatten.mpr
    refine ⟨es.toList, ?_, he⟩
    exact List.mem_map.mpr ⟨es, hes, rfl⟩
  have hbound := foldl_nested_degree_ge (Expression.degree (F := F)) xs none e hxmem
  have hmapfold : xs.foldl (fun inner ys =>
      ys.foldl (fun a e => some (max (a.getD 0) (Expression.degree e))) inner) none
      = L.toList.foldl (fun inner ys =>
        ys.toList.foldl (fun a e => some (max (a.getD 0) (Expression.degree e))) inner) none := by
    rw [show xs = L.toList.map Array.toList from rfl, List.foldl_map]
  rw [hmapfold, ← houter] at hbound
  exact hbound

private theorem foldr_max_mul_le {l : List ℕ} {d B : ℕ}
    (h : ∀ x ∈ l, x * d ≤ B) : l.foldr max 0 * d ≤ B := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.foldr_cons]
    rw [← Nat.mul_max_mul_right]
    exact max_le ha ht

private theorem chunkByDegree_chunk_mul_le {F : Type} {l : LogupBatchedArgument F}
    {deg : ℕ} {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) :
    ∀ x ∈ c.inputExpressionChunks,
      x.size * (maxDegreeNested l.inputExpressions).getD 1 ≤ nextPowerOfTwo (deg - 1) := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, hnb, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, hchunks, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  unfold LogupBatchedArgument.nbParallelLookupsPerChunk at hnb
  dsimp only at hnb
  split at hnb
  · cases hnb
  · cases hnb
    intro x hx
    have hxc : x ∈ chunks := by simpa using hx
    have hsize : x.size ≤ (nextPowerOfTwo (deg - 1) + 1 - 1) /
        (maxDegreeNested l.inputExpressions).getD 1 :=
      rustChunks_chunk_size_le hchunks x hxc
    have h1 : x.size * (maxDegreeNested l.inputExpressions).getD 1 ≤
        ((nextPowerOfTwo (deg - 1) + 1 - 1) /
          (maxDegreeNested l.inputExpressions).getD 1) *
          (maxDegreeNested l.inputExpressions).getD 1 :=
      Nat.mul_le_mul_right _ hsize
    have h2 := Nat.div_mul_le_self (nextPowerOfTwo (deg - 1) + 1 - 1)
      ((maxDegreeNested l.inputExpressions).getD 1)
    have h3 : nextPowerOfTwo (deg - 1) + 1 - 1 = nextPowerOfTwo (deg - 1) := by omega
    omega

private theorem chunkByDegree_selector_eq {F : Type} {l : LogupBatchedArgument F}
    {deg : ℕ} {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) :
    c.selector = l.selector := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, _, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, _, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  rfl

private theorem chunkByDegree_table_eq {F : Type} {l : LogupBatchedArgument F}
    {deg : ℕ} {c : LogupChunkedArgument F} (h : l.chunkByDegree deg = .ok c) :
    c.tableExpressions = l.tableExpressions := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, _, h⟩ := Midfall.Proofs.bind_ok h
  obtain ⟨chunks, _, h⟩ := Midfall.Proofs.bind_ok h
  cases h
  rfl

private theorem blinding_lt_of_keyOf {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    C.blinding + 1 < C.n := by
  obtain ⟨b, hbf, hbn⟩ := hK.shape.blinding
  have hbl : C.blinding = b := by
    unfold Circuit.blinding
    rw [← hK.cs]
    cases h : vk.cs.blindingFactors with
    | error _ => simp [h] at hbf
    | ok v => simp [h] at hbf ⊢; exact hbf
  have hvc : vk.n = C.n := by
    rw [VerifyingKey.n, hK.domain.rows]
    rfl
  rw [hbl]
  rwa [hvc] at hbn

private theorem lookup_bound_arith (M N n idB ell L circDeg : ℕ)
    (hN : 0 < N) (hn : 0 < n) (hid : 1 ≤ idB) (hL : 1 ≤ L)
    (hcirc : circDeg ≤ (M + 2) * (ell + 1)) :
    n + 2 * N + 2 * circDeg * N + 2 * M * N ≤
      (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L + n := by
  let A := (M + 2) * (ell + 1)
  let R := (N + 1) * (n + 1) * (idB + 1) * L
  have hA2 : M + 2 ≤ A := by
    dsimp only [A]
    exact Nat.le_mul_of_pos_right (M + 2) (by omega)
  have hcirc2 : 2 * circDeg * N ≤ 2 * A * N :=
    Nat.mul_le_mul_right N (Nat.mul_le_mul_left 2 hcirc)
  have hmul : (M + 2) * (2 * N) ≤ A * (2 * N) :=
    Nat.mul_le_mul_right (2 * N) hA2
  have hmul' : 2 * M * N + 4 * N ≤ 2 * A * N := by
    have h1 : (M + 2) * (2 * N) = 2 * M * N + 4 * N := by ring
    have h2 : A * (2 * N) = 2 * A * N := by ring
    rwa [h1, h2] at hmul
  have hMN : 2 * N + 2 * M * N ≤ 2 * A * N := by
    have hle : 2 * M * N + 2 * N ≤ 2 * M * N + 4 * N :=
      Nat.add_le_add_left (by omega) _
    simpa [Nat.add_comm] using hle.trans hmul'
  have hrestA : 2 * N + 2 * circDeg * N + 2 * M * N ≤ 4 * A * N := by
    have hsum := Nat.add_le_add hMN hcirc2
    have hsym : 2 * N + 2 * circDeg * N + 2 * M * N =
        (2 * N + 2 * M * N) + 2 * circDeg * N := by omega
    rw [hsym]
    have : 2 * A * N + 2 * A * N = 4 * A * N := by ring
    omega
  have hR : 4 * N ≤ R := by
    have h1 : 2 * N ≤ (N + 1) * (n + 1) := by
      have := Nat.mul_le_mul (show N ≤ N + 1 by omega) (show 2 ≤ n + 1 by omega)
      have hNN2 : N * 2 = 2 * N := by ring
      simpa [hNN2] using this
    have h2 : 4 * N ≤ (N + 1) * (n + 1) * (idB + 1) := by
      have hstep := Nat.mul_le_mul h1 (show 2 ≤ idB + 1 by omega)
      have heq : 2 * N * 2 = 4 * N := by ring
      rw [heq] at hstep
      exact hstep
    have htmp : 4 * N ≤ ((N + 1) * (n + 1) * (idB + 1)) * L :=
      h2.trans (Nat.le_mul_of_pos_right _ (by omega))
    simpa [R, Nat.mul_assoc] using htmp
  have hB : (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L = A * R := by
    dsimp only [A, R]; ring
  have hbound : 2 * N + 2 * circDeg * N + 2 * M * N ≤
      (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L := by
    rw [hB]
    have h4 : 4 * A * N ≤ A * R := by
      have := Nat.mul_le_mul_left A hR
      -- A * (4N) = 4 A N
      have hAR : A * (4 * N) = 4 * A * N := by ring
      rwa [hAR] at this
    exact hrestA.trans h4
  omega




private theorem le_residual_bound_of_le_poly (M N n idB ell L x : ℕ)
    (hN : 0 < N) (hn : 0 < n) (hid : 1 ≤ idB) (hL : 1 ≤ L)
    (hx : x ≤ (M + 2) * (N + 1) * (n + 1)) :
    x ≤ (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L + n := by
  let P := (M + 2) * (N + 1) * (n + 1)
  let E := (idB + 1) * (ell + 1) * L
  have hEpos : 0 < E := by
    dsimp only [E]
    have h1 : 0 < idB + 1 := by omega
    have h2 : 0 < ell + 1 := by omega
    have h3 : 0 < L := by omega
    exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
  have hB : (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L = P * E := by
    dsimp only [P, E]; ring
  calc x ≤ P := hx
    _ ≤ P * E := Nat.le_mul_of_pos_right P hEpos
    _ = (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L := hB.symm
    _ ≤ (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L + n :=
        Nat.le_add_right _ _

private theorem residual_delta_arith (M N n idB ell L : ℕ)
    (hN : 0 < N) (hn : 0 < n) (hid : 1 ≤ idB) (hL : 1 ≤ L) :
    n + (ell - 1) * (n - 1) + N ≤
      (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L + n := by
  let C0 := (N + 1) * (n + 1) * (ell + 1)
  let Q := (M + 2) * (idB + 1) * L
  have hterm1 : (ell - 1) * (n - 1) ≤ C0 := by
    have h1 : (ell - 1) * (n - 1) ≤ (ell + 1) * (n + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hposN : 0 < N + 1 := by omega
    have h2 : (ell + 1) * (n + 1) ≤ ((ell + 1) * (n + 1)) * (N + 1) :=
      Nat.le_mul_of_pos_right _ hposN
    have heq : ((ell + 1) * (n + 1)) * (N + 1) = C0 := by dsimp only [C0]; ring
    exact h1.trans (h2.trans (le_of_eq heq))
  have hNle : N ≤ C0 := by
    have hnn : 0 < (n + 1) * (ell + 1) :=
      Nat.mul_pos (by omega) (by omega)
    have h1 : N ≤ N + 1 := by omega
    have h2 : N + 1 ≤ (N + 1) * ((n + 1) * (ell + 1)) :=
      Nat.le_mul_of_pos_right _ hnn
    have heq : (N + 1) * ((n + 1) * (ell + 1)) = C0 := by dsimp only [C0]; ring
    exact h1.trans (h2.trans (le_of_eq heq))
  have hQ : 4 ≤ Q := by
    dsimp only [Q]
    have h1 : 2 ≤ M + 2 := by omega
    have h2 : 2 ≤ idB + 1 := by omega
    have h12 : 4 ≤ (M + 2) * (idB + 1) := by
      have := Nat.mul_le_mul h1 h2
      simpa using this
    have hmul : 4 * L ≤ (M + 2) * (idB + 1) * L :=
      Nat.mul_le_mul_right L h12
    omega
  have hB : (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L = C0 * Q := by
    dsimp only [C0, Q]; ring
  have htermSum : (ell - 1) * (n - 1) + N ≤ 2 * C0 := by omega
  have h2C : 2 * C0 ≤ C0 * Q := by
    have h24 : 2 * C0 ≤ 4 * C0 := Nat.mul_le_mul_right C0 (by omega)
    have h4Q := Nat.mul_le_mul_left C0 hQ
    have h24' : 2 * C0 ≤ C0 * 4 := by simpa [mul_comm] using h24
    exact h24'.trans h4Q
  have hmain : (ell - 1) * (n - 1) + N ≤
      (M + 2) * (N + 1) * (n + 1) * (idB + 1) * (ell + 1) * L := by
    rw [hB]
    exact htermSum.trans h2C
  omega

private theorem natDegree_lookupIdentitiesC_le
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (hdeg : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1)) :
    ∀ q ∈ lookupIdentitiesC (extractEnv (P := P) C τ N ms ρ ch.user inst) C ρ.poly ch,
      q.natDegree ≤ residualBound C F N := by
  intro q hq
  unfold lookupIdentitiesC at hq
  rcases List.mem_flatMap.1 hq with ⟨l, _, hql⟩
  let L0 : LogupBatchedArgument (Fr p) := C.cs.lookups[l.1]'l.2
  have hL0mem : L0 ∈ C.cs.lookups.toList := by
    dsimp only [L0]
    exact Array.mem_toList_iff.mpr (Array.getElem_mem l.2)
  cases hck : L0.chunkByDegree (circDeg C) with
  | error _ =>
    simp only [L0, hck] at hql
    simp at hql
  | ok cl =>
    -- unfold the branch in hql
    have hql' : q ∈ lookupPolys (denotePoly (extractEnv (P := P) C τ N ms ρ ch.user inst))
        ch.θ ch.β (lagPieces C).1 (lagPieces C).2.1 (lagPieces C).2.2
        (ρ.poly (idxLookupAccC C l.1))
        ((ρ.poly (idxLookupAccC C l.1)).comp (Polynomial.C C.ω * X))
        (ρ.poly (idxLookupMC C l.1))
        (List.ofFn fun j : Fin cl.numChunks => ρ.poly (idxLookupHelperC C l.1 j.1)) cl := by
      simpa [L0, hck] using hql
    have hω : IsPrimitiveRoot C.ω C.n := by
      simpa [Circuit.n] using hK.domain.primitive
    have hn : 0 < C.n := Nat.two_pow_pos C.k
    have hN : 0 < N := lt_of_lt_of_le hn hK.fits
    have hb := blinding_lt_of_keyOf (P := P) hK
    have hcols := extractEnv_columns_natDegree_le (P := P) hK ms ρ ch.user inst
    let dL := (maxDegreeNested L0.inputExpressions).getD 1
    let S := (cl.inputExpressionChunks.toList.map fun c => c.toList.length).foldr max 0
    let lags := lagPieces C
    let Z := ρ.poly (idxLookupAccC C l.1)
    let Zω := Z.comp (Polynomial.C C.ω * X)
    let m := ρ.poly (idxLookupMC C l.1)
    let hs : List (Polynomial (Fr p)) :=
      List.ofFn fun j : Fin cl.numChunks => ρ.poly (idxLookupHelperC C l.1 j.1)
    have hl0 : lags.1.natDegree ≤ C.n := by
      dsimp only [lags, lagPieces]
      exact natDegree_lag_le hω hn
    have hlLast : lags.2.1.natDegree ≤ C.n := by
      dsimp only [lags, lagPieces]
      exact natDegree_lag_le hω (by omega)
    have hlBlind : lags.2.2.natDegree ≤ C.n := by
      dsimp only [lags, lagPieces]
      refine natDegree_sum_le_of_forall_le _ _ fun r hr => ?_
      exact natDegree_lag_le hω (Finset.mem_Ico.mp hr).2
    have hZ : Z.natDegree ≤ N := by
      dsimp only [Z]
      exact (repsPoly_natDegree_lt (P := P) hK ρ _).le
    have hZω : Zω.natDegree ≤ N := by
      dsimp only [Zω]
      exact natDegree_comp_mul_X_le hZ
    have hm : m.natDegree ≤ N := by
      dsimp only [m]
      exact (repsPoly_natDegree_lt (P := P) hK ρ _).le
    have hhs : ∀ h ∈ hs, h.natDegree ≤ N := by
      intro h hh
      dsimp only [hs] at hh
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hh
      exact (repsPoly_natDegree_lt (P := P) hK ρ _).le
    have hden : ∀ e : Expression (Fr p),
        (denotePoly (extractEnv (P := P) C τ N ms ρ ch.user inst) e).natDegree
          ≤ e.degree * N :=
      fun e => natDegree_denotePoly_le _ N hcols.1 hcols.2.1 hcols.2.2 e
    have hsel_eq := chunkByDegree_selector_eq hck
    have htab_eq := chunkByDegree_table_eq hck
    have hA_sel : (denotePoly (extractEnv (P := P) C τ N ms ρ ch.user inst) cl.selector).natDegree
        ≤ maxExprDegC C * N := by
      rw [hsel_eq]
      refine (hden _).trans ?_
      exact Nat.mul_le_mul_right N (lookup_selector_degree_le_maxExprDegC C hL0mem)
    have hA_table : ∀ e ∈ cl.tableExpressions.toList,
        (denotePoly (extractEnv (P := P) C τ N ms ρ ch.user inst) e).natDegree
          ≤ maxExprDegC C * N := by
      intro e he
      rw [htab_eq] at he
      refine (hden _).trans ?_
      exact Nat.mul_le_mul_right N (lookup_table_degree_le_maxExprDegC C hL0mem he)
    have hflat := chunkByDegree_flatten hck
    have hA_input : ∀ c ∈ cl.inputExpressionChunks.toList, ∀ es ∈ c.toList,
        ∀ e ∈ es.toList,
        (denotePoly (extractEnv (P := P) C τ N ms ρ ch.user inst) e).natDegree
          ≤ dL * N := by
      intro c hc es hes e he
      have hesL : es ∈ L0.inputExpressions.toList := by
        have hmem : es ∈ (cl.inputExpressionChunks.toList.map Array.toList).flatten := by
          apply List.mem_flatten.mpr
          refine ⟨c.toList, ?_, hes⟩
          exact List.mem_map.mpr ⟨c, hc, rfl⟩
        rwa [hflat] at hmem
      have hedeg : e.degree ≤ dL := by
        dsimp only [dL]
        exact degree_le_maxDegreeNested_getD hesL he
      refine (hden _).trans ?_
      exact Nat.mul_le_mul_right N hedeg
    have hchunk : ∀ c ∈ cl.inputExpressionChunks.toList, c.toList.length ≤ S := by
      intro c hc
      dsimp only [S]
      exact le_foldr_max (List.mem_map.mpr ⟨c, hc, rfl⟩)
    have hSd : S * dL ≤ nextPowerOfTwo (circDeg C - 1) := by
      dsimp only [S]
      refine foldr_max_mul_le ?_
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      have hcarr : c ∈ cl.inputExpressionChunks := Array.mem_toList_iff.mp hc
      have hcm := chunkByDegree_chunk_mul_le hck c hcarr
      simpa [dL] using hcm
    have hSA : S * (dL * N) ≤ 2 * circDeg C * N := by
      have h3 := three_le_circDeg (P := P) hK
      have hpow := nextPowerOfTwo_le_two_mul (circDeg C - 1) (by omega)
      have hstep : S * (dL * N) = (S * dL) * N := by rw [Nat.mul_assoc]
      rw [hstep]
      refine (Nat.mul_le_mul_right N hSd).trans ?_
      refine (Nat.mul_le_mul_right N hpow).trans ?_
      exact Nat.mul_le_mul_right N (by omega)
    have hpoly := natDegree_lookupPolys_le
      (denotePoly (extractEnv (P := P) C τ N ms ρ ch.user inst))
      ch.θ ch.β lags.1 lags.2.1 lags.2.2 Z Zω m hs cl
      (N := N) (AI := dL * N) (AC := maxExprDegC C * N) (S := S) (n := C.n)
      hl0 hlLast hlBlind hZ hZω hm hhs hA_sel hA_table hA_input hchunk
      (by simp [hs, LogupChunkedArgument.numChunks]) hN
    have hqpoly : q.natDegree ≤ C.n + 2 * N + S * (dL * N) + 2 * (maxExprDegC C * N) := by
      apply hpoly
      simpa [lags, Z, Zω, m, hs] using hql'
    have harith := lookup_bound_arith (maxExprDegC C) N C.n (idBound C)
      (quotientLimbsC C F)
      (C.cs.gates.size + C.cs.lookups.size + C.cs.trashcans.size +
        C.cs.permutation.columns.size + 1) (circDeg C)
      hN hn (by unfold idBound; omega) (by omega) hdeg
    have hL1 : 1 ≤ C.cs.gates.size + C.cs.lookups.size + C.cs.trashcans.size +
        C.cs.permutation.columns.size + 1 := by omega
    -- combine SA bound and arithmetic
    have hinner : C.n + 2 * N + S * (dL * N) + 2 * (maxExprDegC C * N) ≤
        C.n + 2 * N + 2 * circDeg C * N + 2 * maxExprDegC C * N := by
      have := Nat.add_le_add_left hSA (C.n + 2 * N)
      have h2 : C.n + 2 * N + S * (dL * N) + 2 * (maxExprDegC C * N) =
          (C.n + 2 * N + S * (dL * N)) + 2 * (maxExprDegC C * N) := by ring
      have h3 : C.n + 2 * N + 2 * circDeg C * N + 2 * maxExprDegC C * N =
          (C.n + 2 * N + 2 * circDeg C * N) + 2 * (maxExprDegC C * N) := by ring
      rw [h2, h3]
      exact Nat.add_le_add_right this _
    have hfinal := hqpoly.trans hinner
    -- rewrite residualBound as base + C.n
    unfold residualBound
    -- harith has exact base expression; align
    refine hfinal.trans ?_
    convert harith using 2 <;> ring

/-- **Every flat identity has degree at most `residualBound C F N`** (for the extracted
    environment), assuming `KeyOf` and the circuit-degree bound `hdeg`. -/
theorem flatIdentities_natDegree_le_residualBound
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (hdeg : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1)) :
    ∀ Q ∈ flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst) C ρ.poly ch,
      Q.natDegree ≤ residualBound C F N := by
  let env := extractEnv (P := P) C τ N ms ρ ch.user inst
  let M := maxExprDegC C
  let L := C.cs.gates.size + C.cs.lookups.size + C.cs.trashcans.size +
    C.cs.permutation.columns.size + 1
  let Rsmall := (M + 2) * (N + 1) * (C.n + 1)
  have hω : IsPrimitiveRoot C.ω C.n := by
    simpa [Circuit.n] using hK.domain.primitive
  have hn : 0 < C.n := Nat.two_pow_pos C.k
  have hN : 0 < N := lt_of_lt_of_le hn hK.fits
  have hb := blinding_lt_of_keyOf (P := P) hK
  have hcols := extractEnv_columns_natDegree_le (P := P) hK ms ρ ch.user inst
  have hf := hcols.1
  have ha := hcols.2.1
  have hi := hcols.2.2
  have hidB : 1 ≤ idBound C := by
    unfold idBound
    omega
  have hL : 1 ≤ L := by
    dsimp only [L]
    omega
  have hgatePoly : ∀ g ∈ C.cs.gates.toList, ∀ P' ∈ g.polys.toList,
      N + P'.degree * N ≤ Rsmall := by
    intro g hg P' hP'
    have hd : P'.degree ≤ M := by
      dsimp only [M]
      exact gate_degree_le_maxExprDegC C hg hP'
    have h1 : N + P'.degree * N ≤ N + M * N :=
      Nat.add_le_add_left (Nat.mul_le_mul_right N hd) N
    have h2 : N + M * N = (M + 1) * N := by ring
    have h3 : (M + 1) * N ≤ (M + 2) * (N + 1) := by
      exact Nat.mul_le_mul (by omega) (by omega)
    have h4 : (M + 2) * (N + 1) ≤ Rsmall := by
      dsimp only [Rsmall]
      exact Nat.le_mul_of_pos_right _ (by omega)
    exact (h1.trans (le_of_eq h2)).trans (h3.trans h4)
  have hgates : ∀ Q ∈ gateIdentities env C.cs, Q.natDegree ≤ residualBound C F N := by
    intro Q hQ
    have hbQ : Q.natDegree ≤ Rsmall :=
      natDegree_gateIdentities_le env C.cs N Rsmall hf ha hi hgatePoly Q hQ
    have hR : Rsmall ≤ residualBound C F N := by
      unfold residualBound
      simpa [Rsmall, M, L] using
        le_residual_bound_of_le_poly M N C.n (idBound C) (quotientLimbsC C F) L
          Rsmall hN hn hidB hL (le_refl Rsmall)
    exact hbQ.trans hR
  have hperm : ∀ Q ∈ permIdentitiesC env C ρ.poly ch, Q.natDegree ≤ residualBound C F N := by
    intro Q hQ
    have hcolpoly : ∀ col : Column, (env.colPoly col).natDegree ≤ N := by
      intro col
      unfold PolyEnv.colPoly
      cases col.columnType with
      | advice i => exact ha col.index
      | fixed => exact hf col.index
      | «instance» => exact hi col.index
    have hcol : ∀ j : Fin C.cs.permutation.columns.size,
        ((permPolysC env C ρ.poly).col j).natDegree ≤ N := by
      intro j
      exact hcolpoly (C.cs.permutation.columns[j.1]'j.2)
    have hsig : ∀ j : Fin C.cs.permutation.columns.size,
        ((permPolysC env C ρ.poly).sigma j).natDegree ≤ N := by
      intro j
      exact (natDegree_sigmaPoly_lt (P := P) hK j.1).le
    have hz : ∀ a, ((permPolysC env C ρ.poly).z a).natDegree ≤ N := by
      intro a
      exact (repsPoly_natDegree_lt (P := P) hK ρ _).le
    have hQ' : Q ∈ Permutation.permIdentities C.ω C.δ C.n C.blinding (circDeg C - 2)
        (permSetsC C) ch.β ch.γ (permPolysC env C ρ.poly) := by
      simpa [permIdentitiesC] using hQ
    have hbQ := natDegree_permIdentities_generic C.ω C.δ ch.β ch.γ C.n C.blinding
      (circDeg C - 2) (permSetsC C) (permPolysC env C ρ.poly) hn hω hb hN
      hcol hsig hz Q hQ'
    let E2 := (M + 2) * (idBound C + 1) * (quotientLimbsC C F + 1)
    have hE2pos : 0 < E2 := by
      dsimp only [E2]
      have h1 : 0 < M + 2 := by omega
      have h2 : 0 < idBound C + 1 := by omega
      have h3 : 0 < quotientLimbsC C F + 1 := by omega
      exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    have hmL : C.cs.permutation.columns.size + 1 ≤ L := by
      dsimp only [L]; omega
    have hRperm : (N + 1) * (C.n + 1) * (C.cs.permutation.columns.size + 1) ≤
        (N + 1) * (C.n + 1) * L :=
      Nat.mul_le_mul_left ((N + 1) * (C.n + 1)) hmL
    have hB_eq : (M + 2) * (N + 1) * (C.n + 1) * (idBound C + 1) *
        (quotientLimbsC C F + 1) * L = ((N + 1) * (C.n + 1) * L) * E2 := by
      dsimp only [E2]; ring
    have hR : (N + 1) * (C.n + 1) * (C.cs.permutation.columns.size + 1) ≤
        residualBound C F N := by
      calc (N + 1) * (C.n + 1) * (C.cs.permutation.columns.size + 1)
          ≤ (N + 1) * (C.n + 1) * L := hRperm
        _ ≤ ((N + 1) * (C.n + 1) * L) * E2 := Nat.le_mul_of_pos_right _ hE2pos
        _ = (M + 2) * (N + 1) * (C.n + 1) * (idBound C + 1) *
              (quotientLimbsC C F + 1) * L := hB_eq.symm
        _ ≤ (M + 2) * (N + 1) * (C.n + 1) * (idBound C + 1) *
              (quotientLimbsC C F + 1) * L + C.n := Nat.le_add_right _ _
        _ = residualBound C F N := by rfl
    exact hbQ.trans hR
  have hlookup : ∀ Q ∈ lookupIdentitiesC env C ρ.poly ch,
      Q.natDegree ≤ residualBound C F N :=
    natDegree_lookupIdentitiesC_le (P := P) hK ms ρ ch inst hdeg
  have htrash : ∀ Q ∈ trashIdentitiesC env C ρ.poly ch.trash,
      Q.natDegree ≤ residualBound C F N := by
    intro Q hQ
    unfold trashIdentitiesC at hQ
    have hts : ∀ i : Fin C.cs.trashcans.size,
        (ρ.poly (idxTrashC C i.1)).natDegree ≤ N := by
      intro i; exact (repsPoly_natDegree_lt (P := P) hK ρ _).le
    have hdegT : ∀ τ ∈ C.cs.trashcans,
        (∀ c ∈ τ.constraintExpressions, c.degree * N ≤ Rsmall) ∧
          τ.selector.degree * N + N ≤ Rsmall := by
      intro τ hτ
      have hτlist : τ ∈ C.cs.trashcans.toList := Array.mem_toList_iff.mpr hτ
      constructor
      · intro c hc
        have hclist : c ∈ τ.constraintExpressions.toList := Array.mem_toList_iff.mpr hc
        have hcd : c.degree ≤ M := by
          dsimp only [M]
          exact trash_constraint_degree_le_maxExprDegC C hτlist hclist
        have h1 : c.degree * N ≤ M * N := Nat.mul_le_mul_right N hcd
        have h2 : M * N ≤ (M + 2) * (N + 1) := by
          have := Nat.mul_le_mul (show M ≤ M + 2 by omega) (show N ≤ N + 1 by omega)
          simpa using this
        have h3 : (M + 2) * (N + 1) ≤ Rsmall := by
          dsimp only [Rsmall]
          exact Nat.le_mul_of_pos_right _ (by omega)
        exact (h1.trans h2).trans h3
      · have hsd : τ.selector.degree ≤ M := by
          dsimp only [M]
          exact trash_selector_degree_le_maxExprDegC C hτlist
        have h1 : τ.selector.degree * N + N ≤ M * N + N :=
          Nat.add_le_add_right (Nat.mul_le_mul_right N hsd) N
        have h2 : M * N + N = (M + 1) * N := by ring
        have h3 : (M + 1) * N ≤ (M + 2) * (N + 1) := by
          exact Nat.mul_le_mul (by omega) (by omega)
        have h4 : (M + 2) * (N + 1) ≤ Rsmall := by
          dsimp only [Rsmall]
          exact Nat.le_mul_of_pos_right _ (by omega)
        exact (h1.trans (le_of_eq h2)).trans (h3.trans h4)
    have hbQ := natDegree_trashIdentities_le env C.cs ch.trash
      (fun i : Fin C.cs.trashcans.size => ρ.poly (idxTrashC C i.1)) N N Rsmall
      hf ha hi hts hdegT Q hQ
    have hR : Rsmall ≤ residualBound C F N := by
      unfold residualBound
      simpa [Rsmall, M, L] using
        le_residual_bound_of_le_poly M N C.n (idBound C) (quotientLimbsC C F) L
          Rsmall hN hn hidB hL (le_refl Rsmall)
    exact hbQ.trans hR
  intro Q hQ
  have hflat : flatIdentities env C ρ.poly ch =
      [gateIdentities env C.cs, permIdentitiesC env C ρ.poly ch,
        lookupIdentitiesC env C ρ.poly ch, trashIdentitiesC env C ρ.poly ch.trash].flatten := by
    simp [flatIdentities]
  rw [hflat] at hQ
  rcases List.mem_flatten.1 hQ with ⟨l, hl, hQl⟩
  have hmem : l = gateIdentities env C.cs ∨
      l = permIdentitiesC env C ρ.poly ch ∨
      l = lookupIdentitiesC env C ρ.poly ch ∨
      l = trashIdentitiesC env C ρ.poly ch.trash := by
    simpa using hl
  rcases hmem with rfl | rfl | rfl | rfl
  · exact hgates Q hQl
  · exact hperm Q hQl
  · exact hlookup Q hQl
  · exact htrash Q hQl

/-- **The length guard of `badChallenge_of_mem_badY`**, on the extracted environment.
    This is unconditional (only structural; the `KeyOf` argument is kept for uniform use). -/
theorem yGuard_of_keyOf
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p)) (inst : Array (Fr p)) :
    (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst) C ρ.poly ch).length
      ≤ idBound C :=
  flatIdentities_length_le_idBound _ C ρ.poly ch

/-- **The primitive-root and residual-degree guard of `badChallenge_of_mem_badX`**, on
    the extracted environment, from `KeyOf` and the circuit-degree bound `hdeg`. -/
theorem xGuard_of_keyOf
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (hdeg : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1)) :
    IsPrimitiveRoot (extractEnv (P := P) C τ N ms ρ ch.user inst).ω C.n ∧
      ((combine (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst)
          C ρ.poly ch) ch.y - (X ^ C.n - 1) *
        recombine C.n (limbPolys C F ρ.poly))).natDegree ≤ residualBound C F N := by
  refine ⟨extractEnv_isPrimitiveRoot (P := P) hK ms ρ ch.user inst, ?_⟩
  have hI := flatIdentities_natDegree_le_residualBound (P := P) hK ms ρ ch inst hdeg
  have hlimbs : ∀ i : Fin (quotientLimbsC C F),
      (limbPolys C F ρ.poly i).natDegree ≤ N := by
    intro i
    dsimp only [limbPolys]
    exact (repsPoly_natDegree_lt (P := P) hK ρ _).le
  have hn : 0 < C.n := Nat.two_pow_pos C.k
  have hN : 0 < N := lt_of_lt_of_le hn hK.fits
  have hidB : 1 ≤ idBound C := by unfold idBound; omega
  have hL : 1 ≤ C.cs.gates.size + C.cs.lookups.size + C.cs.trashcans.size +
      C.cs.permutation.columns.size + 1 := by omega
  have hΔ : C.n + (quotientLimbsC C F - 1) * (C.n - 1) + N ≤ residualBound C F N := by
    unfold residualBound
    exact residual_delta_arith (maxExprDegC C) N C.n (idBound C)
      (quotientLimbsC C F)
      (C.cs.gates.size + C.cs.lookups.size + C.cs.trashcans.size +
        C.cs.permutation.columns.size + 1) hN hn hidB hL
  exact natDegree_residual_combine_le _ ch.y (limbPolys C F ρ.poly) hI hlimbs hΔ

/-- The residual-degree hypothesis `hdeg` of `xGuard_of_keyOf` follows from `KeyOf` when
    the quotient is committed with `csDegree - 1` limbs (`outerSingleHCommitment = false`,
    the deployed profile including `Features.solidity`). -/
theorem xGuard_of_keyOf_of_outerSingle_false
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (hF : F.outerSingleHCommitment = false) :
    IsPrimitiveRoot (extractEnv (P := P) C τ N ms ρ ch.user inst).ω C.n ∧
      ((combine (flatIdentities (extractEnv (P := P) C τ N ms ρ ch.user inst)
          C ρ.poly ch) ch.y - (X ^ C.n - 1) *
        recombine C.n (limbPolys C F ρ.poly))).natDegree ≤ residualBound C F N := by
  have hdeg : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1) := by
    unfold quotientLimbsC
    simp only [hF, Bool.false_eq_true, ↓reduceIte]
    have h3 : 3 ≤ circDeg C := three_le_circDeg (P := P) hK
    have hsub : circDeg C - 1 + 1 = circDeg C := by omega
    rw [hsub]
    have hpos : 0 < maxExprDegC C + 2 := by omega
    calc circDeg C ≤ circDeg C * (maxExprDegC C + 2) :=
          Nat.le_mul_of_pos_right _ hpos
      _ = (maxExprDegC C + 2) * circDeg C := Nat.mul_comm _ _
  exact xGuard_of_keyOf (P := P) hK ms ρ ch inst hdeg

end Midfall.Security.Assembly
