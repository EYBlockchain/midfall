import MidfallSecurity.Assembly.AbsConverse
import MidfallSecurity.Assembly.SoundCoreAux
import MidfallSecurity.Assembly.Explained
import MidfallSecurity.Assembly.OpeningLength
import MidfallSecurity.Opening.Code.Labels

/-!
# Assembly.AbsConverseFull: the T1 converse from `Abs.Accepts`
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract
open Midfall.Security.Opening
open Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Grouping
open Midfall.Security.Abstract.Formulas
open Midfall.Gen (ProtocolPlan ProofPoint)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## Auxiliary facts about `Option` walks and expression evaluation -/

private theorem mapExceptArray_go_ok_of_forall_exists {α β : Type} {F : α → Except Fault β} :
    ∀ (l : List α) (acc : Array β), (∀ x ∈ l, ∃ y, F x = .ok y) →
      ∃ res, mapExceptArray.go F l acc = .ok res
  | [], acc, _ => ⟨acc, rfl⟩
  | x :: l, acc, h => by
    obtain ⟨y, hy⟩ := h x (by simp)
    obtain ⟨res, hres⟩ := mapExceptArray_go_ok_of_forall_exists l (acc.push y)
      (fun z hz => h z (by simp [hz]))
    unfold mapExceptArray.go
    rw [hy]
    simp only [bind, Except.bind]
    exact ⟨res, hres⟩

private theorem mapExceptArray_ok_of_forall_exists {α β : Type} {F : α → Except Fault β}
    {xs : Array α} (h : ∀ x ∈ xs.toList, ∃ y, F x = .ok y) :
    ∃ ys, mapExceptArray F xs = .ok ys :=
  mapExceptArray_go_ok_of_forall_exists xs.toList #[] h

private theorem option_mapM_mem_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs →
      ∀ a ∈ l, ∃ b, f a = some b
  | [], _, h, a, ha => by simp at ha
  | x :: l, bs, h, a, ha => by
    rw [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some b =>
      rw [hx] at h
      cases hl : l.mapM f with
      | none => simp [hl] at h
      | some bs' =>
        rw [hl] at h
        simp only [bind, Option.bind, pure, Option.some.injEq] at h
        subst h
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨b, hx⟩
        · exact option_mapM_mem_some hl a ha' 

private theorem option_bind_some_exists {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : o.bind f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => simp [Option.bind] at h
  | some a => simp [Option.bind] at h; exact ⟨a, rfl, h⟩

private theorem evalE_some_to_except_ok {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {ae fe ie ch : Array (Fr p)} (hcb : Midfall.Security.Abstract.RowIds.CbShape cb ae fe ie ch)
    {e : Expression (Fr p)} {v : Fr p}
    (h : Formulas.evalE ae fe ie ch e = some v) :
    Expression.evaluate cb e = .ok v := by
  have hto := Midfall.Security.Abstract.RowIds.evaluate_toOption hcb e
  rw [h] at hto
  cases he : Expression.evaluate cb e with
  | ok w =>
      rw [he] at hto
      simp only [Midfall.Security.Abstract.RowIds.toOption_ok, Option.some.injEq] at hto
      rw [hto]
  | error err =>
      rw [he] at hto
      simp at hto

private theorem evalE_some_exists_of_except_ok
    {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {ae fe ie ch : Array (Fr p)} (hcb : Midfall.Security.Abstract.RowIds.CbShape cb ae fe ie ch)
    {e : Expression (Fr p)} {v : Fr p}
    (h : Expression.evaluate cb e = .ok v) :
    ∃ w, Formulas.evalE ae fe ie ch e = some w := by
  have hto := Midfall.Security.Abstract.RowIds.evaluate_toOption hcb e
  rw [h] at hto
  simp only [Midfall.Security.Abstract.RowIds.toOption_ok] at hto
  exact ⟨v, hto.symm⟩

/-! ## Destructing the own identity formulas -/

theorem identitiesOf_parts (δ : Fr p) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p))
    {vals : List (Option Nat × Fr p)}
    (h : Formulas.identitiesOf δ vk F inst ch evals = some vals) :
    ∃ (bf : ℕ) (ie : Array (Fr p)) (gates : List (Option Nat × Fr p))
      (perm : List (Fr p)) (chunked : List (LogupChunkedArgument (Fr p)))
      (lk : List (List (Fr p))) (tr : List (Fr p)),
      vk.cs.blindingFactors = .ok bf ∧
      Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
        (Formulas.splitEvals vk F evals).committed = some ie.toList ∧
      Formulas.gateValues vk.cs
        (Formulas.splitEvals vk F evals).advice.toArray
        (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
        ie ch.user = some gates ∧
      Formulas.permValues vk.cs vk.csDegree (permSets vk)
        (Formulas.splitEvals vk F evals).perm
        (Formulas.splitEvals vk F evals).sigma
        (Formulas.splitEvals vk F evals).advice.toArray
        (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
        ie
        (Formulas.lagrangeOf vk.domain bf ch.x) ch.β ch.γ ch.x δ = some perm ∧
      vk.cs.lookups.toList.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) =
        some chunked ∧
      ((Formulas.splitEvals vk F evals).lookups.zip chunked).mapM
        (fun (ev, arg) => Formulas.lookupValues
          (Formulas.splitEvals vk F evals).advice.toArray
          (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
          ie ch.user
          (Formulas.lagrangeOf vk.domain bf ch.x) ch.θ ch.β arg ev) = some lk ∧
      ((Formulas.splitEvals vk F evals).trash.zip vk.cs.trashcans.toList).mapM
        (fun (te, arg) => Formulas.trashValues
          (Formulas.splitEvals vk F evals).advice.toArray
          (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
          ie ch.user ch.trash arg te) = some tr ∧
      vals = gates ++ (perm ++ lk.flatten ++ tr).map fun x => ((none : Option Nat), x) := by
  unfold Formulas.identitiesOf at h
  dsimp only at h
  cases hb : vk.cs.blindingFactors.toOption with
  | none => simp [hb] at h
  | some bf =>
    rw [hb] at h
    simp only [Option.bind, bind] at h
    cases hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
        (Formulas.splitEvals vk F evals).committed with
    | none => simp [hie] at h
    | some ieL =>
      rw [hie] at h
      simp only [Option.bind, bind] at h
      cases hg : Formulas.gateValues vk.cs
          (Formulas.splitEvals vk F evals).advice.toArray
          (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
          ieL.toArray ch.user with
      | none => simp [hg] at h
      | some gates =>
        rw [hg] at h
        simp only [Option.bind, bind] at h
        cases hp : Formulas.permValues vk.cs vk.csDegree (permSets vk)
            (Formulas.splitEvals vk F evals).perm
            (Formulas.splitEvals vk F evals).sigma
            (Formulas.splitEvals vk F evals).advice.toArray
            (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
            ieL.toArray (Formulas.lagrangeOf vk.domain bf ch.x) ch.β ch.γ ch.x δ with
        | none => simp [hp] at h
        | some perm =>
          rw [hp] at h
          simp only [Option.bind, bind] at h
          cases hch : vk.cs.lookups.toList.mapM
              (fun l => (l.chunkByDegree vk.csDegree).toOption) with
          | none => simp [hch] at h
          | some chunked =>
            rw [hch] at h
            simp only [Option.bind, bind] at h
            cases hlk : ((Formulas.splitEvals vk F evals).lookups.zip chunked).mapM
                (fun (ev, arg) => Formulas.lookupValues
                  (Formulas.splitEvals vk F evals).advice.toArray
                  (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
                  ieL.toArray ch.user
                  (Formulas.lagrangeOf vk.domain bf ch.x) ch.θ ch.β arg ev) with
            | none => simp [hlk] at h
            | some lk =>
              rw [hlk] at h
              simp only [Option.bind, bind] at h
              cases htr : ((Formulas.splitEvals vk F evals).trash.zip
                  vk.cs.trashcans.toList).mapM
                  (fun (te, arg) => Formulas.trashValues
                    (Formulas.splitEvals vk F evals).advice.toArray
                    (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
                    ieL.toArray ch.user ch.trash arg te) with
              | none => simp [htr] at h
              | some tr =>
                rw [htr] at h
                simp only [pure, Option.some.injEq] at h
                have hbf : vk.cs.blindingFactors = .ok bf := by
                  cases hbb : vk.cs.blindingFactors with
                  | error e => rw [hbb] at hb; simp [Except.toOption] at hb
                  | ok b => rw [hbb] at hb; simp [Except.toOption] at hb; rw [hb]
                refine ⟨bf, ieL.toArray, gates, perm, chunked, lk, tr, hbf, ?_, hg, hp,
                  rfl, hlk, htr, ?_⟩
                · simpa using hie
                · simpa using h.symm

private theorem except_mapM_ok_of_forall_exists {α β : Type} {F : α → Except Fault β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ b, F x = .ok b) → ∃ bs, l.mapM F = .ok bs
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
    obtain ⟨b, hb⟩ := h x (by simp)
    obtain ⟨bs, hbs⟩ := except_mapM_ok_of_forall_exists (l := l)
      (fun z hz => h z (by simp [hz]))
    refine ⟨b :: bs, ?_⟩
    rw [List.mapM_cons, hb, hbs]
    rfl

private theorem columnEval_of_columnValue {cs : ConstraintSystem (Fr p)} {ae fe ie : Array (Fr p)}
    {col : Column} {v : Fr p}
    (h : Formulas.columnValue cs ae fe ie col = some v) :
    Permutation.columnEval cs col ae fe ie = .ok v := by
  unfold Formulas.columnValue at h
  unfold Permutation.columnEval
  cases hq : cs.getAnyQueryIndex col Rotation.cur with
  | error e => rw [hq] at h; cases h
  | ok i =>
    rw [hq] at h
    cases hct : col.columnType with
    | advice a =>
      simp only [hct] at h
      simp [bind, Except.bind, Permutation.atIndex, h]
    | fixed =>
      simp only [hct] at h
      simp [bind, Except.bind, Permutation.atIndex, h]
    | «instance» =>
      simp only [hct] at h
      simp [bind, Except.bind, Permutation.atIndex, h]

private theorem permSetsOf_getD_eval {pe : List (Fr p)} (k i : ℕ) (hi : i < k) :
    ((Midfall.Security.Abstract.permSetsOf pe k).toArray.getD i
      ({ permutationProductEval := 0, permutationProductNextEval := 0,
         permutationProductLastEval := none })).permutationProductEval =
      pe.getD (3 * i) 0 := by
  unfold Midfall.Security.Abstract.permSetsOf
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hi, Option.map_some]
  rfl

private theorem permSetsOf_getD_next {pe : List (Fr p)} (k i : ℕ) (hi : i < k) :
    ((Midfall.Security.Abstract.permSetsOf pe k).toArray.getD i
      ({ permutationProductEval := 0, permutationProductNextEval := 0,
         permutationProductLastEval := none })).permutationProductNextEval =
      pe.getD (3 * i + 1) 0 := by
  unfold Midfall.Security.Abstract.permSetsOf
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hi, Option.map_some]
  rfl

private theorem permSetsOf_getD_last {pe : List (Fr p)} (k i : ℕ) (hi : i + 1 < k) :
    ((Midfall.Security.Abstract.permSetsOf pe k).toArray.getD i
      ({ permutationProductEval := 0, permutationProductNextEval := 0,
         permutationProductLastEval := none })).permutationProductLastEval =
      some (pe.getD (3 * i + 2) 0) := by
  have hi' : i < k := by omega
  unfold Midfall.Security.Abstract.permSetsOf
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map,
    List.getElem?_range hi', Option.map_some]
  simp [hi]

private theorem perm_expressions_ok_of_permValues
    (vk : VerifyingKey (Fr p) G₁)
    {sets : Array (Permutation.SetEvaluated (Fr p))}
    {common : Permutation.CommonEvaluated (Fr p)}
    {ae fe ie : Array (Fr p)} {l0 lLast lBlind β γ x δ : Fr p}
    {pe sig ps : List (Fr p)} {k : ℕ}
    (hsetseq : sets = (Midfall.Security.Abstract.permSetsOf pe k).toArray)
    (hcommon : common.permutationEvals.toList = sig)
    (hk : k = permSets vk)
    (hdeg : 0 < vk.csDegree - 2)
    (h : Formulas.permValues vk.cs vk.csDegree k pe sig ae fe ie
      { lLast := lLast, lBlind := lBlind, l0 := l0 } β γ x δ = some ps) :
    ∃ res, Permutation.expressions vk.cs vk.csDegree sets common ae fe ie
      l0 lLast lBlind β γ x δ = .ok res := by
  classical
  unfold Formulas.permValues at h
  by_cases hL : vk.csDegree - 2 = 0
  · simp [hL] at h
  rw [if_neg hL] at h
  simp only [bind, Option.bind] at h
  obtain ⟨products, hp, hfin⟩ := option_bind_some_exists h
  -- the range of the formula's product loop
  let L := vk.csDegree - 2
  let nF := min k (min (Midfall.Security.Abstract.Formulas.permValues.numChunks
      vk.cs.permutation.columns.toList.length L)
    (Midfall.Security.Abstract.Formulas.permValues.numChunks sig.length L))
  -- the chunk of columns of a product loop index
  let chunk : ℕ → List Column := fun c =>
    List.take L (List.drop (c * L) vk.cs.permutation.columns.toList)
  let pchunk : ℕ → List (Fr p) := fun c =>
    List.take L (List.drop (c * L) sig)
  have hLpos : 0 < L := by dsimp only [L]; omega
  have hmem_range : ∀ c, c ∈ List.range nF → c < nF := fun c hc => List.mem_range.mp hc
  -- every column in every chunk of the formula evaluates
  have hcol_some : ∀ c, c < nF → ∀ col ∈ chunk c,
      ∃ v, Formulas.columnValue vk.cs ae fe ie col = some v := by
    intro c hc col hcol
    have hc' : c < k := by
      have hle : nF ≤ k := by
        dsimp only [nF]
        exact min_le_left _ _
      omega
    have hc'' : c ∈ List.range nF := List.mem_range.mpr hc
    obtain ⟨b, hb⟩ := option_mapM_mem_some hp c (List.mem_range.mpr hc)
    have hb' : Option.bind (List.mapM (Formulas.columnValue vk.cs ae fe ie) (List.take L (List.drop (c * L) vk.cs.permutation.columns.toList))) (fun vs => some (((pe.getD (3 * c + 1) 0 * (List.map (fun x => x.1 + β * x.2 + γ) (vs.zip (List.take L (List.drop (c * L) sig)))).prod - pe.getD (3 * c) 0 * (List.map (fun i => vs.getD i 0 + β * x * δ ^ (c * L + i) + γ) (List.range vs.length)).prod) * (1 - (lLast + lBlind))))) = some b := by
      simpa [bind, Option.bind, L] using hb
    obtain ⟨vs, hvs, _⟩ := option_bind_some_exists hb' 
    have hvs' : (chunk c).mapM (Formulas.columnValue vk.cs ae fe ie) = some vs := by
      simpa [chunk, L] using hvs
    have hcol' : col ∈ chunk c := hcol
    obtain ⟨v, hv⟩ := option_mapM_mem_some hvs' col hcol'
    exact ⟨v, hv⟩
  -- choose evaluations of the columns
  let ev : ℕ → Column → Fr p := fun c col =>
    if hc : c < nF then
      if hcmem : col ∈ chunk c then Classical.choose (hcol_some c hc col hcmem) else 0
    else 0
  have hev : ∀ c, c < nF → ∀ col ∈ chunk c,
      Formulas.columnValue vk.cs ae fe ie col = some (ev c col) := by
    intro c hc col hcol
    have hspec := Classical.choose_spec (hcol_some c hc col hcol)
    have : ev c col = Classical.choose (hcol_some c hc col hcol) := by
      simp only [ev, dif_pos hc, dif_pos hcol]
    rw [this]; exact hspec
  -- the middle loop succeeds
  have hmid : ∃ mid, ((sets.toList.drop 1).zip sets.toList).mapM
      (fun x : Permutation.SetEvaluated (Fr p) × Permutation.SetEvaluated (Fr p) =>
        match x.2.permutationProductLastEval with
        | none => (Except.error (Fault.panic "proofs/src/plonk/permutation.rs:225") : Except Fault (Fr p))
        | some prevLast => (Except.ok ((x.1.permutationProductEval - prevLast) * l0) : Except Fault (Fr p))) = .ok mid := by
    apply except_mapM_ok_of_forall_exists
    intro pair hpair
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hpair
    have hjlen : j < (((List.drop 1 sets.toList).zip sets.toList)).length := by simpa using hj
    have hj' : j + 1 < k := by
      rw [hsetseq] at hjlen
      simp [Midfall.Security.Abstract.permSetsOf] at hjlen
      omega
    have hj1len : j + 1 < (Midfall.Security.Abstract.permSetsOf pe k).length := by
      simp [Midfall.Security.Abstract.permSetsOf]; omega
    have hj2 : j < (Midfall.Security.Abstract.permSetsOf pe k).length := by
      simp [Midfall.Security.Abstract.permSetsOf]; omega
    have hget1 : pair.1 = (Midfall.Security.Abstract.permSetsOf pe k)[j + 1]'hj1len := by
      have h1 := congrArg Prod.fst hget
      have h1' : (Midfall.Security.Abstract.permSetsOf pe k)[j + 1]'hj1len = pair.1 := by
        simpa [List.getElem_zip, List.getElem_drop, hsetseq] using h1
      exact h1'.symm
    have hget2 : pair.2 = (Midfall.Security.Abstract.permSetsOf pe k)[j]'hj2 := by
      have h2 := congrArg Prod.snd hget
      have h2' : (Midfall.Security.Abstract.permSetsOf pe k)[j]'hj2 = pair.2 := by
        simpa [List.getElem_zip, hsetseq] using h2
      exact h2'.symm
    have hsome : ∃ e, pair.2.permutationProductLastEval = some e := by
      let d : Permutation.SetEvaluated (Fr p) :=
        { permutationProductEval := 0, permutationProductNextEval := 0,
          permutationProductLastEval := none }
      have hpair2 : pair.2 = (Midfall.Security.Abstract.permSetsOf pe k).toArray.getD j d := by
        rw [hget2]
        simp [d, Array.getD_eq_getD_getElem?, hj2]
      refine ⟨pe.getD (3 * j + 2) 0, ?_⟩
      rw [hpair2]
      exact permSetsOf_getD_last (pe := pe) k j hj' 
    obtain ⟨e, he⟩ := hsome
    refine ⟨(pair.1.permutationProductEval - e) * l0, ?_⟩
    simp only [he]
  obtain ⟨mid, hmid⟩ := hmid
  -- the product loop succeeds
  have hbody : ∀ chunkIndex, chunkIndex < nF →
      ∃ b, (do
        let set ← Permutation.atIndex sets chunkIndex "proofs/src/plonk/permutation.rs:240"
        let cols := Permutation.chunkOf vk.cs.permutation.columns chunkIndex L
        let permEvals := Permutation.chunkOf common.permutationEvals chunkIndex L
        let mut left := set.permutationProductNextEval
        for (col, permEval) in List.zip cols permEvals do
          let eval ← Permutation.columnEval vk.cs col ae fe ie
          left := left * (eval + β * permEval + γ)
        let mut right := set.permutationProductEval
        let mut currentDelta := (β * x) * powVartime δ (chunkIndex * L)
        for col in cols do
          let eval ← Permutation.columnEval vk.cs col ae fe ie (right := true)
          right := right * (eval + currentDelta + γ)
          currentDelta := currentDelta * δ
        pure ((left - right) * (1 - (lLast + lBlind)))) = .ok b := by
    intro c hc
    have hsetmem : c < sets.size := by
      have hle : nF ≤ sets.size := by
        -- nF ≤ k = sets.size
        have hsz : k = sets.size := by
          rw [hsetseq]; simp [Midfall.Security.Abstract.permSetsOf]
        have : nF ≤ k := (min_le_left _ _).trans (le_refl k)
        omega
      omega
    have hat : Permutation.atIndex sets c "proofs/src/plonk/permutation.rs:240" = .ok sets[c] := by
      unfold Permutation.atIndex
      simp [hsetmem]
    have hcols : Permutation.chunkOf vk.cs.permutation.columns c L = chunk c := rfl
    have hpE : Permutation.chunkOf common.permutationEvals c L = pchunk c := by
      unfold Permutation.chunkOf pchunk
      rw [hcommon]
    let cols := chunk c
    let permEvals := pchunk c
    have hcolEval : ∀ col ∈ cols,
        Permutation.columnEval vk.cs col ae fe ie = .ok (ev c col) := fun col hcol =>
      columnEval_of_columnValue (hev c hc col hcol)
    have hcolEvalR : ∀ col ∈ cols,
        Permutation.columnEval vk.cs col ae fe ie (right := true) = .ok (ev c col) := fun col hcol =>
      Midfall.Security.Abstract.RowIds.columnEval_right (hcolEval col hcol)
    have hleft : (forIn (List.zip cols permEvals) (sets[c].permutationProductNextEval)
        fun (x : Column × Fr p) (s : Fr p) => do
          let eval ← Permutation.columnEval vk.cs x.1 ae fe ie
          pure (ForInStep.yield (s * (eval + β * x.2 + γ)))) =
        .ok (sets[c].permutationProductNextEval *
          ((List.zip cols permEvals).map fun x => ev c x.1 + β * x.2 + γ).prod) := by
      refine Midfall.Security.Abstract.RowIds.perm_left
        (f := fun col => Permutation.columnEval vk.cs col ae fe ie)
        (ev := fun col => ev c col) β γ (List.zip cols permEvals) ?_ _ |>.trans ?_
      · intro x hx
        exact hcolEval x.1 (List.of_mem_zip hx).1
      · rfl
    have hright : (forIn cols ((sets[c].permutationProductEval,
        (β * x) * powVartime δ (c * L)))
        fun (col : Column) (s : Fr p × Fr p) => do
          let eval ← Permutation.columnEval vk.cs col ae fe ie (right := true)
          pure (ForInStep.yield (s.1 * (eval + s.2 + γ), s.2 * δ))) =
        .ok (sets[c].permutationProductEval *
          (cols.zipIdx.map fun (y : Column × ℕ) =>
            ev c y.1 + ((β * x) * powVartime δ (c * L)) * δ ^ y.2 + γ).prod,
          ((β * x) * powVartime δ (c * L)) * δ ^ cols.length) := by
      refine Midfall.Security.Abstract.RowIds.perm_right
        (f := fun col => Permutation.columnEval vk.cs col ae fe ie (right := true))
        (ev := fun col => ev c col) γ δ cols ?_ _ _ |>.trans ?_
      · intro col hcol
        exact hcolEvalR col hcol
      · rfl
    let resB : Fr p :=
      ((sets[c].permutationProductNextEval *
          ((List.zip cols permEvals).map fun x => ev c x.1 + β * x.2 + γ).prod) -
        (sets[c].permutationProductEval *
          (cols.zipIdx.map fun (y : Column × ℕ) =>
            ev c y.1 + ((β * x) * powVartime δ (c * L)) * δ ^ y.2 + γ).prod)) *
        (1 - (lLast + lBlind))
    refine ⟨resB, ?_⟩
    rw [hat]
    simp only [bind, Except.bind, pure, Except.pure]
    rw [hcols, hpE]
    -- unfold the two forIn updates
    change (do
      let __s ← forIn (List.zip (chunk c) (pchunk c))
        (sets[c].permutationProductNextEval)
        fun (x : Column × Fr p) (s : Fr p) => do
          let eval ← Permutation.columnEval vk.cs x.1 ae fe ie
          pure (ForInStep.yield (s * (eval + β * x.2 + γ)))
      let __s_1 ← forIn (chunk c)
        ((sets[c].permutationProductEval, (β * x) * powVartime δ (c * L)))
        fun (col : Column) (s : Fr p × Fr p) => do
          let eval ← Permutation.columnEval vk.cs col ae fe ie (right := true)
          pure (ForInStep.yield (s.1 * (eval + s.2 + γ), s.2 * δ))
      pure ((__s - __s_1.1) * (1 - (lLast + lBlind)))) = .ok resB
    rw [hleft]
    rw [hright]
    simp only [bind, Except.bind, pure, Except.pure]
    rfl
  have hprods : ∃ prods, (List.range nF).mapM (fun chunkIndex => do
      let set ← Permutation.atIndex sets chunkIndex "proofs/src/plonk/permutation.rs:240"
      let cols := Permutation.chunkOf vk.cs.permutation.columns chunkIndex L
      let permEvals := Permutation.chunkOf common.permutationEvals chunkIndex L
      let mut left := set.permutationProductNextEval
      for (col, permEval) in List.zip cols permEvals do
        let eval ← Permutation.columnEval vk.cs col ae fe ie
        left := left * (eval + β * permEval + γ)
      let mut right := set.permutationProductEval
      let mut currentDelta := (β * x) * powVartime δ (chunkIndex * L)
      for col in cols do
        let eval ← Permutation.columnEval vk.cs col ae fe ie (right := true)
        right := right * (eval + currentDelta + γ)
        currentDelta := currentDelta * δ
      pure ((left - right) * (1 - (lLast + lBlind)))) = .ok prods := by
    apply except_mapM_ok_of_forall_exists
    intro c hc
    exact hbody c (List.mem_range.mp hc)
  obtain ⟨prods, hprods⟩ := hprods
  -- compare the two loop bounds
  have hn : min sets.size (min (Permutation.numChunksOf vk.cs.permutation.columns.size
        (vk.csDegree - 2)) (Permutation.numChunksOf common.permutationEvals.size
        (vk.csDegree - 2))) = nF := by
    dsimp only [nF, L]
    have hsz : sets.size = k := by
      rw [hsetseq]; simp [Midfall.Security.Abstract.permSetsOf]
    have hcl : common.permutationEvals.size = sig.length := by
      rw [← hcommon]; simp
    have hch : Permutation.numChunksOf vk.cs.permutation.columns.size (vk.csDegree - 2) = k := by
      rw [hk]; rfl
    have hcolchunks : Midfall.Security.Abstract.Formulas.permValues.numChunks
        vk.cs.permutation.columns.toList.length (vk.csDegree - 2) = k := by
      rw [show vk.cs.permutation.columns.toList.length =
        vk.cs.permutation.columns.size by simp]
      rw [← hch]
      rfl
    rw [hsz, hcl, hch, hcolchunks]
    rfl
  let resT : List (Fr p) :=
    (match sets[0]? with
      | some s => [l0 * (1 - s.permutationProductEval)]
      | none => []) ++
    (match sets.toList.reverse.head? with
      | some s =>
        [(s.permutationProductEval * s.permutationProductEval - s.permutationProductEval) * lLast]
      | none => []) ++
    mid ++ prods
  refine ⟨resT.toArray, ?_⟩
  unfold Permutation.expressions
  rw [if_pos (by omega : vk.csDegree - 2 > 0)]
  dsimp only
  rw [hn]
  have hprods' := hprods
  simp only [bind, Except.bind, pure, Except.pure] at hprods'
  dsimp only [L] at hprods'
  simp only [bind, Except.bind]
  split
  · rename_i err herr
    have h := hmid.symm.trans herr
    cases h
  · rename_i v hv
    have h := hmid.symm.trans hv
    cases h
    split
    · rename_i err2 herr2
      have h2 := hprods'.symm.trans herr2
      cases h2
    · rename_i v2 hv2
      have h2 := hprods'.symm.trans hv2
      cases h2
      rfl

private theorem foldlM_except_ok_of_step_exists {α β : Type} {F : β → α → Except Fault β} :
    ∀ {l : List α} {init : β}, (∀ pre x, x ∈ l → ∃ b, F pre x = .ok b) →
      ∃ res, l.foldlM F init = .ok res
  | [], init, _ => ⟨init, rfl⟩
  | x :: l, init, h => by
    obtain ⟨b, hb⟩ := h init x (by simp)
    obtain ⟨res, hres⟩ := foldlM_except_ok_of_step_exists (l := l) (init := b)
      (fun pre y hy => h pre y (by simp [hy]))
    refine ⟨res, ?_⟩
    rw [List.foldlM_cons, hb]
    simp only [bind, Except.bind]
    exact hres

private theorem gateFold_ok_of_gateValues (cs : ConstraintSystem (Fr p))
    (ae fe ie ch : Array (Fr p)) {gates : List (Option Nat × Fr p)}
    (h : Formulas.gateValues cs ae fe ie ch = some gates) :
    ∃ res, Midfall.Security.Abstract.RowIds.gateFold
      (Expression.verifierCallbacks ae fe ie ch) cs.gates = .ok res := by
  unfold Formulas.gateValues at h
  have hgs : ∃ gs, cs.gates.toList.mapM (fun g : Gate (Fr p) =>
      (g.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map fun es =>
        es.map (Formulas.gateTag g, ·)) = some gs := by
    cases hm : cs.gates.toList.mapM (fun g : Gate (Fr p) =>
        (g.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map fun es =>
          es.map (Formulas.gateTag g, ·)) with
    | none => simp [hm] at h
    | some gs => exact ⟨gs, rfl⟩
  obtain ⟨gs, hgs⟩ := hgs
  have hpoly : ∀ g ∈ cs.gates.toList, ∃ bs, g.polys.toList.mapM
      (Formulas.evalE ae fe ie ch) = some bs := by
    intro g hg
    obtain ⟨b, hb⟩ := option_mapM_mem_some hgs g hg
    cases hp : g.polys.toList.mapM (Formulas.evalE ae fe ie ch) with
    | none => simp [hp] at hb
    | some bs => exact ⟨bs, rfl⟩
  have hstep : ∀ g ∈ cs.gates.toList, ∀ acc, ∃ b,
      (do
        let es ← mapExceptArray (fun poly =>
          Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly) g.polynomials
        let sels := g.queriedSelectors.toList.filter (fun s : Selector => s.isSimple)
        let simples := sels.map (fun s : Selector => s.index)
        let selIdx := match simples with | x :: _ => some x | [] => none
        pure (acc ++ (es.map fun e => (selIdx, e)))) = .ok b := by
    intro g hg acc
    obtain ⟨bs, hbs⟩ := hpoly g hg
    have heval : ∀ poly ∈ g.polys.toList,
        ∃ y, Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly = .ok y := by
      intro poly hp
      obtain ⟨v, hv⟩ := option_mapM_mem_some hbs poly hp
      exact ⟨v, evalE_some_to_except_ok
        (Midfall.Security.Abstract.RowIds.shape_verifier ae fe ie ch) hv⟩
    obtain ⟨es, hes⟩ := mapExceptArray_ok_of_forall_exists
      (F := fun poly => Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly)
      (xs := g.polys) (fun poly hpoly => heval poly hpoly)
    let sels := g.queriedSelectors.toList.filter (fun s : Selector => s.isSimple)
    let simples := sels.map (fun s : Selector => s.index)
    let selIdx := match simples with | x :: _ => some x | [] => none
    refine ⟨acc ++ (es.map fun e => (selIdx, e)), ?_⟩
    simp only [Gate.polynomials, bind, Except.bind, hes, pure, Except.pure]
    rfl
  unfold Midfall.Security.Abstract.RowIds.gateFold
  apply foldlM_except_ok_of_step_exists
  intro pre g hg
  exact hstep g hg pre

private theorem trash_expressions_ok_of_trashValues
    (ae fe ie ch : Array (Fr p)) (r : Fr p) (arg : TrashArgument (Fr p))
    (ev : Trash.Eval (Fr p)) {v : Fr p}
    (h : Formulas.trashValues ae fe ie ch r arg ev.trashEval = some v) :
    ∃ res, Trash.expressions ev arg r ae fe ie ch = .ok res := by
  unfold Formulas.trashValues at h
  cases hc : Formulas.compress ae fe ie ch r arg.constraintExpressions.toList with
  | none => simp [hc] at h
  | some comp =>
    cases hq : Formulas.evalE ae fe ie ch arg.selector with
    | none => simp [hc, hq] at h
    | some q =>
      unfold Formulas.compress at hc
      cases hm : arg.constraintExpressions.toList.mapM
          (Formulas.evalE ae fe ie ch) with
      | none => simp [hm] at hc
      | some vs =>
        have heval : ∀ e ∈ arg.constraintExpressions.toList,
            ∃ val, Expression.evaluate (Trash.evalCallbacks ae fe ie ch) e = .ok val := by
          intro e he
          obtain ⟨val, hv⟩ := option_mapM_mem_some hm e he
          exact ⟨val, evalE_some_to_except_ok
            (Midfall.Security.Abstract.RowIds.shape_trash ae fe ie ch) hv⟩
        have hsel : ∃ val, Expression.evaluate (Trash.evalCallbacks ae fe ie ch)
            arg.selector = .ok val :=
          ⟨q, evalE_some_to_except_ok
            (Midfall.Security.Abstract.RowIds.shape_trash ae fe ie ch) hq⟩
        have hfold : ∃ res, arg.constraintExpressions.toList.foldlM
            (init := (0 : Fr p)) (fun acc e => do
              let val ← Expression.evaluate (Trash.evalCallbacks ae fe ie ch) e
              pure (acc * r + val)) = .ok res := by
          apply foldlM_except_ok_of_step_exists
          intro pre e he
          obtain ⟨val, hval⟩ := heval e he
          refine ⟨pre * r + val, ?_⟩
          simp only [bind, Except.bind, hval, pure, Except.pure]
        obtain ⟨compRes, hcomp⟩ := hfold
        obtain ⟨qRes, hqRes⟩ := hsel
        unfold Trash.expressions
        refine ⟨#[compRes - (1 - qRes) * ev.trashEval], ?_⟩
        simp only [bind, Except.bind, hqRes]
        split
        · rename_i err herr
          have h := hcomp.symm.trans herr
          cases h
        · rename_i v hv
          have h := hcomp.symm.trans hv
          cases h
          simp only [pure, Except.pure]


private theorem option_mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs →
      bs.length = l.length ∧ ∀ i : ℕ, bs[i]? = (l[i]? >>= f)
  | [], bs, h => by
    rw [List.mapM_nil] at h
    cases h
    refine ⟨rfl, fun i => ?_⟩
    cases i <;> rfl
  | a :: l, bs, h => by
    rw [List.mapM_cons] at h
    cases ha : f a with
    | none => simp [ha] at h
    | some b =>
      rw [ha] at h
      simp only [bind, Option.bind] at h
      cases hl : l.mapM f with
      | none => simp [hl] at h
      | some bs' =>
        rw [hl] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := option_mapM_getElem? (f := f) hl
        refine ⟨by simp [hlen], fun i => ?_⟩
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.bind_some]
          exact ha.symm
        | succ i => simpa using hget i

private theorem option_mapM_getElem_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {bs : List β}, l.mapM f = some bs →
      ∀ i (hi : i < l.length), ∃ b, f l[i] = some b ∧ bs[i]? = some b := by
  intro l bs h i hi
  obtain ⟨hlen, hget⟩ := option_mapM_getElem? h
  have hibs : i < bs.length := by rw [hlen]; exact hi
  have hgi := hget i
  rw [List.getElem?_eq_getElem hi] at hgi
  change bs[i]? = f l[i] at hgi
  cases hf : f l[i] with
  | none =>
    rw [hf] at hgi
    have hsome := List.getElem?_eq_getElem hibs
    rw [hgi] at hsome
    cases hsome
  | some b => exact ⟨b, rfl, by rw [hgi, hf]⟩

private theorem mapM_evalE_each {ae fe ie ch : Array (Fr p)} {θ : Fr p}
    {es : List (Expression (Fr p))} {t : Fr p}
    (h : Formulas.compress ae fe ie ch θ es = some t) :
    ∀ e ∈ es, ∃ v, Formulas.evalE ae fe ie ch e = some v := by
  unfold Formulas.compress at h
  cases hm : es.mapM (Formulas.evalE ae fe ie ch) with
  | none => simp [hm] at h
  | some vs =>
    simp only [hm, Option.map_some, Option.some.injEq] at h
    intro e he
    exact option_mapM_mem_some hm e he

private theorem lookupDenominators_each_evalE {ae fe ie ch : Array (Fr p)} {θ β : Fr p}
    (arg : LogupChunkedArgument (Fr p)) {hs : List (Fr p)} {fss : List (List (Fr p))}
    (h : Formulas.lookupDenominators ae fe ie ch θ β arg hs = some fss) :
    ∀ q ∈ arg.inputExpressionChunks.toList.zip hs,
      ∀ input ∈ q.1.toList, ∀ e ∈ input.toList,
        ∃ v, Formulas.evalE ae fe ie ch e = some v := by
  unfold Formulas.lookupDenominators at h
  have hmap : ((arg.inputExpressionChunks.toList.zip hs).map (·.1)).mapM
      (fun chunk => chunk.toList.mapM fun input =>
        (Formulas.compress ae fe ie ch θ input.toList).map (· + β)) = some fss := h
  intro q hq input hinput e he
  have hqchunk : q.1 ∈ (arg.inputExpressionChunks.toList.zip hs).map (·.1) :=
    List.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨bs, hbs⟩ := option_mapM_mem_some hmap q.1 hqchunk
  have hinputmem : input ∈ q.1.toList := hinput
  obtain ⟨b, hb⟩ := option_mapM_mem_some hbs input hinputmem
  cases hc : Formulas.compress ae fe ie ch θ input.toList with
  | none => simp [hc] at hb
  | some c => exact mapM_evalE_each hc e he

private theorem lookupValues_parts {ae fe ie ch : Array (Fr p)} {tri : LagrangeTriple (Fr p)}
    {θ β : Fr p} (arg : LogupChunkedArgument (Fr p)) (ev : Fr p × List (Fr p) × Fr p × Fr p)
    {vals : List (Fr p)}
    (h : Formulas.lookupValues ae fe ie ch tri θ β arg ev = some vals) :
    ∃ (t s : Fr p) (fss : List (List (Fr p))),
      Formulas.compress ae fe ie ch θ arg.tableExpressions.toList = some t ∧
      Formulas.evalE ae fe ie ch arg.selector = some s ∧
      Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 = some fss := by
  obtain ⟨m, hs, zx, zωx⟩ := ev
  unfold Formulas.lookupValues at h
  dsimp only at h
  obtain ⟨t, ht, h⟩ := option_bind_some_exists h
  obtain ⟨s, hsel, h⟩ := option_bind_some_exists h
  obtain ⟨fss, hden, h⟩ := option_bind_some_exists h
  exact ⟨t, s, fss, ht, hsel, hden⟩

/-- From a successful `Formulas.lookupValues` and nonzero denominators, the Reference's lookup
    expressions succeed. -/
private theorem lookup_expressions_ok_of_lookupValues
    (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p)) (θ β : Fr p)
    (arg : LogupChunkedArgument (Fr p)) (ev : Fr p × List (Fr p) × Fr p × Fr p)
    {vals : List (Fr p)} {fss : List (List (Fr p))}
    (h : Formulas.lookupValues ae fe ie ch tri θ β arg ev = some vals)
    (hden : Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 = some fss)
    (hnz : ∀ d ∈ fss.flatten, d ≠ 0) :
    ∃ es : Array (Fr p),
      Logup.expressions
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))
        tri.l0 tri.lLast tri.lBlind θ β arg ae fe ie ch = .ok es := by
  obtain ⟨t, s, fss', ht, hsel, hden'⟩ := lookupValues_parts arg ev h
  have hfss : fss' = fss := Option.some.inj (hden'.symm.trans hden)
  have hnz' : ∀ d ∈ fss'.flatten, d ≠ 0 := by rw [hfss]; exact hnz
  let a : Midfall.Proofs.Algebra.Stages.IdIn (Fr p) :=
    { advice := ae, fixed := fe, inst := ie, chal := ch,
      sigma := #[], sets := #[], lookups := #[], trash := #[],
      theta := θ, beta := β, gamma := 0, tau := 0, x := 0,
      l0 := tri.l0, lLast := tri.lLast, lBlind := tri.lBlind }
  let evL : Logup.Evals (Fr p) := ⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩
  let l' : LogupChunkedArgument (Fr p) :=
    Midfall.Security.Abstract.RowIds.lookupArgTrim arg evL.helperEvals.toList
  have hhelper : evL.helperEvals.toList = ev.2.1 := by simp [evL]
  have hzipL : l'.inputExpressionChunks.toList =
      (arg.inputExpressionChunks.toList.zip evL.helperEvals.toList).map Prod.fst := by
    simp [l', Midfall.Security.Abstract.RowIds.lookupArgTrim]
  have hdenL : Formulas.lookupDenominators ae fe ie ch θ β l' ev.2.1 = some fss' := by
    rw [← hhelper]
    rw [Midfall.Security.Abstract.RowIds.lookupDenominators_trim ae fe ie ch θ β arg ev.2.1]
    exact hden'
  have heval : ∀ e : Expression (Fr p),
      (e = l'.selector ∨ e ∈ l'.tableExpressions ∨
        ∃ p ∈ l'.inputExpressionChunks.toList.zip evL.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      ∃ v, Formulas.evalE ae fe ie ch e = some v := by
    intro e he
    rcases he with rfl | htab | ⟨p, hp, es, hes, hes'⟩
    · exact ⟨s, hsel⟩
    · exact mapM_evalE_each ht e (Array.mem_toList_iff.mpr htab)
    · have hp' : p ∈ arg.inputExpressionChunks.toList.zip ev.2.1 := by
        have hpz : p ∈ l'.inputExpressionChunks.toList.zip evL.helperEvals.toList := hp
        rw [hhelper] at hpz
        rw [← Midfall.Security.Abstract.RowIds.zip_chunks_trim arg evL.helperEvals.toList]
        exact hpz
      have hes2 : es ∈ p.1.toList := Array.mem_toList_iff.mpr hes
      have hes3 : e ∈ es.toList := Array.mem_toList_iff.mpr hes'
      exact lookupDenominators_each_evalE arg hden p hp' es hes2 e hes3
  have hv : ∀ e : Expression (Fr p),
      (e = l'.selector ∨ e ∈ l'.tableExpressions ∨
        ∃ c ∈ l'.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (Midfall.Proofs.Algebra.Stages.exprT a e) := by
    intro e he
    have he' : e = l'.selector ∨ e ∈ l'.tableExpressions ∨
        ∃ p ∈ l'.inputExpressionChunks.toList.zip evL.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es := by
      rcases he with h0 | h0 | ⟨c, hc, es, hes, hes'⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h0)
      · right; right
        have hcL : c ∈ l'.inputExpressionChunks.toList := Array.mem_toList_iff.mpr hc
        rw [hzipL] at hcL
        obtain ⟨q, hq, hqeq⟩ := List.mem_map.mp hcL
        have hq_l' : q ∈ l'.inputExpressionChunks.toList.zip evL.helperEvals.toList := by
          rw [Midfall.Security.Abstract.RowIds.zip_chunks_trim arg evL.helperEvals.toList]
          exact hq
        have hpair : (c, q.2) = q := Prod.ext hqeq.symm rfl
        have hqzip : (c, q.2) ∈ l'.inputExpressionChunks.toList.zip evL.helperEvals.toList := by
          rw [hpair]
          exact hq_l'
        exact ⟨(c, q.2), hqzip, es, by simpa using hes, hes'⟩
    obtain ⟨v, hvE⟩ := heval e he'
    have h1 : Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok v :=
      evalE_some_to_except_ok (Midfall.Security.Abstract.RowIds.shape_logup ae fe ie ch) hvE
    have htr := Midfall.Security.Abstract.RowIds.exprT_eq_of_logup_ok a h1
    rw [htr]
    exact h1
  obtain ⟨esZ, hesZ, -⟩ :=
    Midfall.Proofs.Algebra.Stages.lookup_zeroSafe (a := a) (ev := evL) (l := l') hv
  have hvZip : ∀ e : Expression (Fr p),
      (e = l'.selector ∨ e ∈ l'.tableExpressions ∨
        ∃ p ∈ l'.inputExpressionChunks.toList.zip evL.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (Midfall.Proofs.Algebra.Stages.exprT a e) := by
    intro e he
    apply hv e
    rcases he with h0 | h0 | ⟨p, hp, es, hes, hes'⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h0)
    · have hmemL : p.1 ∈ l'.inputExpressionChunks.toList := (List.of_mem_zip hp).1
      have hmem : p.1 ∈ l'.inputExpressionChunks := Array.mem_toList_iff.mp hmemL
      exact Or.inr (Or.inr ⟨p.1, hmem, es, hes, hes'⟩)
  have hnotzero : ¬ Midfall.Proofs.Algebra.Stages.ZeroDen a evL l' := by
    intro hz
    obtain ⟨c, hc, hzero⟩ := hz
    have hdt := Midfall.Security.Abstract.RowIds.lookupDenominators_eq_densT a l' evL hvZip
    have hdenL' : Formulas.lookupDenominators a.advice a.fixed a.inst a.chal a.theta a.beta l'
        evL.helperEvals.toList = some fss' := by
      simpa [a, hhelper] using hdenL
    rw [hdenL'] at hdt
    have heq := Option.some.inj hdt
    have hmem : 0 ∈ fss'.flatten := by
      rw [heq]
      exact List.mem_flatten.mpr ⟨Midfall.Proofs.Algebra.Stages.densT a c.1,
        List.mem_map.mpr ⟨c, hc, rfl⟩, hzero⟩
    exact hnz' 0 hmem rfl
  have hcases := Midfall.Proofs.ZeroSafe.lookupExpressionsVia_cases evL tri.l0 tri.lLast
    tri.lBlind θ β l' ae fe ie ch
  have hEqExpr : Midfall.Reference.lookupExpressionsVia Midfall.Reference.rustPartials evL
      tri.l0 tri.lLast tri.lBlind θ β l' ae fe ie ch =
      Logup.expressions evL tri.l0 tri.lLast tri.lBlind θ β l' ae fe ie ch := rfl
  rcases hcases with heq | hpanic
  · have hrust : Logup.expressions evL tri.l0 tri.lLast tri.lBlind θ β l' ae fe ie ch = .ok esZ := by
      rw [← hEqExpr]
      exact heq.trans hesZ
    have htrim := Midfall.Security.Abstract.RowIds.logup_expressions_trim evL tri.l0 tri.lLast
      tri.lBlind θ β arg ae fe ie ch
    have hfin : Logup.expressions evL tri.l0 tri.lLast tri.lBlind θ β arg ae fe ie ch = .ok esZ := by
      rw [← htrim]
      exact hrust
    exact ⟨esZ, hfin⟩
  · have hpanicL : Midfall.Reference.lookupExpressionsVia Midfall.Reference.rustPartials evL
        tri.l0 tri.lLast tri.lBlind θ β l' ae fe ie ch =
        .error (.panic Midfall.Proofs.Algebra.Stages.lookupInvertSite) := hpanic
    have hlr := Midfall.Proofs.Algebra.Stages.lookup_run (a := a) (ev := evL) (l := l') hv
    rw [← Midfall.Proofs.ZeroSafe.lookupExpressionsVia_rust] at hlr
    rw [hpanicL] at hlr
    exact absurd hlr.2 hnotzero


theorem denominatorsOf_parts (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p)) {ds : List (Fr p)}
    (h : Formulas.denominatorsOf vk F inst ch evals = some ds) :
    ∃ (ie : Array (Fr p)) (chunked : List (LogupChunkedArgument (Fr p)))
      (dss : List (List (List (Fr p)))),
      Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
        (Formulas.splitEvals vk F evals).committed = some ie.toList ∧
      vk.cs.lookups.toList.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) =
        some chunked ∧
      (((Formulas.splitEvals vk F evals).lookups.zip chunked).mapM
        (fun (ev, arg) => Formulas.lookupDenominators
          (Formulas.splitEvals vk F evals).advice.toArray
          (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
          ie ch.user ch.θ ch.β arg ev.2.1)) = some dss ∧
      ds = dss.flatten.flatten := by
  unfold Formulas.denominatorsOf at h
  dsimp only at h
  cases hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
      (Formulas.splitEvals vk F evals).committed with
  | none => simp [hie] at h
  | some ieL =>
    rw [hie] at h
    simp only [Option.bind, bind] at h
    cases hch : vk.cs.lookups.toList.mapM
        (fun l => (l.chunkByDegree vk.csDegree).toOption) with
    | none => simp [hch] at h
    | some chunked =>
      rw [hch] at h
      simp only [Option.bind, bind] at h
      cases hds : ((Formulas.splitEvals vk F evals).lookups.zip chunked).mapM
          (fun (ev, arg) => Formulas.lookupDenominators
            (Formulas.splitEvals vk F evals).advice.toArray
            (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray
            ieL.toArray ch.user ch.θ ch.β arg ev.2.1) with
      | none => simp [hds] at h
      | some dss =>
        rw [hds] at h
        simp only [pure, Option.some.injEq] at h
        refine ⟨ieL.toArray, chunked, dss, ?_, ?_, ?_, ?_⟩
        · simpa using hie
        · simp [hch]
        · simpa using hds
        · simpa using h.symm

private theorem except_ok_of_toOption {ε α : Type} {x : Except ε α} {a : α}
    (h : x.toOption = some a) : x = .ok a := by
  cases x with
  | error e => simp [Except.toOption] at h
  | ok b => simp only [Except.toOption, Option.some.injEq] at h; rw [h]

private theorem mapExceptArray_go_toOption {α β : Type} {f : α → Except Fault β} :
    ∀ (l : List α) (acc : Array β) (bs : List β),
      l.mapM (fun a => (f a).toOption) = some bs →
      ∃ As, mapExceptArray.go f l acc = .ok As ∧ As.toList = acc.toList ++ bs
  | [], acc, bs, h => by
    rw [List.mapM_nil] at h
    have hbs : bs = [] := by simpa using h.symm
    subst hbs
    exact ⟨acc, rfl, by simp⟩
  | a :: l, acc, bs, h => by
    rw [List.mapM_cons] at h
    cases hfa : (f a).toOption with
    | none => simp [hfa] at h
    | some b =>
      rw [hfa] at h
      simp only [bind, Option.bind] at h
      cases hl : l.mapM (fun a => (f a).toOption) with
      | none => simp [hl] at h
      | some bs' =>
        rw [hl] at h
        simp only [pure, Option.some.injEq] at h
        subst h
        obtain ⟨As, hAs, hAsL⟩ := mapExceptArray_go_toOption l (acc.push b) bs' hl
        refine ⟨As, ?_, ?_⟩
        · unfold mapExceptArray.go
          rw [except_ok_of_toOption hfa]
          simp only [bind, Except.bind]
          exact hAs
        · rw [hAsL]
          simp

private theorem mapExceptArray_of_toOption {α β : Type} {f : α → Except Fault β}
    {l : List α} {bs : List β}
    (h : l.mapM (fun a => (f a).toOption) = some bs) :
    ∃ As, mapExceptArray f l.toArray = .ok As ∧ As.toList = bs := by
  obtain ⟨As, hAs, hL⟩ := mapExceptArray_go_toOption l #[] bs h
  refine ⟨As, ?_, ?_⟩
  · unfold mapExceptArray
    rwa [List.toList_toArray]
  · simpa using hL

private theorem fixedEvalsOf_array_eq {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {evals : List (Fr p)} {fx : Array (Fr p)}
    (h : fx.toList = Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead) :
    fx = (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray := by
  apply Array.toList_inj.mp
  simpa using h

private theorem advice_array_eq {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {evals : List (Fr p)} {ae : Array (Fr p)}
    (h : ae.toList = (Formulas.splitEvals vk F evals).advice) :
    ae = (Formulas.splitEvals vk F evals).advice.toArray := by
  apply Array.toList_inj.mp
  simpa using h


private theorem partiallyEvaluateIdentities_ok_of_identitiesOf
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ch : Challenges (Fr p)) (evals : List (Fr p)) (hk : KeyShape vk F)
    (fx ie ae : Array (Fr p))
    (pe : Array (Permutation.SetEvaluated (Fr p)))
    (le : Array (Logup.Evals (Fr p))) (te : Array (Trash.Eval (Fr p)))
    (pc : Permutation.CommonEvaluated (Fr p))
    (hfx : fx.toList = Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead)
    (hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
      (Formulas.splitEvals vk F evals).committed = some ie.toList)
    (hae : ae.toList = (Formulas.splitEvals vk F evals).advice)
    (hpc : pc.permutationEvals.toList = (Formulas.splitEvals vk F evals).sigma)
    (hpe : pe.toList = permSetsOf (Formulas.splitEvals vk F evals).perm (permSets vk))
    (hle : le.toList = (Formulas.splitEvals vk F evals).lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p)))
    (hte : te.toList = (Formulas.splitEvals vk F evals).trash.map fun t =>
      (⟨t⟩ : Trash.Eval (Fr p)))
    {idsList : List (Option Nat × Fr p)}
    (hids : Formulas.identitiesOf E.delta vk F inst ch evals = some idsList)
    (hden : ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds ∧ ∀ d ∈ ds, d ≠ 0) :
    ∃ ids, partiallyEvaluateIdentities E.delta vk fx #[ie] #[ae] #[pe] #[le] #[te] pc
        ch.x (ch.x ^ vk.n) ch.β ch.γ ch.θ ch.trash ch.user = .ok ids := by
  classical
  let e : Formulas.EvalParts (Fr p) := Formulas.splitEvals vk F evals
  let fxArr : Array (Fr p) := (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray
  let aeArr : Array (Fr p) := e.advice.toArray
  have hfxEq : fx = fxArr := fixedEvalsOf_array_eq hfx
  have haeEq : ae = aeArr := advice_array_eq hae
  obtain ⟨ds, hds_den, hnz⟩ := hden
  obtain ⟨bf, ie1, gates, perm, chunked1, lk, tr, hbf, hie1, hg, hp, hch1, hlk, htr, hvals⟩ :=
    identitiesOf_parts E.delta vk F inst ch evals hids
  obtain ⟨ie2, chunked2, dss, hie2, hch2, hds2, hds_eq⟩ :=
    denominatorsOf_parts vk F inst ch evals hds_den
  have hieEq : ie1 = ie := Array.toList_inj.mp (Option.some.inj (hie1.symm.trans hie))
  have hie12 : ie1 = ie2 := Array.toList_inj.mp (Option.some.inj (hie1.symm.trans hie2))
  have hchEq : chunked1 = chunked2 := Option.some.inj (hch1.symm.trans hch2)
  have hie2' : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x e.committed =
      some ie1.toList := by
    have h := hie2
    rw [← hie12] at h
    simpa [e] using h
  have hch2' : vk.cs.lookups.toList.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) =
      some chunked1 := by
    have h := hch2
    rw [← hchEq] at h
    simpa [e] using h
  have hds2' : ((e.lookups.zip chunked1).mapM
      (fun (ev, arg) => Formulas.lookupDenominators
        e.advice.toArray
        (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray
        ie1 ch.user ch.θ ch.β arg ev.2.1)) = some dss := by
    have h := hds2
    rw [← hchEq, ← hie12] at h
    simpa [e] using h
  have hnz' : ∀ d ∈ dss.flatten.flatten, d ≠ 0 := by
    have h := hnz
    rw [hds_eq] at h
    exact h
  rw [hfxEq, haeEq, ← hieEq]
  have hltri : lagrangeTriple vk ch.x (ch.x ^ vk.n) =
      .ok (Formulas.lagrangeOf vk.domain bf ch.x) := lagrangeTriple_eq vk ch.x bf hbf
  obtain ⟨gs, hgs⟩ := gateFold_ok_of_gateValues vk.cs aeArr fxArr ie1 ch.user hg
  have hsetseq : pe = (permSetsOf e.perm (permSets vk)).toArray := by
    apply Array.toList_inj.mp
    simpa [e] using hpe
  have hdeg : 0 < vk.csDegree - 2 := by
    have h := hk.trace.degree
    omega
  obtain ⟨ps, hps⟩ := perm_expressions_ok_of_permValues (G₁ := G₁) (vk := vk)
    (sets := pe) (common := pc) (ae := aeArr) (fe := fxArr) (ie := ie1)
    (l0 := (Formulas.lagrangeOf vk.domain bf ch.x).l0)
    (lLast := (Formulas.lagrangeOf vk.domain bf ch.x).lLast)
    (lBlind := (Formulas.lagrangeOf vk.domain bf ch.x).lBlind)
    (β := ch.β) (γ := ch.γ) (x := ch.x) (δ := E.delta)
    (pe := e.perm) (sig := e.sigma)
    (k := permSets vk) hsetseq (by simpa [e] using hpc) rfl hdeg hp
  obtain ⟨As, hAs, hAsL⟩ := mapExceptArray_of_toOption hch1
  let basePairs : List ((Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p)) :=
    e.lookups.zip chunked1
  let renameEv : (Fr p × List (Fr p) × Fr p × Fr p) → Logup.Evals (Fr p) := fun ev =>
    ⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩
  have hzipLe : le.toList.zip As.toList = basePairs.map (Prod.map renameEv id) := by
    rw [hAsL]
    simp only [basePairs]
    rw [hle]
    exact (List.zip_map_left (f := renameEv) (l₁ := e.lookups) (l₂ := chunked1)).trans
      (by rfl)
  have hstepL : ∀ (pre : Array (Option Nat × Fr p))
      (pair : Logup.Evals (Fr p) × LogupChunkedArgument (Fr p)),
      pair ∈ le.toList.zip As.toList →
      ∃ b, (do
        let es ← Logup.expressions pair.1
          (Formulas.lagrangeOf vk.domain bf ch.x).l0
          (Formulas.lagrangeOf vk.domain bf ch.x).lLast
          (Formulas.lagrangeOf vk.domain bf ch.x).lBlind
          ch.θ ch.β pair.2 aeArr fxArr ie1 ch.user
        pure (pre ++ (es.map fun e => ((none : Option Nat), e)))) = .ok b := by
    intro pre pair hp
    rw [hzipLe] at hp
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hp
    obtain ⟨ev, arg⟩ := q
    simp only [Prod.map, id_eq] at hqEq
    cases hqEq
    obtain ⟨i, hi, hqget⟩ := List.mem_iff_getElem.mp hq
    obtain ⟨vals, hval, -⟩ := option_mapM_getElem_some hlk i hi
    rw [hqget] at hval
    obtain ⟨fss, hdenPair, hdss_i⟩ := option_mapM_getElem_some hds2' i hi
    rw [hqget] at hdenPair
    have hgt := List.getElem?_eq_some_iff.mp hdss_i
    obtain ⟨hiD, hDget⟩ := hgt
    have hmemD : fss ∈ dss := by
      have hget : dss[i]'hiD = fss := by
        simpa using hDget
      exact hget ▸ List.getElem_mem hiD
    have hnzf : ∀ d ∈ fss.flatten, d ≠ 0 := by
      intro d hd
      apply hnz'
      obtain ⟨c, hcMem, hdc⟩ := List.mem_flatten.mp hd
      have hcFlat : c ∈ dss.flatten := List.mem_flatten.mpr ⟨fss, hmemD, hcMem⟩
      exact List.mem_flatten.mpr ⟨c, hcFlat, hdc⟩
    obtain ⟨es, hes⟩ := lookup_expressions_ok_of_lookupValues aeArr fxArr ie1 ch.user
      (Formulas.lagrangeOf vk.domain bf ch.x) ch.θ ch.β
      arg (ev.1, ev.2.1, ev.2.2.1, ev.2.2.2) hval hdenPair hnzf
    have hes' : Logup.expressions (renameEv ev)
        (Formulas.lagrangeOf vk.domain bf ch.x).l0
        (Formulas.lagrangeOf vk.domain bf ch.x).lLast
        (Formulas.lagrangeOf vk.domain bf ch.x).lBlind
        ch.θ ch.β arg aeArr fxArr ie1 ch.user = .ok es := by
      simpa [renameEv] using hes
    refine ⟨pre ++ (es.map fun e => ((none : Option Nat), e)), ?_⟩
    simp only [bind, Except.bind, hes', pure, Except.pure]
  obtain ⟨ls, hls⟩ := foldlM_except_ok_of_step_exists (l := le.toList.zip As.toList)
    (init := (#[] : Array (Option Nat × Fr p)))
    (fun pre pair hmem => hstepL pre pair hmem)
  have hls' := hls
  simp only [bind, Except.bind] at hls' 
  let trashPairs : List (Fr p × TrashArgument (Fr p)) :=
    e.trash.zip vk.cs.trashcans.toList
  have hzipTe : te.toList.zip vk.cs.trashcans.toList =
      trashPairs.map (Prod.map (fun t => (⟨t⟩ : Trash.Eval (Fr p))) id) := by
    rw [hte]
    simp only [trashPairs]
    exact (List.zip_map_left (f := fun t : Fr p => (⟨t⟩ : Trash.Eval (Fr p)))
      (l₁ := e.trash) (l₂ := vk.cs.trashcans.toList)) |>.trans (by rfl)
  have hstepT : ∀ (pre : Array (Option Nat × Fr p))
      (pair : Trash.Eval (Fr p) × TrashArgument (Fr p)),
      pair ∈ te.toList.zip vk.cs.trashcans.toList →
      ∃ b, (do
        let es ← Trash.expressions pair.1 pair.2 ch.trash aeArr fxArr ie1 ch.user
        pure (pre ++ (es.map fun e => ((none : Option Nat), e)))) = .ok b := by
    intro pre pair hp
    rw [hzipTe] at hp
    obtain ⟨q, hq, hqEq⟩ := List.mem_map.mp hp
    obtain ⟨t, arg⟩ := q
    simp only [Prod.map, id_eq] at hqEq
    cases hqEq
    have htr' : trashPairs.mapM (fun (te, arg) => Formulas.trashValues
        (e.advice.toArray) ((Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray) ie1
        ch.user ch.trash arg te) = some tr := by
      simpa [trashPairs, e] using htr
    obtain ⟨v, hv⟩ := option_mapM_mem_some htr' (t, arg) hq
    obtain ⟨es, hes⟩ := trash_expressions_ok_of_trashValues aeArr fxArr ie1 ch.user
      ch.trash arg ⟨t⟩ hv
    refine ⟨pre ++ (es.map fun e => ((none : Option Nat), e)), ?_⟩
    simp only [bind, Except.bind, hes, pure, Except.pure]
  obtain ⟨ts, hts⟩ := foldlM_except_ok_of_step_exists
    (l := te.toList.zip vk.cs.trashcans.toList)
    (init := (#[] : Array (Option Nat × Fr p)))
    (fun pre pair hmem => hstepT pre pair hmem)
  have hts' := hts
  simp only [bind, Except.bind] at hts' 
  refine ⟨#[] ++ (gs ++ (ps.map fun e => ((none : Option Nat), e)) ++ ls ++ ts), ?_⟩
  rw [Midfall.Security.Abstract.RowIds.pei_run E.delta vk fxArr aeArr ie1 ch.user pe le te pc
    ch.x (ch.x ^ vk.n) ch.β ch.γ ch.θ ch.trash (Formulas.lagrangeOf vk.domain bf ch.x) hltri]
  rw [hgs]
  simp only [bind, Except.bind]
  rw [hps]
  simp only [bind, Except.bind]
  rw [hAs]
  simp only [bind, Except.bind]
  rw [hls']
  simp only [bind, Except.bind]
  rw [hts']
  simp only [bind, Except.bind, pure, Except.pure]


private theorem list_find?_eq_head?_filter {α : Type} {p : α → Bool} :
    ∀ l : List α, l.find? p = (l.filter p).head?
  | [] => rfl
  | a :: l => by
    cases ha : p a with
    | true =>
      have hf : (a :: l).filter p = a :: l.filter p := by simp [List.filter, ha]
      simp [List.find?, ha, hf]
    | false =>
      have hf : (a :: l).filter p = l.filter p := by simp [List.filter, ha]
      rw [hf]
      unfold List.find?
      rw [ha]
      exact list_find?_eq_head?_filter l

private theorem gateTag_firstSimple (g : Gate (Fr p)) {c : ℕ}
    (h : Formulas.gateTag g = some c) :
    ∃ s, Midfall.Spec.firstSimple g = some s ∧ s.index = c := by
  unfold Formulas.gateTag at h
  unfold Midfall.Spec.firstSimple
  rw [list_find?_eq_head?_filter]
  cases hf : g.queriedSelectors.toList.filter (fun s => s.isSimple) with
  | nil => simp [hf] at h
  | cons s rest =>
    simp only [hf, List.head?_cons, Option.map_some, Option.some.injEq] at h
    exact ⟨s, rfl, h⟩

private theorem firstSimple_index_lt_fixedCommitments'
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    ∀ g ∈ C.cs.gates.toList, ∀ P ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size := by
  intro g hg P hP s hs
  have hsel := (hK.selectors).1 g (by simpa using hg) P (by simpa using hP)
  rw [hs] at hsel
  have hhas : C.cs.hasSimpleSelectorCol s.index = true := hsel.2
  let flags : List SelectorFlag := C.cs.selectorFlags.toList
  let sflags : List SelectorFlag := flags.filter (fun f => f.isSimple)
  let cols : List ℕ := (List.range C.cs.numFixedColumns).filter C.cs.hasSimpleSelectorCol
  have hnum : C.cs.numSimpleSelectors = sflags.length := by
    unfold ConstraintSystem.numSimpleSelectors
    have hto : sflags = (C.cs.selectorFlags.filter (fun f => f.isSimple)).toList := by
      simp [sflags, flags]
    rw [hto, Array.length_toList]
  have hcount : C.cs.numSimpleSelectors = cols.length := by
    have hselc := hK.shape.trace.selectors
    rw [hK.cs] at hselc
    simpa [cols, Midfall.Gen.Quotient.selectorCols] using hselc
  let S : Finset ℕ := (sflags.filterMap fun f => f.colIdx).toFinset
  have hmem_has : ∀ c, c ∈ S ↔ C.cs.hasSimpleSelectorCol c = true := by
    intro c
    unfold S
    rw [List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨f, hf, hfc⟩
      rw [List.mem_filter] at hf
      obtain ⟨hfm, hfs⟩ := hf
      unfold ConstraintSystem.hasSimpleSelectorCol
      rw [List.any_eq_true]
      exact ⟨f, hfm, by simp [hfs, hfc]⟩
    · intro hc
      unfold ConstraintSystem.hasSimpleSelectorCol at hc
      rw [List.any_eq_true] at hc
      obtain ⟨f, hf, hbf⟩ := hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hbf
      exact ⟨f, List.mem_filter.mpr ⟨hf, hbf.1⟩, hbf.2⟩
  have hcols_eq : cols.toFinset = S.filter (fun c => c < C.cs.numFixedColumns) := by
    ext c
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, cols, Finset.mem_filter]
    rw [hmem_has c]
    constructor
    · rintro ⟨hc, hlt⟩; exact ⟨hlt, hc⟩
    · rintro ⟨hlt, hc⟩; exact ⟨hc, hlt⟩
  have hcols_len : cols.length = (S.filter (fun c => c < C.cs.numFixedColumns)).card := by
    rw [← hcols_eq]
    have hnd : cols.Nodup := (List.nodup_range).filter _
    exact (List.toFinset_card_of_nodup hnd).symm
  have hS_card_le : S.card ≤ sflags.length := by
    calc S.card ≤ (sflags.filterMap fun f => f.colIdx).length :=
          List.toFinset_card_le (sflags.filterMap fun f => f.colIdx)
      _ ≤ sflags.length := List.length_filterMap_le _ _
  have hfilt_le : (S.filter (fun c => c < C.cs.numFixedColumns)).card ≤ S.card :=
    Finset.card_filter_le _ _
  have hS_eq_card : (S.filter (fun c => c < C.cs.numFixedColumns)).card = S.card := by
    have h1 : S.card ≤ (S.filter (fun c => c < C.cs.numFixedColumns)).card := by omega
    exact (Finset.card_le_card (Finset.filter_subset _ _)).antisymm h1
  have hfilt_eq : S.filter (fun c => c < C.cs.numFixedColumns) = S :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (le_of_eq hS_eq_card.symm)
  have hs_in_S : s.index ∈ S := by
    rw [hmem_has s.index]
    exact hhas
  have hs_lt_cols : s.index < C.cs.numFixedColumns := by
    rw [← hfilt_eq] at hs_in_S
    exact (Finset.mem_filter.mp hs_in_S).2
  have hfix := hK.fixed s.index hs_lt_cols
  exact (Array.getElem?_eq_some_iff.mp hfix).1

private theorem gateValues_tag_lt
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    {ae fe ie ch : Array (Fr p)} {gates : List (Option Nat × Fr p)}
    (h : Formulas.gateValues vk.cs ae fe ie ch = some gates) :
    ∀ t ∈ gates, ∀ c, t.1 = some c → c < vk.fixedCommitments.size := by
  unfold Formulas.gateValues at h
  cases hm : vk.cs.gates.toList.mapM (fun g : Gate (Fr p) =>
      (g.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map fun es =>
        es.map (Formulas.gateTag g, ·)) with
  | none => simp [hm] at h
  | some gss =>
    rw [hm] at h
    simp only [Option.map_some, Option.some.injEq] at h
    intro t ht c hc
    have ht' : t ∈ gss.flatten := by rw [h]; exact ht
    obtain ⟨gsPairs, hgsMem, htgs⟩ := List.mem_flatten.mp ht'
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hgsMem
    obtain ⟨hlen, _⟩ := option_mapM_getElem? hm
    have hidx_g : idx < vk.cs.gates.toList.length := by rw [← hlen]; exact hidx
    obtain ⟨bs, hbs_file, hbs_gss⟩ := option_mapM_getElem_some hm idx hidx_g
    have h1 : gss[idx]? = some gsPairs := by
      rw [List.getElem?_eq_getElem hidx, hget]
    rw [h1] at hbs_gss
    have hbs_eq : bs = gsPairs := (Option.some.inj hbs_gss).symm
    let gate := vk.cs.gates.toList[idx]'hidx_g
    have hf_gate : (gate.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map
        (fun es => es.map (Formulas.gateTag gate, ·)) = some gsPairs := by
      rw [← hbs_eq]
      exact hbs_file
    cases hb : gate.polys.toList.mapM (Formulas.evalE ae fe ie ch) with
    | none => simp [hb] at hf_gate
    | some esL =>
      simp only [hb, Option.map_some, Option.some.injEq] at hf_gate
      have ht_l : t ∈ esL.map (fun v => (Formulas.gateTag gate, v)) := by
        rw [hf_gate]
        exact htgs
      obtain ⟨v, hv, htv⟩ := List.mem_map.mp ht_l
      have ht1 : t.1 = Formulas.gateTag gate := by rw [← htv]
      have hgc : Formulas.gateTag gate = some c := by rw [← ht1, hc]
      obtain ⟨s, hs, hsc⟩ := gateTag_firstSimple gate hgc
      obtain ⟨i, hi, -⟩ := List.mem_iff_getElem.mp hv
      obtain ⟨hlenE, -⟩ := option_mapM_getElem? hb
      have hiP : i < gate.polys.toList.length := by rw [← hlenE]; exact hi
      let Q := gate.polys.toList[i]'hiP
      have hQ : Q ∈ gate.polys.toList := List.getElem_mem hiP
      have hgGate : gate ∈ C.cs.gates.toList := by
        have h := List.getElem_mem hidx_g
        simpa [gate, hK.cs] using h
      have hlt := firstSimple_index_lt_fixedCommitments' (p := p) (G₁ := G₁) hK gate
        hgGate Q hQ s hs
      rw [hsc] at hlt
      exact hlt


private theorem identitiesOf_tags_lt
    (δ : Fr p) {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk)
    {inst : Array (Fr p)} {ch : Challenges (Fr p)} {evals : List (Fr p)}
    {idsList : List (Option Nat × Fr p)}
    (hids : Formulas.identitiesOf δ vk F inst ch evals = some idsList) :
    ∀ t ∈ idsList, ∀ c, t.1 = some c → c < vk.fixedCommitments.size := by
  obtain ⟨bf, ie1, gates, perm, chunked1, lk, tr, hbf, hie1, hg, hp, hch1, hlk, htr, hvals⟩ :=
    identitiesOf_parts δ vk F inst ch evals hids
  intro t ht c hc
  rw [hvals] at ht
  rcases List.mem_append.mp ht with hgate | hrest
  · exact gateValues_tag_lt hK hg t hgate c hc
  · rcases List.mem_map.mp hrest with ⟨e, -, rfl⟩
    simp at hc

private theorem computeLinearizationCommitment_ok
    (vk : VerifyingKey (Fr p) G₁) (es : Array (Option Nat × Fr p))
    (x y xn s : Fr p) (limbs : Array G₁)
    (htag : ∀ t ∈ es.toList, ∀ c, t.1 = some c → c < vk.fixedCommitments.size) :
    ∃ q terms, computeLinearizationCommitment es vk x y xn s limbs = .ok q ∧
      q.commitment.asTerms = .ok terms := by
  let l : List (Option Nat × Fr p) := es.toList
  have hguard : es.toList.any (fun e =>
      match e.1 with | some ci => ci ≥ vk.fixedCommitments.size | none => false) = false := by
    simp only [List.any_eq_false]
    intro t ht
    cases h : t.1 with
    | none => simp
    | some c =>
      have hlt := htag t ht c h
      simp [h, hlt]
  have hrun : computeLinearizationCommitment es vk x y xn s limbs = (do
      let t ← (Midfall.Proofs.Quotient.refGroups y l).foldlM
        (Midfall.Proofs.Algebra.Stages.groupStep vk)
        (limbs.toList, (List.range limbs.size).map fun j => (1 - xn) * s ^ j,
          List.replicate limbs.size CommitmentLabel.noLabel, (0 : Fr p))
      VerifierQuery.newLinear x (CommitmentLabel.custom "linearization_poly") t.1.toArray
        t.2.1.toArray t.2.2.1.toArray t.2.2.2) := by
    have hlimb := Midfall.Proofs.Algebra.Stages.limb_scalars s limbs.size [] (1 - xn)
    unfold computeLinearizationCommitment
    refine (ite_eq_right fun h => Bool.false_ne_true (hguard.symm.trans h)).trans ?_
    dsimp only
    rw [hlimb]
    refine congrArg (· >>= _) (congrFun (congrArg (List.foldlM · _) ?_) _)
    funext st entry
    rcases entry with ⟨k, v⟩
    cases k <;> unfold Midfall.Proofs.Algebra.Stages.groupStep <;> rfl
  obtain ⟨ps, ss, ls, hfold, hlen1, hlen2, -⟩ :=
    Midfall.Proofs.Algebra.Stages.group_terms (vk := vk) (G := G₁)
      (Midfall.Proofs.Quotient.refGroups y l)
      (limbs.toList, (List.range limbs.size).map fun j => (1 - xn) * s ^ j,
        List.replicate limbs.size CommitmentLabel.noLabel, (0 : Fr p))
      (fun t ht c hc => by
        obtain ⟨u, hu, hueq⟩ :=
          (Midfall.Proofs.Quotient.grouped_spec y l).2.2 t.1 |>.mp ⟨t, ht, rfl⟩
        exact htag u hu c (hueq.trans hc))
  have hsz1 : limbs.size + ps.length = limbs.size + ss.length := by omega
  have hsz2 : limbs.size + ps.length = limbs.size + ls.length := by omega
  rw [hrun]
  simp only [bind, Except.bind]
  rw [hfold]
  simp only [bind, Except.bind]
  have hnew := Midfall.Security.Abstract.rowLin_newLinear x
    (CommitmentLabel.custom "linearization_poly")
    ((limbs.toList ++ ps).toArray)
    (((List.range limbs.size).map fun j => (1 - xn) * s ^ j) ++ ss).toArray
    ((List.replicate limbs.size CommitmentLabel.noLabel) ++ ls).toArray
    (0 - ((Midfall.Proofs.Quotient.refGroups y l).map
      (fun t => t.1.elim t.2 fun _ => 0)).sum)
    (by simp [hsz1]) (by simp [hsz2])
  have hex : ∃ q, VerifierQuery.newLinear x
      (CommitmentLabel.custom "linearization_poly")
      ((limbs.toList ++ ps).toArray)
      (((List.range limbs.size).map fun j => (1 - xn) * s ^ j) ++ ss).toArray
      ((List.replicate limbs.size CommitmentLabel.noLabel) ++ ls).toArray
      (0 - ((Midfall.Proofs.Quotient.refGroups y l).map
        (fun t => t.1.elim t.2 fun _ => 0)).sum) = .ok q ∧
      ∃ terms, q.commitment.asTerms = .ok terms := by
    refine ⟨_, hnew, ?_⟩
    show ∃ terms, (CommitmentReference.asTerms (CommitmentReference.linear
      ((limbs.toList ++ ps).toArray)
      ((((List.range limbs.size).map fun j => (1 - xn) * s ^ j) ++ ss).toArray)
      (((List.replicate limbs.size CommitmentLabel.noLabel) ++ ls).toArray))) = .ok terms
    have hsz : ((limbs.toList ++ ps).toArray).size =
        ((((List.range limbs.size).map fun j => (1 - xn) * s ^ j) ++ ss).toArray).size := by
      simp [hsz1]
    simp only [CommitmentReference.asTerms]
    have hcond : ((((limbs.toList ++ ps).toArray).size !=
        ((((List.range limbs.size).map fun j => (1 - xn) * s ^ j) ++ ss).toArray).size) = false) := by
      simp [hsz]
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, rfl⟩
  obtain ⟨q, hq, terms, ht⟩ := hex
  exact ⟨q, terms, hq, ht⟩


private theorem mem_of_findIdx?_eq_some {α : Type} {p : α → Bool} {l : List α} {i : ℕ}
    (h : l.findIdx? p = some i) : ∃ x ∈ l, p x = true := by
  obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact ⟨l[i]'hi, List.getElem_mem hi, hp⟩

private theorem mem_adviceReadOrder_lt {cs : ConstraintSystem (Fr p)} {c : ℕ}
    (h : c ∈ adviceReadOrder cs) : c < cs.numAdviceColumns := by
  unfold adviceReadOrder at h
  simp only [List.mem_flatMap] at h
  obtain ⟨ph, hph, hc⟩ := h
  simp only [List.mem_filterMap, List.mem_range] at hc
  obtain ⟨i, hi, hif⟩ := hc
  split_ifs at hif with hcond
  simp only [Option.some.injEq] at hif
  rw [← hif]
  exact hi

private theorem shape_mem_advice (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {q : Column × Rotation} (hq : q ∈ vk.cs.adviceQueries) :
    (some (.advice 0 q.1.index), q.2) ∈ Schedule.queryShape vk F := by
  have hqL : q ∈ vk.cs.adviceQueries.toList := Array.mem_toList_iff.mpr hq
  unfold Schedule.queryShape
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨q, hqL, rfl⟩))))))

private theorem shape_mem_fixed (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {q : Column × Rotation} (hq : q ∈ vk.cs.fixedQueries)
    (hsimple : vk.cs.hasSimpleSelectorCol q.1.index = false) :
    (some (.fixed q.1.index), q.2) ∈ Schedule.queryShape vk F := by
  have hqL : q ∈ vk.cs.fixedQueries.toList := Array.mem_toList_iff.mpr hq
  have hfilt : q ∈ vk.cs.fixedQueries.toList.filter
      (fun q => !vk.cs.hasSimpleSelectorCol q.1.index) := by
    rw [List.mem_filter]
    exact ⟨hqL, by simp [hsimple]⟩
  unfold Schedule.queryShape
  simp only [List.mem_append, List.mem_map]
  exact Or.inl (Or.inl (Or.inr ⟨q, hfilt, rfl⟩))

private theorem claimsOf_shape_slotCommitment
    {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    {claims : List (Fr p × G₁ × Fr p)}
    (h : Formulas.claimsOf vk F x pr linCom linEval = some claims)
    {s : Schedule.QueryShape} (hs : s ∈ Schedule.queryShape vk F) :
    match s.1 with
    | none => True
    | some slot => ∃ com, Formulas.slotCommitment vk F pr slot = some com := by
  unfold Formulas.claimsOf at h
  obtain ⟨c, hc⟩ := option_mapM_mem_some h s hs
  cases hss : s.1 with
  | none => trivial
  | some slot =>
    simp only [hss] at hc
    cases hcom : Formulas.slotCommitment vk F pr slot with
    | none =>
      rw [hcom] at hc
      simp [bind, Option.bind] at hc
    | some com => exact ⟨com, hcom⟩

private theorem advice_fixed_bounds_of_claims
    (vk : VerifyingKey (Fr p) G₁) (F : Features) (x : Fr p)
    (pr : Abs.Proof (Fr p) G₁) (linCom : G₁) (linEval : Fr p)
    {claims : List (Fr p × G₁ × Fr p)}
    (hclaims : Formulas.claimsOf vk F x pr linCom linEval = some claims) :
    (∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns) ∧
    (∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size) := by
  constructor
  · intro q hq
    have hs := shape_mem_advice vk F hq
    obtain ⟨com, hcom⟩ := claimsOf_shape_slotCommitment hclaims hs
    unfold Formulas.slotCommitment at hcom
    simp only [Nat.succ_ne_zero, ↓reduceIte, ne_eq, not_true_eq_false] at hcom
    obtain ⟨i, hpos, -⟩ := option_bind_some_exists hcom
    unfold Formulas.adviceCommitPos at hpos
    obtain ⟨c, hmem, hpred⟩ := mem_of_findIdx?_eq_some hpos
    have hceq : c = q.1.index := beq_iff_eq.mp hpred
    rw [← hceq]
    exact mem_adviceReadOrder_lt hmem
  · intro q hq hsimple
    have hs := shape_mem_fixed vk F hq hsimple
    obtain ⟨com, hcom⟩ := claimsOf_shape_slotCommitment hclaims hs
    unfold Formulas.slotCommitment at hcom
    exact (Array.getElem?_eq_some_iff.mp hcom).1


private abbrev SlotGroup (p : ℕ) (G₁ : Type) : Type :=
  Formulas.SlotGroup (Fr p) G₁

private def groupPids (g : SlotGroup p G₁) : List ℕ := g.2.map (·.1)

private def groupPairs (gs : List (SlotGroup p G₁)) : List (Option CommitSlot × ℕ) :=
  gs.flatMap fun g => g.2.map fun t => (g.1, t.1)

private def GroupsGood (gs : List (SlotGroup p G₁)) : Prop :=
  (gs.map Prod.fst).Nodup ∧ ∀ g ∈ gs, (groupPids g).Nodup

private theorem mem_groupPairs_iff {gs : List (SlotGroup p G₁)} {e : Option CommitSlot × ℕ} :
    e ∈ groupPairs gs ↔ ∃ g ∈ gs, ∃ t ∈ g.2, e = (g.1, t.1) := by
  simp [groupPairs, List.mem_flatMap, List.mem_map, eq_comm]

private theorem mem_groupPairs_of_mem {g : SlotGroup p G₁} {gs : List (SlotGroup p G₁)}
    (hg : g ∈ gs) {t : SlotItem (Fr p) G₁} (ht : t ∈ g.2) :
    (g.1, t.1) ∈ groupPairs gs := by
  rw [mem_groupPairs_iff]
  exact ⟨g, hg, t, ht, rfl⟩

private theorem eq_of_mem_of_fst_eq {gs : List (SlotGroup p G₁)}
    (hkeys : (gs.map Prod.fst).Nodup) {g₁ g₂ : SlotGroup p G₁}
    (h₁ : g₁ ∈ gs) (h₂ : g₂ ∈ gs) (heq : g₁.1 = g₂.1) : g₁ = g₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  have hi' : i < (gs.map Prod.fst).length := by simpa using hi
  have hj' : j < (gs.map Prod.fst).length := by simpa using hj
  have hmap : (gs.map Prod.fst)[i]'hi' = (gs.map Prod.fst)[j]'hj' := by
    simp only [List.getElem_map]
    exact heq
  have hij : i = j := (List.Nodup.getElem_inj_iff hkeys).mp hmap
  subst hij
  rfl

private theorem mem_set_of_getElem {α : Type} {l : List α} {i : ℕ} (hi : i < l.length)
    (a : α) : a ∈ l.set i a := by
  apply List.mem_iff_getElem.mpr
  refine ⟨i, by simpa [List.length_set] using hi, ?_⟩
  exact List.getElem_set_self (by simpa [List.length_set] using hi)

private theorem mem_groupPairs_set_append {gs : List (SlotGroup p G₁)} {i : ℕ}
    {s : Option CommitSlot} {item : SlotItem (Fr p) G₁} (hi : i < gs.length)
    (hsi : gs[i].1 = s) {e : Option CommitSlot × ℕ} (he : e ∈ groupPairs gs) :
    e ∈ groupPairs (gs.set i (s, gs[i].2 ++ [item])) := by
  rw [mem_groupPairs_iff] at he ⊢
  obtain ⟨g, hg, t, ht, rfl⟩ := he
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hg
  by_cases hki : k = i
  · subst hki
    refine ⟨(s, gs[k].2 ++ [item]), mem_set_of_getElem hk _, t, ?_, ?_⟩
    · rw [List.mem_append]; exact Or.inl ht
    · simp [hsi]
  · refine ⟨gs[k], ?_, t, ht, rfl⟩
    apply List.mem_iff_getElem.mpr
    refine ⟨k, by simpa [List.length_set] using hk, ?_⟩
    rw [List.getElem_set_ne (fun h => hki h.symm) (by simpa [List.length_set] using hk)]

private theorem slotGroupInsert_spec_good (s : Option CommitSlot) (item : SlotItem (Fr p) G₁)
    (gs gs' : List (SlotGroup p G₁))
    (hins : Formulas.slotGroupInsert s item gs = some gs')
    (hgood : GroupsGood gs) :
    GroupsGood gs' ∧
      (s, item.1) ∈ groupPairs gs' ∧
      (∀ e ∈ groupPairs gs, e ∈ groupPairs gs') ∧
      (s, item.1) ∉ groupPairs gs := by
  obtain ⟨hkeys, hpids⟩ := hgood
  unfold Formulas.slotGroupInsert at hins
  cases hf : gs.findIdx? (fun g => g.1 == s) with
  | none =>
    rw [hf] at hins
    simp only [Option.some.injEq] at hins
    subst hins
    have hnot : s ∉ gs.map Prod.fst := by
      intro hmem
      obtain ⟨g, hg, hgs⟩ := List.mem_map.mp hmem
      have hfalse := List.findIdx?_eq_none_iff.mp hf g hg
      rw [hgs] at hfalse
      simp at hfalse
    refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · simp only [List.map_append, List.map_cons, List.map_nil, List.nodup_append]
      refine ⟨hkeys, by simp, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      subst hb
      intro heq
      exact hnot (heq ▸ ha)
    · intro g hg
      rw [List.mem_append] at hg
      rcases hg with hg | hg
      · exact hpids g hg
      · rw [List.mem_singleton] at hg
        subst hg
        simp [groupPids]
    · rw [mem_groupPairs_iff]
      exact ⟨(s, [item]), by simp, item, by simp, rfl⟩
    · intro e he
      rw [mem_groupPairs_iff] at he ⊢
      obtain ⟨g, hg, t, ht, rfl⟩ := he
      exact ⟨g, List.mem_append_left _ hg, t, ht, rfl⟩
    · intro he
      rw [mem_groupPairs_iff] at he
      obtain ⟨g, hg, t, ht, hte⟩ := he
      have hg1 : g.1 = s := by
        have := congrArg Prod.fst hte
        simpa using this.symm
      exact hnot (List.mem_map.mpr ⟨g, hg, hg1⟩)
  | some i =>
    rw [hf] at hins
    dsimp only at hins
    obtain ⟨hi, hcond, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hf
    have hsi : gs[i].1 = s := by
      have : (gs[i].1 == s) = true := by simpa using hcond
      exact beq_iff_eq.mp this
    have hgetD : gs.getD i (none, []) = gs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    cases hany : (gs.getD i (none, [])).2.any (fun t => t.1 == item.1) with
    | true =>
      rw [if_pos hany] at hins
      cases hins
    | false =>
      have hnotcond : ¬ ((gs.getD i (none, [])).2.any (fun t => t.1 == item.1)) = true := by
        intro h; rw [h] at hany; cases hany
      rw [if_neg hnotcond] at hins
      simp only [Option.some.injEq] at hins
      subst hins
      rw [hgetD] at hany ⊢
      let newG : SlotGroup p G₁ := (s, gs[i].2 ++ [item])
      change GroupsGood (gs.set i newG) ∧
        (s, item.1) ∈ groupPairs (gs.set i newG) ∧
        (∀ e ∈ groupPairs gs, e ∈ groupPairs (gs.set i newG)) ∧
        (s, item.1) ∉ groupPairs gs
      have hany' : ∀ t ∈ gs[i].2, (t.1 == item.1) = false := by
        have := List.any_eq_false.mp hany
        intro t ht
        exact Bool.eq_false_iff.mpr (this t ht)
      have hitemnot : item.1 ∉ groupPids gs[i] := by
        intro hm
        obtain ⟨t, ht, hteq⟩ := List.mem_map.mp hm
        have := hany' t ht
        rw [hteq] at this
        simp at this
      have hnewpids : (groupPids newG).Nodup := by
        simp only [newG, groupPids, List.map_append, List.map_cons, List.map_nil]
        rw [List.nodup_append]
        refine ⟨hpids gs[i] (List.getElem_mem hi), by simp, ?_⟩
        intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        intro heq
        exact hitemnot (heq ▸ ha)
      have hmem_new : newG ∈ gs.set i newG := mem_set_of_getElem hi newG
      have hnewslot : newG.1 = gs[i].1 := by simp [newG, hsi]
      have hkeys' : ((gs.set i newG).map Prod.fst).Nodup := by
        rw [List.map_set]
        have hget : (gs.map Prod.fst)[i]'(by simpa using hi) = newG.1 := by
          rw [List.getElem_map]; exact hnewslot.symm
        have hset : (gs.map Prod.fst).set i newG.1 = gs.map Prod.fst := by
          have := List.set_getElem_self (as := gs.map Prod.fst) (i := i) (by simpa using hi)
          rw [hget] at this
          exact this
        rw [hset]; exact hkeys
      refine ⟨⟨hkeys', ?_⟩, ?_, ?_, ?_⟩
      · intro g hg
        rcases List.mem_or_eq_of_mem_set hg with hgold | hgnew
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hgold
          exact hpids gs[k] (List.getElem_mem hk)
        · subst hgnew
          exact hnewpids
      · rw [mem_groupPairs_iff]
        exact ⟨newG, hmem_new, item, by simp [newG], rfl⟩
      · intro e he
        exact mem_groupPairs_set_append hi hsi he
      · intro he
        rw [mem_groupPairs_iff] at he
        obtain ⟨g, hg, t, ht, hte⟩ := he
        have he1 : (s, item.1) = (g.1, t.1) := hte
        have hg1 : g.1 = s := (Prod.mk.inj he1).1.symm
        have ht1 : t.1 = item.1 := (Prod.mk.inj he1).2.symm
        have hgeq : g = gs[i] :=
          eq_of_mem_of_fst_eq hkeys hg (List.getElem_mem hi) (by rw [hsi]; exact hg1)
        subst hgeq
        have htmem : t.1 ∈ groupPids gs[i] := List.mem_map_of_mem ht
        have : item.1 ∈ groupPids gs[i] := by rwa [ht1] at htmem
        exact hitemnot this


private theorem slotGroups_go_spec_good :
    ∀ (slots : List (Option CommitSlot)) (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
      (gs res : List (SlotGroup p G₁)),
      Formulas.slotGroups.go slots claims pids gs = some res →
      GroupsGood gs →
      GroupsGood res ∧
        (∀ e ∈ groupPairs gs, e ∈ groupPairs res) ∧
        (∀ e ∈ slots.zip pids, e ∈ groupPairs res) ∧
        (∀ e ∈ slots.zip pids, e ∉ groupPairs gs) ∧
        (slots.zip pids).Nodup := by
  intro slots
  induction slots with
  | nil =>
    intro claims pids gs res h hgood
    match claims, pids with
    | [], [] =>
      simp only [Formulas.slotGroups.go] at h
      rw [Option.some.injEq] at h
      subst h
      refine ⟨hgood, fun e he => he, ?_, ?_, by simp⟩
      · simp
      · simp
    | [], _ :: _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | _ :: _, _ :: _ => simp [Formulas.slotGroups.go] at h
  | cons s ss ih =>
    intro claims pids gs res h hgood
    match claims, pids with
    | [], _ => simp [Formulas.slotGroups.go] at h
    | _ :: _, [] => simp [Formulas.slotGroups.go] at h
    | c :: cs, i :: is =>
      simp only [Formulas.slotGroups.go] at h
      obtain ⟨gs1, hins, hgo⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨hgood1, hpair1, hpres1, hnotmem⟩ :=
        slotGroupInsert_spec_good s (i, c.2.1, c.2.2) gs gs1 hins hgood
      obtain ⟨hgoodres, hpres2, hzipmem2, hdisj2, hnodup2⟩ :=
        ih cs is gs1 res hgo hgood1
      have hpair1' : (s, i) ∈ groupPairs gs1 := hpair1
      refine ⟨hgoodres, ?_, ?_, ?_, ?_⟩
      · intro e he
        exact hpres2 e (hpres1 e he)
      · intro e he
        rw [List.zip_cons_cons] at he
        rcases List.mem_cons.mp he with rfl | htail
        · exact hpres2 (s, i) hpair1'
        · exact hzipmem2 e htail
      · intro e he
        rw [List.zip_cons_cons] at he
        rcases List.mem_cons.mp he with rfl | htail
        · exact hnotmem
        · intro hmem
          exact hdisj2 e htail (hpres1 e hmem)
      · rw [List.zip_cons_cons, List.nodup_cons]
        refine ⟨?_, hnodup2⟩
        intro hmem
        exact hdisj2 (s, i) hmem hpair1'

private theorem slotGroups_nodup (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p)) (pids : List ℕ)
    (gs : List (SlotGroup p G₁))
    (h : Formulas.slotGroups slots claims pids = some gs) :
    (slots.zip pids).Nodup := by
  unfold Formulas.slotGroups at h
  have hgood0 : GroupsGood ([] : List (SlotGroup p G₁)) := by simp [GroupsGood]
  exact (slotGroups_go_spec_good slots claims pids [] gs h hgood0).2.2.2.2

private theorem foldl_points_eq_firsts' (claims : List (Fr p × G₁ × Fr p)) :
    claims.foldl (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) [] =
      firsts (claims.map fun c => c.1) := by
  unfold firsts
  rw [List.foldl_map]
  refine congrArg (fun f => List.foldl f [] claims) ?_
  funext acc c
  unfold addNew
  by_cases h : c.1 ∈ acc <;> simp [h]

private theorem setsOf_zip_claims_nodup (slots : List (Option CommitSlot))
    (claims : List (Fr p × G₁ × Fr p))
    (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (h : Formulas.setsOf slots claims = some sets) :
    (slots.zip (claims.map fun c => c.1)).Nodup := by
  let pts : List (Fr p) := claims.foldl
    (fun acc c => if c.1 ∈ acc then acc else acc ++ [c.1]) []
  unfold Formulas.setsOf at h
  dsimp only at h
  simp only [List.contains_iff_mem] at h
  by_cases hlen : slots.length = claims.length
  swap
  · rw [ite_eq_right (by simpa using hlen)] at h
    simp at h
  rw [ite_eq_left (by simpa using hlen)] at h
  have hpts_eq : pts = firsts (claims.map fun c => c.1) := foldl_points_eq_firsts' claims
  have hpts_nd : pts.Nodup := by rw [hpts_eq]; exact firsts_nodup _
  cases hpids : List.mapM (fun c => List.findIdx? (fun q => q == c.1) pts) claims with
  | none =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    simp at h
  | some pids =>
    rw [hpids] at h
    simp only [bind, Option.bind, pure] at h
    obtain ⟨hpids_len, hpids_get⟩ := Midfall.Security.Assembly.mapM_option_get? claims hpids
    cases hgs : Formulas.slotGroups slots claims pids with
    | none =>
      rw [hgs] at h
      simp only [bind, Option.bind, pure] at h
      simp at h
    | some gs =>
      rw [hgs] at h
      have hzipPids : (slots.zip pids).Nodup := slotGroups_nodup slots claims pids gs hgs
      have hlenP : pids.length = claims.length := hpids_len.symm
      have hgetD_eq (l : List ℕ) (i : ℕ) (hi : i < l.length) :
          l.getD i 0 = l[i]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      have hpids_spec : ∀ i (hi : i < claims.length),
          ∃ pid, pids.getD i 0 = pid ∧ pid < pts.length ∧
            pts[pid]? = some claims[i].1 := by
        intro i hi
        have hip : i < pids.length := by rw [hlenP]; exact hi
        have hgi := hpids_get i hi
        have hfind : pts.findIdx? (fun q => q == claims[i].1) = some (pids[i]'hip) := by
          rw [hgi, List.getElem?_eq_getElem hip]
        obtain ⟨hlt, hcond, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
        have hbeq : (pts[pids[i]'hip]'hlt == claims[i].1) = true := by
          simpa using hcond
        refine ⟨pids[i]'hip, hgetD_eq pids i hip, hlt, ?_⟩
        rw [List.getElem?_eq_getElem hlt]
        exact beq_iff_eq.mp hbeq
      have hzip_len : (slots.zip pids).length = claims.length := by
        rw [List.length_zip, hlen, hlenP]; exact Nat.min_self _
      have hsecond_lt : ∀ e ∈ slots.zip pids, e.2 < pts.length := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
        have hi_c : i < claims.length := by rw [← hzip_len]; exact hi
        have hi_s : i < slots.length := by rw [hlen]; exact hi_c
        have hi_p : i < pids.length := by rw [hlenP]; exact hi_c
        have hget : (slots.zip pids)[i]'hi = (slots[i]'hi_s, pids[i]'hi_p) := by
          rw [List.getElem_zip]
        rw [hget]
        obtain ⟨pid, hgd, hlt, -⟩ := hpids_spec i hi_c
        have hpid_eq : pids[i]'hi_p = pid := by
          rw [← hgetD_eq pids i hi_p]; exact hgd
        rw [hpid_eq]; exact hlt
      have hmap_eq : (slots.zip pids).map (fun e => (e.1, pts.getD e.2 0)) =
          slots.zip (claims.map fun c => c.1) := by
        apply List.ext_getElem
        · simp [List.length_map, List.length_zip, hlen, hlenP]
        · intro i h1 h2
          have h1z : i < (slots.zip pids).length := by simpa using h1
          have h2z : i < (slots.zip (claims.map fun c => c.1)).length := by simpa using h2
          have hi_c : i < claims.length := by rw [← hzip_len]; exact h1z
          have hi_s : i < slots.length := by rw [hlen]; exact hi_c
          have hi_p : i < pids.length := by rw [hlenP]; exact hi_c
          rw [List.getElem_map]
          have hzipget : (slots.zip pids)[i]'h1z =
              (slots[i]'hi_s, pids[i]'hi_p) := by rw [List.getElem_zip]
          have hzipget2 : (slots.zip (claims.map fun c => c.1))[i]'h2z =
              (slots[i]'hi_s, claims[i].1) := by
            rw [List.getElem_zip]
            simp [List.getElem_map]
          rw [hzipget, hzipget2]
          obtain ⟨pid, hgd, hlt, hpt⟩ := hpids_spec i hi_c
          have hpid_eq : pids[i]'hi_p = pid := by
            rw [← hgetD_eq pids i hi_p]; exact hgd
          have hgetDpid : pts.getD pid 0 = claims[i].1 := by
            rw [List.getD_eq_getElem?_getD, hpt]; rfl
          rw [hpid_eq, hgetDpid]
      rw [← hmap_eq]
      refine hzipPids.map_on ?_
      intro a ha b hb heq
      have ha_lt : a.2 < pts.length := hsecond_lt a ha
      have hb_lt : b.2 < pts.length := hsecond_lt b hb
      have hpair := Prod.mk.inj heq
      have hfst : a.1 = b.1 := hpair.1
      have hsnd : pts.getD a.2 0 = pts.getD b.2 0 := hpair.2
      have hd1 : pts.getD a.2 0 = pts[a.2]'ha_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha_lt]; rfl
      have hd2 : pts.getD b.2 0 = pts[b.2]'hb_lt := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb_lt]; rfl
      have hvals : pts[a.2]'ha_lt = pts[b.2]'hb_lt := by
        rw [← hd1, ← hd2]; exact hsnd
      have hid : a.2 = b.2 := (List.Nodup.getElem_inj_iff hpts_nd).mp hvals
      exact Prod.ext hfst hid


theorem linearizeAt_ok_of_rows
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (rd : Reads (Fr p) G₁) (ch : Challenges (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (hE : EnvOk E F) (hK : KeyOf (P := P) C F τ N vk)
    (hidentities : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some V.ids.toList)
    (hden : ∃ ds, Formulas.denominatorsOf vk F inst ch pr.evals = some ds ∧ ∀ d ∈ ds, d ≠ 0)
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix' : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (hlinComRow : V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids)
    (hlinEvalRow : V.linEval = Abs.linEvalOf ch.y V.ids)
    (hrev : rd.evals = pr.evals)
    (hevlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (hx : ch.x = rd.x)
    (hy : rd.y = ch.y)
    (hβ : rd.beta = ch.β) (hγ : rd.gamma = ch.γ) (hθ : rd.theta = ch.θ)
    (htrash : rd.trash = ch.trash)
    (huser : (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).challenges = ch.user)
    (hlLimbs : (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).quotientLimbComs.toList =
      pr.limbs)
    (hcomPre : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s))) :
    ∃ qs,
      linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs ∧
      Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some (Abs.claimsOf qs) ∧
      qs.toList.map (fun q => (Midfall.Reference.Schedule.slotOf q.commitment, q.point)) =
        (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega rd.x s.2)) ∧
      qs.toList.map (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
        (queryShape vk F).map (fun s => s.1) ∧
      qs.toList.map (fun q => q.point) =
        (queryShape vk F).map (fun s => vk.domain.rotateOmega rd.x s.2) ∧
      (∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
        kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
          decide (Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment)) ∧
      (∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
        Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment →
        Opening.refVal q1.commitment = Opening.refVal q2.commitment) ∧
      (∀ q ∈ qs.toList, Opening.LabelsCover q.commitment) ∧
      (∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms) := by
  classical
  let P : Midfall.Gen.ProtocolPlan := Midfall.Gen.ProtocolPlan.ofKey vk F
  let tr : VerifierTrace (Fr p) G₁ := traceOf P vk rd
  let alg : Verifier.AlgebraRead (Fr p) G₁ := algebraOf P vk inst rd
  let e : Formulas.EvalParts (Fr p) := Formulas.splitEvals vk F rd.evals
  let aeArr : Array (Fr p) := e.advice.toArray
  let peArr : Array (Permutation.SetEvaluated (Fr p)) :=
    (permSetsOf e.perm (permSets vk)).toArray
  let leArr : Array (Logup.Evals (Fr p)) :=
    (e.lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))).toArray
  let teArr : Array (Trash.Eval (Fr p)) :=
    (e.trash.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).toArray
  obtain ⟨hfx, ⟨ie, hie1, hie2⟩, hae, hpc, hpe, hle, hte⟩ :=
    algebraOf_named vk F inst hK.shape rd hevlen
  have hie2' : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x e.committed =
      some ie.toList := by
    have h := hie2
    rw [← hx] at h
    simpa [e] using h
  have hidentRd : Formulas.identitiesOf E.delta vk F inst ch rd.evals = some V.ids.toList := by
    rw [hrev]
    exact hidentities
  have hdenRd : ∃ ds, Formulas.denominatorsOf vk F inst ch rd.evals = some ds ∧
      ∀ d ∈ ds, d ≠ 0 := by
    rwa [hrev]
  obtain ⟨ids, hidsPartCh⟩ := partiallyEvaluateIdentities_ok_of_identitiesOf
    (E := E) (F := F) (vk := vk) (inst := inst) (ch := ch) (evals := rd.evals)
    (hk := hK.shape) (fx := alg.fixedEvals) (ie := ie) (ae := aeArr)
    (pe := peArr) (le := leArr) (te := teArr) (pc := alg.permutationsCommon)
    (hfx := hfx) (hie := hie2') (hae := by simp [aeArr, e])
    (hpc := hpc) (hpe := by simp [peArr, e]) (hle := by simp [leArr, e])
    (hte := by simp [teArr, e]) (hids := hidentRd) (hden := hdenRd)
  have hI := identities_eq E.delta vk F inst ch rd.evals hK.shape
    alg.fixedEvals ie aeArr peArr leArr teArr alg.permutationsCommon
    hfx hie2' (by simp [aeArr, e]) hpc (by simp [peArr, e]) (by simp [leArr, e])
    (by simp [teArr, e]) ids hidsPartCh
  obtain ⟨hidsForm, -⟩ := hI
  have hidsEq : ids = V.ids := by
    apply Array.toList_inj.mp
    exact Option.some.inj (hidsForm.symm.trans hidentRd)
  have htagIds : ∀ t ∈ ids.toList, ∀ c, t.1 = some c → c < vk.fixedCommitments.size :=
    identitiesOf_tags_lt E.delta hK hidsForm
  obtain ⟨lq, lqTerms, hlq, hlqTerms⟩ := computeLinearizationCommitment_ok vk ids alg.x tr.y alg.xn
    alg.splittingFactor alg.quotientLimbComs htagIds
  obtain ⟨qs, hqs, front, hqsList, hfront⟩ :=
    rowLin_collect_values E F vk inst hK.shape rd lq hadv hfix'
  -- assemble the phase-1 and phase-2 successes into `linearizeAt`
  have hx' : alg.x = ch.x := by
    change rd.x = ch.x
    exact hx.symm
  have hxnC : alg.xn = ch.x ^ vk.n := by
    change rd.x ^ vk.n = ch.x ^ vk.n
    rw [← hx]
  have hβ' : tr.beta = ch.β := hβ
  have hγ' : tr.gamma = ch.γ := hγ
  have hθ' : tr.theta = ch.θ := hθ
  have htr' : tr.trashChallenge = ch.trash := htrash
  have huser' : tr.challenges = ch.user := huser
  have hpartRaw : partiallyEvaluateIdentities E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon
      alg.x alg.xn tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids := by
    rw [hie1, hae, hpe, hle, hte, hx', hxnC, hβ', hγ', hθ', htr', huser']
    exact hidsPartCh
  have hpartVia : partiallyEvaluateIdentitiesVia Midfall.Reference.rustPartials E.delta vk
      alg.fixedEvals alg.instanceEvals alg.adviceEvals
      (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon
      alg.x alg.xn tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids := by
    simpa [Midfall.Proofs.ZeroSafe.partiallyEvaluateIdentitiesVia_rust] using hpartRaw
  have hlin : linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs := by
    rw [← Midfall.Proofs.ZeroSafe.linearizeAtVia_rust]
    unfold Midfall.Proofs.ZeroSafe.linearizeAtVia Midfall.Reference.linearizeVia
    simp only [hE.committed, ↓reduceIte, P, tr, alg, bind, Except.bind, hpartVia, hlq]
    exact hqs
  -- the last claim is the linearization claim
  have hlastRaw : (Abs.claimsOf qs).getLast? = some (alg.x,
      Abs.linComOf vk alg.x tr.y alg.quotientLimbComs.toList ids, Abs.linEvalOf tr.y ids) :=
    linLast_row E F vk inst tr alg qs ids rfl rfl hpartRaw hlin
  have hlastRaw' := hlastRaw
  rw [hidsEq] at hlastRaw'
  have hlastV : (Abs.claimsOf qs).getLast? = some (ch.x, V.linCom, V.linEval) := by
    have hlLimbs' : alg.quotientLimbComs.toList = pr.limbs := by
      simpa [alg, P] using hlLimbs
    have hyTr : tr.y = ch.y := by
      change rd.y = ch.y
      exact hy
    have h1 : (Abs.claimsOf qs).getLast? = some (ch.x,
        Abs.linComOf vk ch.x ch.y pr.limbs V.ids, Abs.linEvalOf ch.y V.ids) := by
      have h := hlastRaw'
      rw [hlLimbs', hx', hyTr] at h
      exact h
    have hlinComEq : V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids := hlinComRow
    have hlinEvalEq : V.linEval = Abs.linEvalOf ch.y V.ids := hlinEvalRow
    rw [← hlinComEq, ← hlinEvalEq] at h1
    exact h1
  have hclaims : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some (Abs.claimsOf qs) :=
    rowLin_claimsOf_eq E F vk inst hK.shape rd pr qs ch.x V.linCom V.linEval V.linCom
      hx hcomPre hevlen hrev.symm hadv hfix' hlin hlastV rfl
  -- shapes of the query list
  have ht := rowLin_traceShape vk F rd
  have ha := rowLin_algebraShape vk F inst rd hK.shape.trace
  have hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hK.shape.trace.committed]; rfl
  obtain ⟨hseen_qs, frontLin, linLin, hqsLin, hfrontLin⟩ :=
    linearizeVia_queries (chunkPartials := rustPartials (p := p)) (F := F) ht ha hc hlin
  have hseenPair : qs.toList.map (fun q => (Midfall.Reference.Schedule.slotOf q.commitment, q.point)) =
      (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega rd.x s.2)) := by
    have hAx : (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).x = rd.x := rfl
    have hSeen : (fun q : VerifierQuery (Fr p) G₁ =>
        (Midfall.Reference.Schedule.slotOf q.commitment, q.point)) = seen := rfl
    have hShape : (fun s : QueryShape =>
        (s.1, vk.domain.rotateOmega rd.x s.2)) = shapeAt vk rd.x := rfl
    have h0 := hseen_qs
    rw [hAx] at h0
    rw [← hSeen, ← hShape] at h0
    exact h0
  have hslots : qs.toList.map (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
      (queryShape vk F).map (fun s => s.1) := by
    have h := congrArg (List.map Prod.fst) hseenPair
    simpa [List.map_map, Function.comp_def] using h
  have hpoints : qs.toList.map (fun q => q.point) =
      (queryShape vk F).map (fun s => vk.domain.rotateOmega rd.x s.2) := by
    have h := congrArg (List.map Prod.snd) hseenPair
    simpa [List.map_map, Function.comp_def] using h
  -- uniqueness of the linear query and the comparison by slot
  have hlin_unique : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment = none → Midfall.Reference.Schedule.slotOf q2.commitment = none → q1 = q2 := by
    intro q1 hq1 q2 hq2 h1 h2
    have hlast_of : ∀ q ∈ qs.toList, Midfall.Reference.Schedule.slotOf q.commitment = none → q = linLin := by
      intro q hq hnone
      rw [hqsLin] at hq
      rcases List.mem_append.mp hq with hq | hq
      · have hs := hfrontLin q hq
        rw [hnone] at hs
        simp at hs
      · exact List.mem_singleton.mp hq
    rw [hlast_of q1 hq1 h1, hlast_of q2 hq2 h2]
  have hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment) := by
    intro q1 hq1 q2 hq2
    apply kzgCommitBeq_slot
    intro h1 h2
    rw [hlin_unique q1 hq1 q2 hq2 h1 h2]
  have hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment := by
    intro q1 hq1 q2 hq2 hsame
    cases hs : Midfall.Reference.Schedule.slotOf q1.commitment with
    | none =>
        have h1none : Midfall.Reference.Schedule.slotOf q1.commitment = none := hs
        have h2none : Midfall.Reference.Schedule.slotOf q2.commitment = none := by rw [← hsame]; exact hs
        rw [hlin_unique q1 hq1 q2 hq2 h1none h2none]
    | some slot =>
        have h1s : Midfall.Reference.Schedule.slotOf q1.commitment = some slot := hs
        have h2s : Midfall.Reference.Schedule.slotOf q2.commitment = some slot := by rw [← hsame]; exact hs
        rw [rowLin_refVal_of_slot E F vk inst hK.shape rd qs hadv hfix' hlin q1 hq1 slot h1s,
          rowLin_refVal_of_slot E F vk inst hK.shape rd qs hadv hfix' hlin q2 hq2 slot h2s]
  have hlab : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk' : k < qs.size := by simpa using hk
    exact linearize_labelsCover E F vk inst
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs ht ha hc hlin ⟨k, hk'⟩
  -- every commitment of the query list has terms
  have htot : ∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms := by
    intro q hq
    have hq' : q ∈ (front ++ [lq]).toArray.toList := by
      simpa [hqsList] using hq
    rw [List.toList_toArray] at hq'
    rcases List.mem_append.mp hq' with hqf | hql
    · have hmem : rowLin_queryVal q ∈ front.map rowLin_queryVal := List.mem_map_of_mem hqf
      rw [hfront] at hmem
      obtain ⟨s, -, hseq⟩ := List.mem_map.mp hmem
      have hsome : ∃ c, (rowLin_queryVal q).2 = some c := by
        rw [← hseq]
        cases hs : s.1 with
        | none =>
            refine ⟨1, ?_⟩
            simp [rowLin_nameVal, hs]
        | some slot =>
            refine ⟨rowLin_slotPoint vk F rd slot, ?_⟩
            simp [rowLin_nameVal, hs]
      obtain ⟨c, hcval⟩ := hsome
      cases hcomq : q.commitment with
      | onePiece s c0 =>
          refine ⟨#[(1, c0)], ?_⟩
          simp [CommitmentReference.asTerms, hcomq]
      | linear pts ss ls =>
          unfold rowLin_queryVal at hcval
          rw [hcomq] at hcval
          dsimp only at hcval
          by_cases hcond : pts.size = ss.size ∧ pts.size = ls.size
          · refine ⟨((List.zip pts.toList ss.toList).map
              (fun (p, s) => (s, p))).toArray, ?_⟩
            simp [CommitmentReference.asTerms, hcomq, hcond.1]
          · simp [hcond] at hcval
    · have hqeq : q = lq := by simpa using hql
      subst hqeq
      exact ⟨lqTerms, hlqTerms⟩
  refine ⟨qs, hlin, hclaims, hseenPair, hslots, hpoints, hbeq, hcom, hlab, htot⟩


private theorem linearizeAt_ok_of_accepts
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (rd : Reads (Fr p) G₁) (ch : Challenges (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (hE : EnvOk E F) (hK : KeyOf (P := P) C F τ N vk)
    (hacc : Abs.Accepts E F vk τ ch inst pr V)
    (hrev : rd.evals = pr.evals)
    (hevlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (hx : ch.x = rd.x)
    (hy : rd.y = ch.y)
    (hβ : rd.beta = ch.β) (hγ : rd.gamma = ch.γ) (hθ : rd.theta = ch.θ)
    (htrash : rd.trash = ch.trash)
    (huser : (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).challenges = ch.user)
    (hlLimbs : (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).quotientLimbComs.toList =
      pr.limbs)
    (hcomPre : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s))) :
    ∃ qs,
      linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs ∧
      Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some (Abs.claimsOf qs) ∧
      qs.toList.map (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
        (queryShape vk F).map (fun s => s.1) ∧
      (∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
        kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
          decide (Midfall.Reference.Schedule.slotOf q1.commitment =
            Midfall.Reference.Schedule.slotOf q2.commitment)) ∧
      (∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
        Midfall.Reference.Schedule.slotOf q1.commitment =
          Midfall.Reference.Schedule.slotOf q2.commitment →
        Opening.refVal q1.commitment = Opening.refVal q2.commitment) ∧
      (∀ q ∈ qs.toList, Opening.LabelsCover q.commitment) ∧
      (Midfall.Proofs.Grouping.names Midfall.Reference.Schedule.slotOf qs.toList).Nodup ∧
      (∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms) := by
  have hbounds := advice_fixed_bounds_of_claims vk F ch.x pr V.linCom V.linEval hacc.queries
  obtain ⟨qs, hlin, hclaims, hseenPair, hslots, hpoints, hbeq, hcom, hlab, htot⟩ :=
    linearizeAt_ok_of_rows E F C N τ vk inst rd ch pr V hE hK hacc.identities
      hacc.denominators hbounds.1 hbounds.2 hacc.linCom hacc.linEval hrev hevlen hx hy hβ hγ hθ
      htrash huser hlLimbs hcomPre
  have hAbsQueries : Abs.claimsOf qs = V.queries :=
    Option.some.inj (hclaims.symm.trans hacc.queries)
  have hzipV := setsOf_zip_claims_nodup ((queryShape vk F).map (fun s => s.1))
    V.queries V.sets hacc.grouped
  have hVpoints : V.queries.map (fun c => c.1) =
      (queryShape vk F).map (fun s => vk.domain.rotateOmega rd.x s.2) := by
    rw [← hAbsQueries]
    simpa [Abs.claimsOf, hpoints]
  have hzip_shape : ((queryShape vk F).map (fun s => s.1)).zip
      ((queryShape vk F).map (fun s => vk.domain.rotateOmega rd.x s.2)) =
      (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega rd.x s.2)) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      rw [List.getElem_zip]
      simp
  have hnames_eq : Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList =
      (queryShape vk F).map (fun s => (s.1, vk.domain.rotateOmega rd.x s.2)) := by
    unfold Midfall.Proofs.Grouping.names
    exact hseenPair
  have hnd_names : (Midfall.Proofs.Grouping.names Schedule.slotOf qs.toList).Nodup := by
    rw [hVpoints, hzip_shape] at hzipV
    rw [hnames_eq]
    exact hzipV
  exact ⟨qs, hlin, hclaims, hslots, hbeq, hcom, hlab, hnd_names, htot⟩


private theorem evalsInnerProduct_go_ok
    (l : List (Array (Fr p) × Fr p)) (first : Array (Fr p)) :
    (∀ x ∈ l, first.size ≤ x.1.size) →
    ∀ acc : Array (Fr p), acc.size = first.size →
      ∃ res, evalsInnerProduct.go acc l = .ok res ∧ res.size = first.size := by
  induction l with
  | nil =>
    intro _ acc hacc
    refine ⟨acc, ?_, hacc⟩
    rw [evalsInnerProduct.go]
  | cons x rest ih =>
    intro hb acc hacc
    have hx := hb x (by simp)
    have hnot : ¬ x.1.size < acc.size := by omega
    rw [evalsInnerProduct.go, if_neg hnot]
    let summed : Array (Fr p) :=
      (List.zipWith (fun a b => a + b * x.2) acc.toList x.1.toList).toArray
    have hlen : (List.zipWith (fun a b => a + b * x.2) acc.toList x.1.toList).length = first.size := by
      rw [List.length_zipWith, Array.length_toList, Array.length_toList, hacc]
      exact Nat.min_eq_left hx
    have hsize : summed.size = first.size := by
      simpa [summed] using hlen
    obtain ⟨res, hres, hresSize⟩ := ih (fun y hy => hb y (by simp [hy])) summed hsize
    exact ⟨res, hres, hresSize⟩

private theorem evalsInnerProduct_ok_of_const
    (evs : Array (Array (Fr p))) (pw : List (Fr p))
    (hpos : 0 < evs.size)
    (hconst : ∀ a ∈ evs.toList, ∀ b ∈ evs.toList, a.size = b.size) :
    ∃ res, evalsInnerProduct evs pw = .ok res := by
  unfold evalsInnerProduct
  have h0 : evs[0]? = some (evs[0]'hpos) := Array.getElem?_eq_getElem hpos
  rw [h0]
  dsimp only
  have hfirst : evs[0]'hpos ∈ evs.toList := by
    simpa using Array.getElem_mem_toList (h := hpos)
  have hb : ∀ x ∈ List.zip evs.toList pw, (evs[0]'hpos).size ≤ x.1.size := by
    intro x hx
    have hmem := (List.of_mem_zip hx).1
    have := hconst x.1 hmem (evs[0]'hpos) hfirst
    omega
  have hacc : ((List.replicate (evs[0]'hpos).size (0 : Fr p)).toArray).size =
      (evs[0]'hpos).size := by simp
  obtain ⟨res, hres, -⟩ := evalsInnerProduct_go_ok (List.zip evs.toList pw)
    (evs[0]'hpos) hb ((List.replicate (evs[0]'hpos).size (0 : Fr p)).toArray) hacc
  exact ⟨res, hres⟩


private theorem evalsInnerProduct_result_size
    {evs : Array (Array (Fr p))} {pw : List (Fr p)} {res : Array (Fr p)}
    (h : evalsInnerProduct evs pw = .ok res) (hpos : 0 < evs.size) :
    res.size = (evs[0]'hpos).size := by
  unfold evalsInnerProduct at h
  rw [Array.getElem?_eq_getElem hpos] at h
  dsimp only at h
  have hgo := Midfall.Security.Opening.BuildQAux.go_sound _ _ res h
  simpa using hgo.1

private theorem buildQ_step_ok
    (ps : Array (Array (Fr p)))
    (st : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))))
    {cd : CD (Fr p) G₁}
    (hterm : ∃ terms, cd.commitment.asTerms = .ok terms)
    (hidx : cd.setIndex < ps.size)
    (hsz1 : st.1.size = ps.size) (hsz2 : st.2.size = ps.size)
    (heq : ∀ i < ps.size, (st.1.getD i #[]).size = (st.2.getD i #[]).size) :
    ∃ st', BuildQAux.step st cd = .ok st' ∧
      st'.1.size = ps.size ∧ st'.2.size = ps.size ∧
      (∀ i < ps.size, (st'.1.getD i #[]).size = (st'.2.getD i #[]).size) ∧
      ∀ s, (st'.2.getD s #[]).toList =
        (st.2.getD s #[]).toList ++ (if cd.setIndex = s then [cd.evals] else []) := by
  obtain ⟨terms, hterms⟩ := hterm
  have hi1 : cd.setIndex < st.1.size := by rw [hsz1]; exact hidx
  have hi2 : cd.setIndex < st.2.size := by rw [hsz2]; exact hidx
  let st' : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))) :=
    (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push
        (BuildQAux.msmOf cd terms)),
      arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals))
  refine ⟨st', ?_, ?_, ?_, ?_, ?_⟩
  · unfold BuildQAux.step
    rw [hterms]
    simp only [bind, Except.bind]
    rw [if_pos hi1]
    rfl
  · simp [st', BuildQAux.size_arraySetD, hsz1]
  · simp [st', BuildQAux.size_arraySetD, hsz2]
  · intro i hi
    simp only [st', BuildQAux.getD_arraySetD _ _ _ _ hi1,
      BuildQAux.getD_arraySetD _ _ _ _ hi2]
    by_cases hci : cd.setIndex = i
    · simp only [hci, if_true, Array.size_push]
      exact congrArg (· + 1) (heq i hi)
    · simp only [hci, if_false]
      exact heq i hi
  · intro s
    simp only [st', BuildQAux.getD_arraySetD _ _ _ _ hi2]
    by_cases hcs : cd.setIndex = s
    · simp only [hcs, if_true, Array.toList_push, List.append_assoc, List.singleton_append]
    · simp only [hcs, if_false, List.append_nil]

private theorem fold_buildQ_ok
    (ps : Array (Array (Fr p))) (l : List (CD (Fr p) G₁))
    (st : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))))
    (hterm : ∀ cd ∈ l, ∃ terms, cd.commitment.asTerms = .ok terms)
    (hidx : ∀ cd ∈ l, cd.setIndex < ps.size)
    (hsz1 : st.1.size = ps.size) (hsz2 : st.2.size = ps.size)
    (heq : ∀ i < ps.size, (st.1.getD i #[]).size = (st.2.getD i #[]).size) :
    ∃ st', l.foldlM BuildQAux.step st = .ok st' ∧
      st'.1.size = ps.size ∧ st'.2.size = ps.size ∧
      (∀ i < ps.size, (st'.1.getD i #[]).size = (st'.2.getD i #[]).size) ∧
      ∀ s, (st'.2.getD s #[]).toList =
        (st.2.getD s #[]).toList ++ (l.filter (fun cd => cd.setIndex == s)).map (·.evals) := by
  induction l generalizing st with
  | nil =>
    exact ⟨st, rfl, hsz1, hsz2, heq, fun s => by simp⟩
  | cons cd rest ih =>
    obtain ⟨st1, hstep, hs1, hs2, heq1, hget1⟩ :=
      buildQ_step_ok ps st (hterm cd (by simp)) (hidx cd (by simp)) hsz1 hsz2 heq
    obtain ⟨st2, hrest, hs1', hs2', heq2, hget2⟩ :=
      ih st1 (fun c hc => hterm c (by simp [hc])) (fun c hc => hidx c (by simp [hc]))
        hs1 hs2 heq1
    refine ⟨st2, ?_, hs1', hs2', heq2, fun s => ?_⟩
    · rw [List.foldlM_cons, hstep]
      simp only [bind, Except.bind]
      exact hrest
    · rw [hget2 s, hget1 s]
      by_cases hcs : cd.setIndex = s <;> simp [hcs]


private theorem buildQ_ok_of_grouping
    (F : Features) (fc : FieldConsts (Fr p)) (x1 : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) (cm : Array (CD (Fr p) G₁))
    (ps : Array (Array (Fr p)))
    (hG : Midfall.Proofs.Grouping.IsGrouping Schedule.slotOf qs.toList cm ps)
    (htot : ∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms) :
    ∃ qc qe pts,
      MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm ps = .ok (qc, qe, pts) ∧
      qe.size = ps.size ∧ pts.size = ps.size ∧
      (∀ i < ps.size, (pts.getD i #[]).size = (qe.getD i #[]).size) := by
  classical
  let key : CommitmentReference (Fr p) G₁ → Option CommitSlot := Schedule.slotOf
  let L := Midfall.Proofs.Grouping.names key qs.toList
  have hsetseq : cm.toList.map (fun cd => key cd.commitment) =
      Midfall.Proofs.Grouping.keys L := hG.keys
  have hterm : ∀ cd ∈ cm.toList, ∃ terms, cd.commitment.asTerms = .ok terms := by
    intro cd hcd
    obtain ⟨q, hq, hqcom⟩ := hG.src cd hcd
    obtain ⟨terms, hterms⟩ := htot q hq
    exact ⟨terms, by rw [hqcom]; exact hterms⟩
  have hidx : ∀ cd ∈ cm.toList, cd.setIndex < ps.size := by
    intro cd hcd
    have hk : key cd.commitment ∈ Midfall.Proofs.Grouping.keys L := by
      rw [← hsetseq]
      exact List.mem_map_of_mem hcd
    have hmem := Midfall.Proofs.Grouping.numbers_mem_sets hk
    have hidxlt : (Midfall.Proofs.Grouping.sets L).idxOf
        (Midfall.Proofs.Grouping.numbers L (key cd.commitment)) <
        (Midfall.Proofs.Grouping.sets L).length :=
      List.idxOf_lt_length_of_mem hmem
    rw [hG.index cd hcd, hG.size_eq]
    simpa [key, L] using hidxlt
  -- slot s contains at least one member
  have hset_nd : (Midfall.Proofs.Grouping.sets L).Nodup :=
    Midfall.Proofs.Grouping.firsts_nodup _
  have hslot_nonempty : ∀ s < ps.size,
      ∃ cd ∈ cm.toList, cd.setIndex = s := by
    intro s hs
    have hslen : s < (Midfall.Proofs.Grouping.sets L).length := by
      rw [← hG.size_eq]; exact hs
    let st : List ℕ := (Midfall.Proofs.Grouping.sets L)[s]'hslen
    have hstmem : st ∈ Midfall.Proofs.Grouping.sets L := List.getElem_mem hslen
    have hstfirst : st ∈ Midfall.Proofs.Grouping.firsts
        ((Midfall.Proofs.Grouping.keys L).map (Midfall.Proofs.Grouping.numbers L)) := by
      simpa [Midfall.Proofs.Grouping.sets] using hstmem
    have hstmap := (Midfall.Proofs.Grouping.mem_firsts).mp hstfirst
    obtain ⟨k, hk, hkst⟩ := List.mem_map.mp hstmap
    have hkimg : k ∈ cm.toList.map (fun cd => key cd.commitment) := by
      rw [hsetseq]; exact hk
    obtain ⟨cd, hcd, hcdk⟩ := List.mem_map.mp hkimg
    refine ⟨cd, hcd, ?_⟩
    rw [hG.index cd hcd]
    have hnum_eq : Midfall.Proofs.Grouping.numbers L (key cd.commitment) = st := by
      rw [hcdk]; exact hkst
    rw [hnum_eq]
    subst st
    exact hset_nd.idxOf_getElem s hslen
  -- all members of one slot have evaluations of the same size
  have hmem_size_eq : ∀ cd1 ∈ cm.toList, ∀ cd2 ∈ cm.toList,
      cd1.setIndex = cd2.setIndex → cd1.evals.size = cd2.evals.size := by
    intro cd1 hcd1 cd2 hcd2 hs
    rw [hG.size cd1 hcd1, hG.size cd2 hcd2]
    have hk1 : Midfall.Proofs.Grouping.numbers L (key cd1.commitment) ∈
        Midfall.Proofs.Grouping.sets L :=
      Midfall.Proofs.Grouping.numbers_mem_sets (by
        rw [← hsetseq]; exact List.mem_map_of_mem hcd1)
    have hk2 : Midfall.Proofs.Grouping.numbers L (key cd2.commitment) ∈
        Midfall.Proofs.Grouping.sets L :=
      Midfall.Proofs.Grouping.numbers_mem_sets (by
        rw [← hsetseq]; exact List.mem_map_of_mem hcd2)
    have hidx1 := hG.index cd1 hcd1
    have hidx2 := hG.index cd2 hcd2
    have hget := hidx1.symm.trans (hs.trans hidx2)
    have hge1 := Midfall.Proofs.Grouping.getD_idxOf (d := []) hk1
    have hge2 := Midfall.Proofs.Grouping.getD_idxOf (d := []) hk2
    have hget' : (Midfall.Proofs.Grouping.sets L).idxOf
        (Midfall.Proofs.Grouping.numbers L (key cd1.commitment)) =
        (Midfall.Proofs.Grouping.sets L).idxOf
        (Midfall.Proofs.Grouping.numbers L (key cd2.commitment)) := hidx1.symm.trans (hs.trans hidx2)
    -- compare getD at the same index
    calc (Midfall.Proofs.Grouping.numbers L (key cd1.commitment)).length
        = ((Midfall.Proofs.Grouping.sets L).getD
            ((Midfall.Proofs.Grouping.sets L).idxOf
              (Midfall.Proofs.Grouping.numbers L (key cd1.commitment))) []).length := by
            rw [hge1]
      _ = ((Midfall.Proofs.Grouping.sets L).getD
            ((Midfall.Proofs.Grouping.sets L).idxOf
              (Midfall.Proofs.Grouping.numbers L (key cd2.commitment))) []).length := by
            rw [hget']
      _ = (Midfall.Proofs.Grouping.numbers L (key cd2.commitment)).length := by
            rw [hge2]
  -- run the loop from empty slots
  let st0 : Array (Array (MSMKZG (Fr p) G₁)) × Array (Array (Array (Fr p))) :=
    (arrayReplicate ps.size (#[] : Array (MSMKZG (Fr p) G₁)),
     arrayReplicate ps.size (#[] : Array (Array (Fr p))))
  have hsz0_1 : st0.1.size = ps.size := by simp [st0, arrayReplicate]
  have hsz0_2 : st0.2.size = ps.size := by simp [st0, arrayReplicate]
  have hget0_1 : ∀ i, st0.1.getD i #[] = #[] := fun i => by
    simpa [st0] using (BuildQAux.getD_replicate (A := MSMKZG (Fr p) G₁) ps.size i)
  have hget0_2 : ∀ i, st0.2.getD i #[] = #[] := fun i => by
    simpa [st0] using (BuildQAux.getD_replicate (A := Array (Fr p)) ps.size i)
  have heq0 : ∀ i < ps.size, (st0.1.getD i #[]).size = (st0.2.getD i #[]).size := by
    intro i hi
    rw [hget0_1 i, hget0_2 i]
    rfl
  obtain ⟨st', hfold, hsz1, hsz2, heq, hget⟩ :=
    fold_buildQ_ok ps cm.toList st0 hterm hidx hsz0_1 hsz0_2 heq0
  simp only [hget0_2, Array.toList_empty, List.nil_append] at hget
  -- powers list and its length
  let n : ℕ := (st'.1.toList.map fun v => v.size).foldl (init := 0) max
  have hsize_lists : st'.1.toList.map (fun v => v.size) =
      st'.2.toList.map (fun v => v.size) := by
    apply List.ext_getElem
    · simp [hsz1, hsz2]
    · intro i h1 h2
      have hi : i < ps.size := by
        have := h2
        simp only [List.length_map, Array.length_toList, hsz2] at this
        exact this
      simp only [List.getElem_map]
      have hi1 : i < st'.1.size := by rw [hsz1]; exact hi
      have hi2 : i < st'.2.size := by rw [hsz2]; exact hi
      have e1 : st'.1.toList[i] = st'.1.getD i #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi1, Option.getD_some]
        rfl
      have e2 : st'.2.toList[i] = st'.2.getD i #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some]
        rfl
      rw [e1, e2]
      exact heq i hi
  have hmax : n = (st'.2.toList.map fun v => v.size).foldl (init := 0) max := by
    simp [n, hsize_lists]
  have hguard : n ≥ (st'.2.toList.map fun v => v.size).foldl (init := 0) max := by
    rw [← hmax]
  let pw : List (Fr p) := (List.range n).map fun j => Opening.weight F fc x1 j
  have hpow_eq : (if F.truncatedChallenges then truncatedPowers fc.numBits x1 n
      else powers x1 n) = pw := by
    simpa [pw] using BuildQAux.weights_list F fc x1 n
  have hmapM : ∃ E, st'.2.toList.mapM (fun evs => evalsInnerProduct evs pw) = .ok E := by
    apply except_mapM_ok_of_forall_exists
    intro evs hevs
    obtain ⟨i, hi, heq_i⟩ := List.mem_iff_getElem.mp hevs
    have hi_ps : i < ps.size := by
      have := hi
      simp only [Array.length_toList, hsz2] at this
      exact this
    have hi2 : i < st'.2.size := by rw [hsz2]; exact hi_ps
    have hgetD_eq : evs = st'.2.getD i #[] := by
      rw [← heq_i]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi2, Option.getD_some]
      rfl
    subst hgetD_eq
    obtain ⟨cd0, hcd0, hcd0idx⟩ := hslot_nonempty i hi_ps
    have hmem_nonempty : (cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals) ≠ [] := by
      intro hnil
      have hmemmap : cd0.evals ∈ (cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals) := by
        apply List.mem_map.mpr
        refine ⟨cd0, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨hcd0, by simp [hcd0idx]⟩
      rw [hnil] at hmemmap
      exact List.not_mem_nil hmemmap
    have hget_i : (st'.2.getD i #[]).toList =
        (cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals) := by
      simpa using hget i
    have hpos : 0 < (st'.2.getD i #[]).size := by
      have hlen : (st'.2.getD i #[]).toList.length = 
          ((cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals)).length := by
        rw [hget_i]
      have hposlen : 0 < ((cm.toList.filter (fun cd => cd.setIndex == i)).map (·.evals)).length :=
        List.length_pos_iff_ne_nil.mpr hmem_nonempty
      have := congrArg List.length hget_i
      rw [Array.length_toList] at this
      omega
    have hconst : ∀ a ∈ (st'.2.getD i #[]).toList, ∀ b ∈ (st'.2.getD i #[]).toList,
        a.size = b.size := by
      intro a ha b hb
      rw [hget_i] at ha hb
      obtain ⟨cda, hcda, rfl⟩ := List.mem_map.mp ha
      obtain ⟨cdb, hcdb, rfl⟩ := List.mem_map.mp hb
      rw [List.mem_filter] at hcda hcdb
      have h1 : cda.setIndex = i := by simpa using hcda.2
      have h2 : cdb.setIndex = i := by simpa using hcdb.2
      exact hmem_size_eq cda hcda.1 cdb hcdb.1 (h1.trans h2.symm)
    exact evalsInnerProduct_ok_of_const (st'.2.getD i #[]) pw hpos hconst
  obtain ⟨E, hE⟩ := hmapM
  -- final reordering
  let qc := ((setOrder ps).filterMap fun i =>
    (st'.1.map fun msms => msmInnerProduct msms ((List.range n).map
      fun j => Opening.weight F fc x1 j).toArray)[i]?).toArray
  let qe := ((setOrder ps).filterMap fun i => E.toArray[i]?).toArray
  let pts := ((setOrder ps).filterMap fun i => ps[i]?).toArray
  refine ⟨qc, qe, pts, ?_, ?_, ?_, ?_⟩
  -- buildQ run
  · unfold MultiPrepare.buildQ
    extract_lets stp order perm
    have hstep : stp = BuildQAux.step := by
      funext st cd
      obtain ⟨lab, com, si, pi, ev⟩ := cd
      cases com <;> rfl
    have hperm : ∀ {α : Type} (xs : Array α),
        perm xs = ((setOrder ps).filterMap fun i => xs[i]?).toArray := fun _ => rfl
    have hcond : List.foldl max 0 (List.map (fun v => v.size) st'.1.toList) ≥
        List.foldl max 0 (List.map (fun v => v.size) st'.2.toList) := by
      change n ≥ List.foldl max 0 (List.map (fun v => v.size) st'.2.toList)
      rw [← hmax]
    rw [hstep, hfold]
    simp only [bind, Except.bind, hcond, ↓reduceIte]
    have hM : List.mapM (fun evs =>
        evalsInnerProduct evs (if F.truncatedChallenges then
          truncatedPowers fc.numBits x1 n else powers x1 n)) st'.2.toList = .ok E := by
      rw [hpow_eq]
      exact hE
    rw [hM]
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩
    · have hpow_inline : (if F.truncatedChallenges then
          truncatedPowers fc.numBits x1
            (List.foldl max 0 (List.map (fun v => v.size) st'.1.toList))
        else powers x1
            (List.foldl max 0 (List.map (fun v => v.size) st'.1.toList))) =
          (List.range n).map (fun j => Opening.weight F fc x1 j) := by
        simpa [n] using hpow_eq
      simp [qc, hperm, hpow_inline]
    · simp [qe, pts, hperm]
    · simp [pts, hperm]
  · have hElen : E.length = ps.size := by
      calc E.length = st'.2.toList.length :=
            (Midfall.Security.Opening.BuildQAux.mapM_sound hE).length_eq.symm
        _ = ps.size := by rw [Array.length_toList, hsz2]
    simpa [qe] using (Midfall.Security.Opening.BuildQAux.perm_spec ps E.toArray
      (by simp [hElen]) #[]).1
  · simpa [pts] using (Midfall.Security.Opening.BuildQAux.perm_spec ps ps rfl #[]).1
  · intro i hi
    have hElen : E.length = ps.size := by
      calc E.length = st'.2.toList.length :=
            (Midfall.Security.Opening.BuildQAux.mapM_sound hE).length_eq.symm
        _ = ps.size := by rw [Array.length_toList, hsz2]
    have hpermE := (Midfall.Security.Opening.BuildQAux.perm_spec ps E.toArray
      (by simp [hElen]) #[]).2 i hi
    have hpermP := (Midfall.Security.Opening.BuildQAux.perm_spec ps ps rfl #[]).2 i hi
    have hqes : qe.getD i #[] = E.toArray.getD ((setOrder ps).getD i 0) #[] := by
      simpa [qe, Array.getD_eq_getD_getElem?] using hpermE
    have hpts : pts.getD i #[] = ps.getD ((setOrder ps).getD i 0) #[] := by
      simpa [pts, Array.getD_eq_getD_getElem?] using hpermP
    rw [hqes, hpts]
    set s := (setOrder ps).getD i 0
    have hs : s < ps.size := Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi
    have hsE : s < E.length := by rw [hElen]; exact hs
    have hsToList : s < st'.2.toList.length := by
      rw [Array.length_toList, hsz2]; exact hs
    have hrel := (Midfall.Security.Opening.BuildQAux.mapM_sound hE).get hsToList hsE
    -- the slot s is nonempty
    obtain ⟨cd0, hcd0, hcd0idx⟩ := hslot_nonempty s hs
    have hmem_ne : (cm.toList.filter (fun cd => cd.setIndex == s)).map (·.evals) ≠ [] := by
      intro hnil
      have hmem : cd0.evals ∈ (cm.toList.filter (fun cd => cd.setIndex == s)).map (·.evals) := by
        apply List.mem_map.mpr
        refine ⟨cd0, ?_, rfl⟩
        rw [List.mem_filter]
        exact ⟨hcd0, by simp [hcd0idx]⟩
      rw [hnil] at hmem
      exact List.not_mem_nil hmem
    -- slot as an array
    have hslot_arr : st'.2.toList.get ⟨s, hsToList⟩ = st'.2.getD s #[] := by
      simp [Array.getD_eq_getD_getElem?, List.get_eq_getElem, Array.getElem?_eq_getElem
        (by rw [hsz2]; exact hs)]
    have hslot_toList : (st'.2.toList.get ⟨s, hsToList⟩).toList =
        (cm.toList.filter (fun cd => cd.setIndex == s)).map (·.evals) := by
      rw [hslot_arr]
      exact hget s
    have hslot_ne : (st'.2.toList.get ⟨s, hsToList⟩).toList ≠ [] := by
      rw [hslot_toList]
      exact hmem_ne
    have hslot_pos : 0 < (st'.2.toList.get ⟨s, hsToList⟩).size := by
      rw [← Array.length_toList]
      exact List.length_pos_iff_ne_nil.mpr hslot_ne
    -- any member's evaluations have the size of point set s
    have hslot_eval_size : ∀ cd ∈ cm.toList, cd.setIndex = s →
        cd.evals.size = (ps.getD s #[]).size := by
      intro cd hcd hcds
      have hkeymem : key cd.commitment ∈ Midfall.Proofs.Grouping.keys L := by
        rw [← hsetseq]
        exact List.mem_map_of_mem hcd
      have hnums := Midfall.Proofs.Grouping.numbers_mem_sets hkeymem
      have hidx_eq : s = (Midfall.Proofs.Grouping.sets L).idxOf
          (Midfall.Proofs.Grouping.numbers L (key cd.commitment)) := by
        rw [← hcds, hG.index cd hcd]
      have hgetset : (Midfall.Proofs.Grouping.sets L).getD s [] =
          Midfall.Proofs.Grouping.numbers L (key cd.commitment) := by
        rw [hidx_eq]
        exact Midfall.Proofs.Grouping.getD_idxOf (d := []) hnums
      have hps_size : (ps.getD s #[]).size =
          (Midfall.Proofs.Grouping.groupPoints L s).length := by
        rw [show ps.getD s #[] =
          (Midfall.Proofs.Grouping.groupPoints L s).toArray from hG.getD s]
        simp
      rw [hps_size, Midfall.Proofs.Grouping.groupPoints_length, hgetset]
      simpa [key, L] using hG.size cd hcd
    -- size of the first evaluation vector in the slot
    have hfirst_mem : (st'.2.toList.get ⟨s, hsToList⟩)[0]'hslot_pos ∈
        (st'.2.toList.get ⟨s, hsToList⟩).toList :=
      Array.getElem_mem_toList (h := hslot_pos)
    rw [hslot_toList] at hfirst_mem
    obtain ⟨cdf, hcdf_mem, hcdf_eq⟩ := List.mem_map.mp hfirst_mem
    rw [List.mem_filter] at hcdf_mem
    have hcdfs : cdf.setIndex = s := by simpa using hcdf_mem.2
    have hfirst_size : ((st'.2.toList.get ⟨s, hsToList⟩)[0]'hslot_pos).size =
        (ps.getD s #[]).size := by
      rw [← hcdf_eq]
      exact hslot_eval_size cdf hcdf_mem.1 hcdfs
    have hres_size : (E.get ⟨s, hsE⟩).size = (ps.getD s #[]).size := by
      rw [evalsInnerProduct_result_size hrel hslot_pos, hfirst_size]
    have hEget : E.toArray.getD s #[] = E.get ⟨s, hsE⟩ := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simpa using hsE)]
      simp [List.get_eq_getElem]
    rw [hEget]
    exact hres_size.symm


private theorem list_prod_ne_zero {l : List (Fr p)} (h : ∀ x ∈ l, x ≠ 0) : l.prod ≠ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
      rw [List.prod_cons]
      exact mul_ne_zero (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

private theorem fEval_step_ok (points evals : Array (Fr p)) (x2 x3 proofEval acc : Fr p)
    (hsize : points.size = evals.size) (hnd : points.toList.Nodup)
    (hfresh : x3 ∉ points.toList) :
    ∃ res, (do
      let rPoly ← lagrangeInterpolate points evals
      let rEval ← evalPolynomial numThreads rPoly x3
      let den := points.foldl (init := 1) fun a q => a * (x3 - q)
      match invert den with
      | none => throw (Fault.panic "proofs/src/poly/kzg/mod.rs:479")
      | some denInv => pure (acc * x2 + (proofEval - rEval) * denInv)) = .ok res := by
  have hlag_ex : ∃ c, lagrangeInterpolate points evals = .ok c := by
    rcases Nat.eq_zero_or_pos points.size with h0 | hn
    · have hp0 : points = #[] := Array.eq_empty_of_size_eq_zero h0
      have he0 : evals = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      subst hp0; subst he0
      refine ⟨#[], ?_⟩
      simp [lagrangeInterpolate, lagrangeGo, batchInvert, lagrangeReshape]
    · let ptFn : ℕ → Fr p := fun k => points.getD k 0
      let evFn : ℕ → Fr p := fun k => evals.getD k 0
      have hp_eq : ((List.range points.size).map ptFn).toArray = points :=
        interp_array_eq_range points
      have he_eq : ((List.range points.size).map evFn).toArray = evals := by
        rw [hsize]
        exact interp_array_eq_range evals
      have hp_list : (List.range points.size).map ptFn = points.toList := by
        have := congrArg Array.toList hp_eq
        simpa using this
      have hd : ((List.range points.size).map ptFn).Nodup := by
        rw [hp_list]; exact hnd
      obtain ⟨c, hlag, -⟩ := Midfall.Proofs.Algebra.interp_eval points.size hn ptFn evFn x3 hd
      refine ⟨c, ?_⟩
      rw [hp_eq, he_eq] at hlag
      exact hlag
  obtain ⟨c, hlag⟩ := hlag_ex
  have hden_ne : points.foldl (fun a q => a * (x3 - q)) 1 ≠ 0 := by
    rw [← Array.foldl_toList, fEval_foldl_den, one_mul]
    apply list_prod_ne_zero
    intro y hy
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hy
    exact sub_ne_zero.mpr (fun h => hfresh (h ▸ hq))
  have hinv : invert (points.foldl (fun a q => a * (x3 - q)) 1) =
      some (points.foldl (fun a q => a * (x3 - q)) 1)⁻¹ := by
    simp [invert, hden_ne]
  obtain ⟨rEval, heval⟩ : ∃ y, evalPolynomial numThreads c x3 = .ok y := by
    rcases Nat.eq_zero_or_pos points.size with h0 | hn
    · have hp0 : points = #[] := Array.eq_empty_of_size_eq_zero h0
      have he0 : evals = #[] := Array.eq_empty_of_size_eq_zero (by omega)
      subst hp0; subst he0
      have hlag0 : lagrangeInterpolate (#[] : Array (Fr p)) (#[] : Array (Fr p)) =
          (Except.ok (#[] : Array (Fr p)) : Except Fault (Array (Fr p))) := by
        simp [lagrangeInterpolate, lagrangeGo, batchInvert, lagrangeReshape]
      have hc : c = #[] := Except.ok.inj (hlag.symm.trans hlag0)
      subst hc
      exact ⟨0, by simp [evalPolynomial, evaluate, numThreads, pure, Except.pure]⟩
    · let ptFn : ℕ → Fr p := fun k => points.getD k 0
      let evFn : ℕ → Fr p := fun k => evals.getD k 0
      have hp_eq : ((List.range points.size).map ptFn).toArray = points :=
        interp_array_eq_range points
      have he_eq : ((List.range points.size).map evFn).toArray = evals := by
        rw [hsize]
        exact interp_array_eq_range evals
      have hp_list : (List.range points.size).map ptFn = points.toList := by
        have := congrArg Array.toList hp_eq
        simpa using this
      have hd : ((List.range points.size).map ptFn).Nodup := by
        rw [hp_list]; exact hnd
      obtain ⟨c', hlag', heval'⟩ :=
        Midfall.Proofs.Algebra.interp_eval points.size hn ptFn evFn x3 hd
      rw [hp_eq, he_eq] at hlag'
      have hc : c' = c := Except.ok.inj (hlag'.symm.trans hlag)
      subst hc
      exact ⟨_, by simpa [numThreads] using heval'⟩
  refine ⟨acc * x2 + (proofEval - rEval) *
      (points.foldl (fun a q => a * (x3 - q)) 1)⁻¹, ?_⟩
  simp only [hlag, heval, bind, Except.bind, hinv, pure, Except.pure]

private theorem fEval_ok_of_arrays
    (pts qe : Array (Array (Fr p))) (us : List (Fr p)) (x2 x3 : Fr p)
    (hq : qe.size = pts.size) (hu : us.length = pts.size)
    (hnd : ∀ i < pts.size, (pts.getD i #[]).toList.Nodup)
    (hsize : ∀ i < pts.size, (pts.getD i #[]).size = (qe.getD i #[]).size)
    (hfresh : ∀ i < pts.size, x3 ∉ (pts.getD i #[]).toList) :
    ∃ fe, MultiPrepare.fEval pts qe us x2 x3 = .ok fe := by
  unfold MultiPrepare.fEval
  obtain ⟨res, hres⟩ := foldlM_except_ok_of_step_exists
    (F := fun acc (x : (Array (Fr p) × Array (Fr p)) × Fr p) =>
      do
        let rPoly ← lagrangeInterpolate x.1.1 x.1.2
        let rEval ← evalPolynomial numThreads rPoly x3
        let den := x.1.1.foldl (init := 1) fun a q => a * (x3 - q)
        match invert den with
        | none => throw (Fault.panic "proofs/src/poly/kzg/mod.rs:479")
        | some denInv => pure (acc * x2 + (x.2 - rEval) * denInv))
    (l := (((pts.toList.zip qe.toList).zip us).reverse)) (init := 0) (by
      intro pre x hx
      rw [List.mem_reverse] at hx
      rcases x with ⟨⟨points, evals⟩, proofEval⟩
      obtain ⟨k, hk, hgetk⟩ := List.mem_iff_getElem.mp hx
      have hk' : k < pts.size := by
        have hlen := hk
        simp only [List.length_zip, Array.length_toList, hq, hu] at hlen
        omega
      have hkq : k < qe.size := by omega
      have hpk : k < pts.toList.length := by simpa using hk'
      have hqk : k < qe.toList.length := by simpa using hkq
      have huk : k < us.length := by rw [hu]; exact hk'
      have hget : ((pts.toList.zip qe.toList).zip us)[k]'hk =
          ((pts[k]'hk', qe[k]'hkq), us[k]'huk) := by
        rw [List.getElem_zip]
        rw [List.getElem_zip]
        simp only [Array.getElem_toList]
      have hgetD : ((pts.getD k #[], qe.getD k #[]), us.getD k 0) =
          ((pts[k]'hk', qe[k]'hkq), us[k]'huk) := by
        simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD,
          Array.getElem?_eq_getElem hk', Array.getElem?_eq_getElem hkq,
          List.getElem?_eq_getElem huk]
      have hxval : ((points, evals), proofEval) =
          ((pts.getD k #[], qe.getD k #[]), us.getD k 0) := by
        rw [← hgetk, hget, hgetD.symm]
      have hpt : points = pts.getD k #[] :=
        congrArg (fun z : (Array (Fr p) × Array (Fr p)) × Fr p => z.1.1) hxval
      have hev : evals = qe.getD k #[] :=
        congrArg (fun z : (Array (Fr p) × Array (Fr p)) × Fr p => z.1.2) hxval
      have hpe : proofEval = us.getD k 0 :=
        congrArg (fun z : (Array (Fr p) × Array (Fr p)) × Fr p => z.2) hxval
      subst hpt
      subst hev
      subst hpe
      exact fEval_step_ok (pts.getD k #[]) (qe.getD k #[]) x2 x3 (us.getD k 0) pre
        (hsize k hk') (hnd k hk') (hfresh k hk'))
  exact ⟨res, hres⟩


private theorem finalCom_ok (F : Features) (fc : FieldConsts (Fr p)) (x4 : Fr p)
    (qc : Array (MSMKZG (Fr p) G₁)) (fCom : G₁)
    (hw : ∀ m ∈ qc.toList, m.Wf) :
    ∃ C, MultiPrepare.finalCom F fc qc fCom x4 = .ok C ∧ C.Wf := by
  let fm : MSMKZG (Fr p) G₁ := MSMKZG.appendTerm MSMKZG.init 1 fCom .noLabel
  have hfmw : fm.Wf := ⟨rfl, rfl⟩
  unfold MultiPrepare.finalCom
  cases hb : F.truncatedChallenges
  · simp only [hb, Bool.false_eq_true, ↓reduceIte, pure, Except.pure]
    let ps : List (Fr p) := powers x4 (qc.size + 1)
    let C := msmInnerProduct (qc.toList ++ [fm]).toArray ps.toArray
    refine ⟨C, rfl, ?_⟩
    have hw' : ∀ m ∈ (qc.toList ++ [fm]).toArray.toList, m.Wf := by
      intro m hm
      simp only [List.toList_toArray, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hw m hm
      · rw [List.mem_singleton] at hm
        subst hm
        exact hfmw
    exact (msmInnerProduct_eval _ _ hw').1
  · simp only [hb, ↓reduceIte]
    obtain ⟨l', hcoll, hl'w, -⟩ := final_collapseSkip1_ok qc.toList hw
    rw [hcoll]
    simp only [bind, Except.bind, pure, Except.pure]
    let ps : List (Fr p) := truncatedPowers fc.numBits x4 (qc.size + 1)
    let C := msmInnerProduct (l' ++ [fm]).toArray ps.toArray
    refine ⟨C, rfl, ?_⟩
    have hw' : ∀ m ∈ (l' ++ [fm]).toArray.toList, m.Wf := by
      intro m hm
      simp only [List.toList_toArray, List.mem_append] at hm
      rcases hm with hm | hm
      · exact hl'w m hm
      · rw [List.mem_singleton] at hm
        subst hm
        exact hfmw
    exact (msmInnerProduct_eval _ _ hw').1

private theorem vCalc_ok (F : Features) (fc : FieldConsts (Fr p))
    (us : List (Fr p)) (fe x4 : Fr p) :
    ∃ v, MultiPrepare.vCalc F fc us fe x4 = .ok v := by
  let evs : List (Fr p) := us ++ [fe]
  let ps : List (Fr p) :=
    if F.truncatedChallenges then truncatedPowers fc.numBits x4 (us ++ [fe]).toArray.size
    else powers x4 (us ++ [fe]).toArray.size
  have hto : (us ++ [fe]).toArray.size = (us ++ [fe]).length := by simp
  have hps : ps.length = (us ++ [fe]).length := by
    simp only [ps, final_powers_eq, List.length_map, List.length_range, hto]
  have hne : (List.zip (us ++ [fe]) ps).map (fun (a, b) => a * b) ≠ [] := by
    intro hnil
    have hlen := congrArg List.length hnil
    simp only [List.length_map, List.length_zip, List.length_nil] at hlen
    have hev : 0 < (us ++ [fe]).length := by simp
    have hmin : min (us ++ [fe]).length ps.length = (us ++ [fe]).length := by
      rw [hps]; exact Nat.min_self _
    omega
  have hne' : (List.zip (us ++ [fe])
      (if F.truncatedChallenges then truncatedPowers fc.numBits x4 (us ++ [fe]).toArray.size
       else powers x4 (us ++ [fe]).toArray.size)).map (fun x : Fr p × Fr p => x.1 * x.2) ≠ [] := by
    simpa [ps] using hne
  unfold MultiPrepare.vCalc innerProduct
  dsimp only
  cases hmap : (List.zip (us ++ [fe])
      (if F.truncatedChallenges then truncatedPowers fc.numBits x4 (us ++ [fe]).toArray.size
       else powers x4 (us ++ [fe]).toArray.size)).map (fun x : Fr p × Fr p => x.1 * x.2) with
  | nil => exact absurd hmap hne'
  | cons t rest =>
      exact ⟨rest.foldl (fun acc x => acc + x) t, rfl⟩


private theorem abs_comValue_eq_refVal (com : CommitmentReference (Fr p) G₁) :
    Abs.comValue com = Opening.refVal com := by
  cases com with
  | onePiece _ c => rfl
  | linear pts scs _ =>
      show msm scs.toList pts.toList = msmSpecific scs pts
      rw [msmSpecific_eq_prod]
      rfl

set_option maxHeartbeats 2000000 in
theorem opening_ok_of_rows
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (rd : Reads (Fr p) G₁) (ch : Challenges (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (t₁ : Transcript)
    (hE : EnvOk E F) (hK : KeyOf (P := P) C F τ N vk)
    (hqueries : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some V.queries)
    (hlinComRow : V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids)
    (hgrouped : Formulas.setsOf ((queryShape vk F).map (·.1)) V.queries = some V.sets)
    (hx3Fresh : ∀ S ∈ V.sets, ∀ s ∈ S.1, ch.x3 ≠ s)
    (hclaims : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some (Abs.claimsOf qs))
    (hslots : qs.toList.map (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
      (queryShape vk F).map (fun s => s.1))
    (hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (Midfall.Reference.Schedule.slotOf q1.commitment =
          Midfall.Reference.Schedule.slotOf q2.commitment))
    (hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment =
        Midfall.Reference.Schedule.slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment)
    (hlab : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment)
    (hnd : (Midfall.Proofs.Grouping.names Midfall.Reference.Schedule.slotOf qs.toList).Nodup)
    (htot : ∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms)
    (S : OpenSteps E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd t₁)
    (hx3cut : (if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3) = ch.x3) :
    ∃ g t₂, openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () := by
  classical
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  let L := Midfall.Proofs.Grouping.names Midfall.Reference.Schedule.slotOf qs.toList
  -- grouping and batching
  obtain ⟨cm, ps, hgroup, hG⟩ :=
    Midfall.Proofs.Grouping.grouping_ok (eqC := kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ))
      (key := Midfall.Reference.Schedule.slotOf) hbeq hnd
  obtain ⟨qc, qe, pts, hbuild, hqeSize, hptsSize, hsize_pts⟩ :=
    buildQ_ok_of_grouping (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      F E.field rd.x1 qs cm ps hG htot
  have hlab_cm : ∀ cd ∈ cm.toList, Opening.LabelsCover cd.commitment := by
    intro cd hcd
    obtain ⟨q, hq, hqc⟩ := hG.src cd hcd
    rw [hqc]
    exact hlab q hq
  have hbs := Opening.buildQ_sound F E.field rd.x1 cm ps qc qe pts hbuild hlab_cm
  obtain ⟨hqcSize, hqeSizeB, hptsSizeB, hbi⟩ := hbs
  have hqcWf : ∀ m ∈ qc.toList, m.Wf := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hm
    have hk' : k < ps.size := by simpa [hqcSize] using hk
    have hkq : k < qc.size := by simpa [hqcSize] using hk
    have hkList : k < qc.toList.length := by simpa using hkq
    have hget : qc.getD k MSMKZG.init = qc.toList[k] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hkq]
      rw [Array.getElem_toList (h := hkList)]
      simp
    have hwf := (hbi k hk').2.1
    simpa [hget] using hwf
  -- point set count and abstract sets
  have hAbsV : Abs.claimsOf qs = V.queries :=
    Option.some.inj (hclaims.symm.trans hqueries)
  have hAbsQueries : (qs.toList.map fun q =>
      (q.point, Opening.refVal q.commitment, q.eval)) = Abs.claimsOf qs := by
    simp [Abs.claimsOf, abs_comValue_eq_refVal]
  have hsets_group : Formulas.setsOf
      (qs.toList.map fun q => Midfall.Reference.Schedule.slotOf q.commitment)
      (qs.toList.map fun q => (q.point, Opening.refVal q.commitment, q.eval)) =
      some (Opening.groupingSets cm ps) :=
    Opening.grouping_setsOf qs cm ps hgroup hbeq hcom
  have hsets_abs : Formulas.setsOf ((queryShape vk F).map fun s => s.1)
      (Abs.claimsOf qs) = some (Opening.groupingSets cm ps) := by
    rw [← hslots, ← hAbsQueries]
    exact hsets_group
  have hVgrp : Formulas.setsOf ((queryShape vk F).map fun s => s.1)
      (Abs.claimsOf qs) = some V.sets := by
    rw [hAbsV]
    exact hgrouped
  have hVsets : V.sets = Opening.groupingSets cm ps :=
    Option.some.inj (hVgrp.symm.trans hsets_abs)
  have hVlen := setsOf_length_eq_pointSetCount (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    vk F ch.x ch.y pr.limbs V.ids pr V.linCom V.linEval V.queries V.sets
    hqueries hlinComRow hgrouped hK.shape.pointSets
  have hpsSize : ps.size = pointSetCount vk F := by
    rw [← hVlen, hVsets]
    simp [Opening.groupingSets]
  -- point sets of the grouping have distinct points
  have hps_nodup : ∀ s < ps.size, (ps.getD s #[]).toList.Nodup := by
    intro s hs
    have hs_ord : s ∈ Midfall.Proofs.Grouping.order L := by
      rw [Midfall.Proofs.Grouping.mem_order]
      have : s < (Midfall.Proofs.Grouping.sets L).length := by
        rw [← hG.size_eq]; exact hs
      exact this
    obtain ⟨e, he, hk, hpt⟩ := Midfall.Proofs.Grouping.group_nonempty (L := L) hs_ord
    have hgp : (Midfall.Proofs.Grouping.groupPoints L s).Nodup :=
      (Midfall.Proofs.Grouping.groupPoints_of_key hnd hk).1
    have hget : ps.getD s #[] = (Midfall.Proofs.Grouping.groupPoints L s).toArray :=
      hG.getD s
    rw [hget]
    simpa using hgp
  -- buildQ output point sets have distinct points
  have hpts_nd : ∀ i < pts.size, (pts.getD i #[]).toList.Nodup := by
    intro i hi
    have hi_ps : i < ps.size := by rwa [hptsSize] at hi
    have hrel := hbi i hi_ps
    rw [hrel.1]
    exact hps_nodup ((Midfall.Security.Opening.setOrder ps).getD i 0) (Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi_ps)
  -- and avoid x3
  let x3 : Fr p := if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3
  have hx3eq : x3 = ch.x3 := hx3cut
  have hpts_fresh : ∀ i < pts.size, x3 ∉ (pts.getD i #[]).toList := by
    intro i hi
    have hi_ps : i < ps.size := by rwa [hptsSize] at hi
    have hrel := hbi i hi_ps
    set s := (Midfall.Security.Opening.setOrder ps).getD i 0
    have hs : s < ps.size := Midfall.Security.Opening.BuildQAux.setOrder_getD_lt ps hi_ps
    have hS_in : ((ps.getD s #[]).toList,
        (Opening.members cm s).map fun cd => (Opening.refVal cd.commitment, cd.evals.toList)) ∈
        V.sets := by
      rw [hVsets]
      unfold Opening.groupingSets
      apply List.mem_map.mpr
      have hs_mem : s ∈ Midfall.Security.Opening.setOrder ps :=
        (Midfall.Security.Opening.BuildQAux.setOrder_perm ps).mem_iff.mpr (List.mem_range.mpr hs)
      have hi_lt : (Midfall.Security.Opening.setOrder ps).idxOf s < (Midfall.Security.Opening.setOrder ps).length :=
        List.idxOf_lt_length_of_mem hs_mem
      have hi_pos : (Midfall.Security.Opening.setOrder ps).idxOf s < ps.size := by
        rwa [Midfall.Security.Opening.BuildQAux.setOrder_length] at hi_lt
      refine ⟨(Midfall.Security.Opening.setOrder ps).idxOf s, List.mem_range.mpr hi_pos, ?_⟩
      have hgetD : (Midfall.Security.Opening.setOrder ps).getD
          ((Midfall.Security.Opening.setOrder ps).idxOf s) 0 = s :=
        Midfall.Proofs.Grouping.getD_idxOf (d := 0) hs_mem
      dsimp only
      rw [hgetD]
    have hnot := hx3Fresh _ hS_in
    intro hmem
    rw [hrel.1] at hmem
    rw [hx3eq] at hmem
    exact (hnot ch.x3 hmem) rfl
  -- phase A
  let mkA : (Array (MSMKZG (Fr p) G₁) × Array (Array (Fr p)) × Array (Array (Fr p))) →
      MultiPrepare.PhaseA (Fr p) G₁ := fun r2 =>
    { x1 := rd.x1, x2 := rd.x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 }
  let a : MultiPrepare.PhaseA (Fr p) G₁ := mkA (qc, qe, pts)
  have hAsize : a.qEvalSets.size = pointSetCount vk F := by
    change qe.size = pointSetCount vk F
    rw [hqeSize, hpsSize]
  have hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      .ok (a, S.a2) := by
    rw [Midfall.Security.Abstract.phaseA_run_steps E F vk P0 rd t₁ S qs]
    rw [lift_bind_run]
    rw [hgroup]
    dsimp only
    change ((StateT.lift (MultiPrepare.buildQ F E.field rd.x1 cm ps) >>=
      fun r2 => pure (mkA r2)).run S.a2 = .ok (a, S.a2))
    rw [lift_bind_run]
    rw [hbuild]
    dsimp only
    rw [Midfall.Security.Abstract.stateT_pure_run]
  -- phase B
  have hqEvalsLen : rd.qEvals.length = pointSetCount vk F := by
    have h := Midfall.Security.Abstract.tm_mapM_length
      (f := fun _ => tmRead (hashableFr (p := p))) S.qEvals
    simpa using h
  have hu : rd.qEvals.length = pts.size := by
    rw [hqEvalsLen, ← hpsSize, ← hptsSize]
  have hsize_pts' : ∀ i < pts.size, (pts.getD i #[]).size = (qe.getD i #[]).size := by
    intro i hi
    exact hsize_pts i (by rwa [hptsSize] at hi)
  obtain ⟨fe, hfe⟩ := fEval_ok_of_arrays pts qe rd.qEvals rd.x2 x3
    (by rw [hqeSize, hptsSize]) hu hpts_nd hsize_pts' hpts_fresh
  let mkB : Fr p → MultiPrepare.PhaseB (Fr p) G₁ := fun fEval =>
    { fCom := rd.ptNamed P0 .fCom, x3raw := rd.x3, x3 := x3,
      qEvalsOnX3 := rd.qEvals, fEval := fEval }
  let b : MultiPrepare.PhaseB (Fr p) G₁ := mkB fe
  have hB : (phaseB E.g1 E.field F a).run S.a2 = .ok (b, S.a5) := by
    rw [Midfall.Security.Abstract.phaseB_run_eq_lift E F vk P0 rd t₁ a S hAsize]
    change ((StateT.lift (MultiPrepare.fEval pts qe rd.qEvals rd.x2 x3) >>=
      fun fEval => pure (mkB fEval)).run S.a5 = .ok (b, S.a5))
    rw [lift_bind_run]
    rw [hfe]
    dsimp only
    change (pure (mkB fe) : TranscriptM (MultiPrepare.PhaseB (Fr p) G₁)).run S.a5 =
      .ok (b, S.a5)
    rw [Midfall.Security.Abstract.stateT_pure_run]
  -- phase C
  obtain ⟨Cfin, hfin, hfinWf⟩ := finalCom_ok F E.field rd.x4 qc (rd.ptNamed P0 .fCom) hqcWf
  obtain ⟨v, hv⟩ := vCalc_ok F E.field rd.qEvals fe rd.x4
  let piVal : G₁ := rd.ptNamed P0 .pi
  let mkC : G₁ → MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ := fun pi =>
    let piMsm : MSMKZG (Fr p) G₁ := MSMKZG.appendTerm MSMKZG.init 1 pi (.custom "π")
    let scaledPi : MSMKZG (Fr p) G₁ :=
      { scalars := #[b.x3, v], bases := #[pi, P.g₁⁻¹],
        labels := #[.custom "π", .custom "-G"] }
    { x4 := rd.x4, finalCom := Cfin, v := v, pi := pi,
      dual := { left := piMsm, right := Cfin.addMsm scaledPi } }
  let c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ := mkC piVal
  have hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S.a5 =
      .ok (c, S.a7) := by
    unfold phaseC
    rw [Midfall.Security.Abstract.tm_run_ok S.x4]
    have hfin' : MultiPrepare.finalCom F E.field a.qComs b.fCom rd.x4 = .ok Cfin := by
      simpa [a, b, mkA, mkB] using hfin
    have hv' : MultiPrepare.vCalc F E.field b.qEvalsOnX3 b.fEval rd.x4 = .ok v := by
      simpa [b, mkB] using hv
    rw [lift_bind_run]
    rw [hfin']
    dsimp only
    rw [lift_bind_run]
    rw [hv']
    dsimp only
    rw [Midfall.Security.Abstract.tm_run_ok S.pi]
    change (pure (mkC piVal) : TranscriptM (MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)).run S.a7 =
      .ok (c, S.a7)
    rw [Midfall.Security.Abstract.stateT_pure_run]
  -- openRun
  have hA' : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ =
      .ok (a, S.a2) := by
    simpa [hE.dummy] using hA
  have hOpen : openRun E F qs t₁ = .ok (c.dual, S.a7) := by
    unfold openRun Pcs.kzg Midfall.Halo2.multiPrepare
    simp only [StateT.run_bind]
    rw [hA']
    simp only [bind, Except.bind]
    rw [hB]
    simp only [bind, Except.bind]
    rw [hC]
    dsimp only
    change (pure (c.dual) : TranscriptM (DualMSM (Fr p) G₁ G₂ Gₜ)).run S.a7 =
      .ok (c.dual, S.a7)
    rw [Midfall.Security.Abstract.stateT_pure_run]
  exact ⟨c.dual, S.a7, hOpen, S.empty⟩


set_option maxHeartbeats 2000000 in
private theorem opening_ok_of_accepts
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (rd : Reads (Fr p) G₁) (ch : Challenges (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (t₁ : Transcript)
    (hE : EnvOk E F) (hK : KeyOf (P := P) C F τ N vk)
    (hacc : Abs.Accepts E F vk τ ch inst pr V)
    (hclaims : Formulas.claimsOf vk F ch.x pr V.linCom V.linEval = some (Abs.claimsOf qs))
    (hslots : qs.toList.map (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
      (queryShape vk F).map (fun s => s.1))
    (hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (Midfall.Reference.Schedule.slotOf q1.commitment =
          Midfall.Reference.Schedule.slotOf q2.commitment))
    (hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment =
        Midfall.Reference.Schedule.slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment)
    (hlab : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment)
    (hnd : (Midfall.Proofs.Grouping.names Midfall.Reference.Schedule.slotOf qs.toList).Nodup)
    (htot : ∀ q ∈ qs.toList, ∃ terms, q.commitment.asTerms = .ok terms)
    (S : OpenSteps E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd t₁)
    (hx3cut : (if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3) = ch.x3) :
    ∃ g t₂, openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () := by
  exact opening_ok_of_rows E F C N τ vk inst rd ch pr V qs t₁ hE hK hacc.queries hacc.linCom
    hacc.grouped hacc.x3Fresh hclaims hslots hbeq hcom hlab hnd htot S hx3cut


set_option maxHeartbeats 2000000 in
theorem openSteps_and_x3cut
    (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    ∃ (rd : Reads (Fr p) G₁)
      (S : OpenSteps E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd t₁),
      (if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3) =
        (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x3 := by
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, evalMsgs, openMsgs,
    rdT, s, hmsEq, hfirstRun, hrest⟩ :=
    firstT_run E H F vk inst P0 rfl hk.trace ms hms
  dsimp only at hrest
  obtain ⟨hPtsT, hUserT, hThetaT, hBetaT, hGammaT, hTrashT, hYT, hXT, hEvalsT, hStateT,
    hRestT, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen, hevalLen, hopenSlots,
    hTraceG1, hLimbG1, hEvalFr⟩ := hrest
  obtain ⟨htr, halg, hSame, hptsLenT, hevalsLenT, huserLenT⟩ :=
    firstT_mirror E H F vk inst hE hk hni ms rdT s hfirstRun tr alg t₁ hrun
  obtain ⟨fCom0, qEvals0, pi0, hopenMsg, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) openMsgs hopenSlots
  have hevalLen' : evalMsgs.length = (evalReads vk F).length := by
    rw [hevalLen, evals_length_ofKey vk F hk.trace.counts]
  have hdropPrefix := drop_prefixCount_eq vk F phaseChunks multMsgs permMsgs trashMsgs
    limbMsgs evalMsgs openMsgs ms hmsEq hphaseLen hmultLen hpermLen htrashLen hlimbLen
  have hdropSum : ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum =
      evalMsgs ++ openMsgs := by
    rw [prefix_sum_eq_prefixCount, hdropPrefix]
  let stOpen := chainEnd H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let blocksOpen := blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)
  have hfieldsOpen : chainFields (p := p) H stOpen blocksOpen =
      chainFields (p := p) H stOpen
        (blocks.go E (openingRounds vk F)
          (evalMsgs ++ (Msg.g1 fCom0 :: (qEvals0.map Msg.fr ++ [Msg.g1 pi0])))) := by
    simp only [blocksOpen, hopenMsg]
  have hEndOpen : chainEnd H stOpen blocksOpen =
      chainEnd H stOpen
        (blocks.go E (openingRounds vk F)
          (evalMsgs ++ (Msg.g1 fCom0 :: (qEvals0.map Msg.fr ++ [Msg.g1 pi0])))) := by
    simp only [blocksOpen, hopenMsg]
  have hsShape : s = ⟨stOpen ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ := by
    cases s with
    | mk st rest =>
        simp only [Sponge.mk.injEq]
        exact ⟨hStateT, hRestT⟩
  let bOpen : OpenReads (Fr p) G₁ :=
    { x1 := (chainFields (p := p) H stOpen blocksOpen).getD 0 0
      x2 := (chainFields (p := p) H stOpen blocksOpen).getD 1 0
      fCom := fCom0
      x3 := cutX3 false ((chainFields (p := p) H stOpen blocksOpen).getD 2 0)
      qEvals := qEvals0
      x4 := (chainFields (p := p) H stOpen blocksOpen).getD 3 0
      pi := pi0 }
  have hrunOpenT : (openT (q := p) E.g1 H false (pointSetCount vk F)).run s =
      some (bOpen, ⟨chainEnd H stOpen blocksOpen, []⟩) := by
    rw [hsShape]
    have h := openT_run_of_slots E H false vk F stOpen evalMsgs fCom0 qEvals0 pi0
      hevalLen' hqLen
    dsimp only at h
    rw [← hfieldsOpen, ← hEndOpen] at h
    simpa [bOpen, blocksOpen, hopenMsg] using h
  let rd : Reads (Fr p) G₁ := Reads.ofParts rdT bOpen
  have hopen : rd.opening P0 = bOpen :=
    opening_ofParts_gen P0 rdT bOpen hptsLenT
  have hptsLen : rd.pts.length = P0.points.length := by
    change (rdT.pts ++ [bOpen.fCom, bOpen.pi]).length = P0.points.length
    simpa using hptsLenT
  obtain ⟨S⟩ := openSteps_of_openT E H F vk P0 rd t₁ s
    ⟨chainEnd H stOpen blocksOpen, []⟩ bOpen hE.codec hE.small hSame hrunOpenT rfl hopen hptsLen
  -- the opening challenge x3 is the cut of the stored field
  let ps := (P0.advicePhases.map List.length).zip (P0.challengePhases.map List.length)
  let nU := (ps.map Prod.snd).sum
  let fieldsPrefix := chainFields (p := p) H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let openingFields := chainFields (p := p) H stOpen blocksOpen
  have hfieldsPrefixLen : fieldsPrefix.length = nU + 6 := by
    dsimp only [fieldsPrefix]
    rw [chainFields_length, blocks_go_map_snd, traceRounds_eq_ofKey vk F hk.trace]
    simp [algebraRounds, ps, nU, P0, List.sum_append, List.map_append, List.append_assoc]
  have hps_snd : ps.map Prod.snd = P0.challengePhases.map List.length := by
    dsimp only [ps, P0]
    exact List.map_snd_zip (by simp [Midfall.Gen.ProtocolPlan.ofKey])
  have hchLen : P0.challengePhases.map List.length =
      vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph) := by
    simp only [P0, Midfall.Gen.ProtocolPlan.ofKey, List.map_map]
    congr 1
    funext ph
    exact (phaseChallenges_eq_gen_length vk.cs hk.trace.challengeSize ph).symm
  have hnUeq : nU = (vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph)).sum := by
    dsimp only [nU]
    rw [hps_snd, hchLen]
  let csFull : List (Fr p) :=
    (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest
  let fieldsAll : List (Fr p) :=
    chainFields (p := p) H (head E vk inst) (blocks.go E (rounds vk F) ms)
  have hcsFull : csFull = fieldsAll := by
    dsimp only [csFull, fieldsAll]
    rw [← chainFields_eq_map_chainDigests, chainFields_blocks]
  have hfieldsAll : fieldsAll = fieldsPrefix ++ openingFields := by
    have h1 : fieldsAll = chainFields (p := p) H (ByteArray.empty : Bytes)
        (blocks E vk F inst ms) := (chainFields_blocks E H vk F inst ms).symm
    rw [h1]
    have hsplit := chainFields_blocks_split E H F vk inst ms
    have hblockEq : blocks.go E (openingRounds vk F)
        (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum) = blocksOpen := by
      rw [hdropSum]
    rw [hsplit, hblockEq]
  have hAllActual : (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest =
      fieldsPrefix ++ openingFields := by
    simpa only [csFull] using hcsFull.trans hfieldsAll
  have hget2 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 8 0 =
      openingFields.getD 2 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 8 = (fieldsPrefix.drop nU).length + 2 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 2
  have hAbsX3 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x3 =
      if F.truncatedChallenges then truncate E.field.numBits (openingFields.getD 2 0)
      else openingFields.getD 2 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    show (if F.truncatedChallenges then truncate E.field.numBits
      (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)
      else (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)) = _
    rw [hget2]
  have hrdx3 : rd.x3 = openingFields.getD 2 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields, cutX3]
  refine ⟨rd, S, ?_⟩
  rw [hrdx3, ← hAbsX3]


set_option maxHeartbeats 4000000 in
/-- **T1's converse, unconditional on the stages**: an accepted abstract state forces the
    Reference verifier's opening stages to succeed and to satisfy its pairing equation. -/
theorem absRefinesVerify_full :
    AbsRefinesVerify (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) := by
  intro E H F params vk τ C N hE hD hS hK inst ms hni hms hacc
  unfold absAccepts at hacc
  rcases hacc with ⟨V, hV⟩
  obtain ⟨tr, alg, t₁, hrun⟩ :=
    Midfall.Security.Completeness.firstHalf_ok (P := P) E H F τ vk inst ms hE hK hms hni
  obtain ⟨rd, htr, halg, hpts, hevlen, heveq, hlimbs, hcomPre⟩ :=
    run_reads_strong E H F vk inst ms hE hK.shape hms hni tr alg t₁ hrun
  rw [halg] at hlimbs
  have hrunR : runUpToAlgebra E H F vk inst (msgsWire E ms) =
      .ok ((traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd,
            algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd), t₁) := by
    simpa [htr, halg] using hrun
  obtain ⟨hu, hθ, hβ, hγ, htrash, hy, hx⟩ :=
    challenge_eq E H F vk inst ms hE hK.shape hms hni
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) t₁ hrunR
  -- the linearization stage
  obtain ⟨qs, hlinR, hclaims, hslots, hbeq, hcom, hlab, hnd, htot⟩ :=
    linearizeAt_ok_of_accepts E F C N τ vk inst rd
      (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms)
      (Midfall.Security.Abstract.Abs.parse vk F ms) V
      hE hK hV heveq hevlen hx.symm
      (by simpa [traceOf] using hy)
      (by simpa [traceOf] using hβ)
      (by simpa [traceOf] using hγ)
      (by simpa [traceOf] using hθ)
      (by simpa [traceOf] using htrash)
      (Array.toList_inj.1 hu)
      hlimbs hcomPre
  -- the opening stage
  obtain ⟨rdFull, S, hx3cut⟩ :=
    openSteps_and_x3cut E H F vk inst ms tr alg t₁ hE hK.shape hms hni hrun
  obtain ⟨g, t₂, hopen, hempty⟩ :=
    opening_ok_of_accepts E F C N τ vk inst rdFull
      (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms)
      (Midfall.Security.Abstract.Abs.parse vk F ms) V qs t₁
      hE hK hV hclaims hslots hbeq hcom hlab hnd htot S hx3cut
  obtain ⟨a, b, c, tA, tB, tC, hA, hB, hC, hgDual, htCt2⟩ :=
    openRun_parts E F qs t₁ g t₂ hopen
  have hbuf : t₂.buffer.size = t₂.pos := (assertEmpty_ok_iff t₂).mp hempty
  have hbufC : tC.buffer.size = tC.pos := by rw [htCt2]; exact hbuf
  let rnc : RunNoCheck (rustPartials (p := p)) E H F params vk inst ms
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs a b c :=
    { runs := ⟨t₁, hrunR, tA, tB, tC, hA, hB, hC, hbufC⟩
      lin := by
        simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using hlinR }
  obtain ⟨hx1, hx2, hx3, hx4, hf, hq, hpi⟩ :=
    challenge_eq_open_of_runs E H F params vk inst ms hE hK.shape hms hni
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd)
      qs (rustPartials (p := p)) a b c rnc
  obtain ⟨sets, hsetsA, hlen, hfresh, hfe, hfc, hvv, hwf⟩ :=
    opening_rows E F hE vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
      (Midfall.Security.Abstract.Abs.parse vk F ms) V.linCom V.linEval
      qs a b c t₁ tA tB tC hA hB hC hclaims hslots hbeq hcom hlab
  -- match the abstract rows
  have hVqueries : V.queries = Abs.claimsOf qs :=
    Option.some.inj (hV.queries.symm.trans hclaims)
  have hsetV : Formulas.setsOf ((queryShape vk F).map (·.1)) (Abs.claimsOf qs) =
      some V.sets := by
    have hg := hV.grouped
    rw [hVqueries] at hg
    exact hg
  have hsets_eq : sets = V.sets := Option.some.inj (hsetsA.symm.trans hsetV)
  have hfeV : b.fEval = V.fEval := by
    rw [hfe, hV.fEval, hx1, hx2, hx3, hq, hsets_eq]
  have hfcV : c.finalCom.eval = V.finalCom := by
    rw [hfc, hV.finalCom, hx4, hx1, hf, hsets_eq]
  have hvvV : c.v = V.v := by
    rw [hvv, hV.v, hx4, hq, hfeV, hsets_eq]
  -- pairing equation from the abstract state
  have hpairPi : gsmul τ c.pi =
      c.finalCom.eval * gsmul b.x3 c.pi * (gsmul c.v P.g₁)⁻¹ := by
    have hp := hV.pairing
    rw [← hpi, ← hx3, ← hfcV, ← hvvV] at hp
    exact hp
  -- the two points of `c.dual` and the pairing equation
  have hpairC : gsmul τ c.dual.left.eval = c.dual.right.eval := by
    obtain ⟨-, _, hleft, hright⟩ := Opening.phaseC_inv hC
    have hleftWf : c.dual.left.Wf := by
      rw [hleft]; exact ⟨rfl, rfl⟩
    have hleftEval : c.dual.left.eval = c.pi := by
      have hleftWf' : (MSMKZG.appendTerm MSMKZG.init 1 c.pi
          (CommitmentLabel.custom "π")).Wf := by
        rw [← hleft]; exact hleftWf
      rw [hleft, Opening.msm_eval_wf hleftWf']
      simp [MSMKZG.appendTerm, MSMKZG.init, gsmul_one]
    let scaled : MSMKZG (Fr p) G₁ :=
      { scalars := #[b.x3, c.v], bases := #[c.pi, (P.g₁)⁻¹],
        labels := #[CommitmentLabel.custom "π", CommitmentLabel.custom "-G"] }
    have hscaledWf : scaled.Wf := ⟨rfl, rfl⟩
    have hinv : gsmul c.v P.g₁⁻¹ = (gsmul c.v P.g₁)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← gsmul_mul, inv_mul_cancel, gsmul_one_pt]
    have hrightEval : c.dual.right.eval =
        c.finalCom.eval * (gsmul b.x3 c.pi * gsmul c.v P.g₁⁻¹) := by
      rw [hright, Opening.eval_addMsm hwf hscaledWf, Opening.msm_eval_wf hscaledWf]
      simp [scaled, List.prod_cons, List.prod_nil, mul_assoc]
    rw [hleftEval, hrightEval, hinv]
    rw [hpairPi, mul_assoc]
  have hpairG : gsmul τ g.left.eval = g.right.eval := by
    rw [← hgDual]
    exact hpairC
  have hvm : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () :=
    Midfall.Security.Completeness.verifyMsgs_of_stages E H F params vk τ inst ms hS
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) t₁ qs g t₂
      hrunR hlinR hopen hempty hpairG
  exact Midfall.Security.Completeness.verify_of_verifyMsgs E H F params vk inst ms hE hK.shape.pointSets hms hvm

end Midfall.Security.Assembly
