import MidfallSecurity.Assembly.AbsConverseFull

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Midfall.Security.Assembly
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {C : Circuit (Fr p)} {N : ℕ}

/-- The parsed honest proof has exactly the honest polynomials and scalars. -/
theorem parse_honestMsgs (F : Features) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (h : Honest C N)
    (hcom : (comPolys C h).length = (commitReads vk F).length)
    (hev : h.evals.length = (evalReads vk F).length)
    (hq : h.qEvals.length = pointSetCount vk F) :
    Abs.parse vk F (honestMsgs (P := P) h τ) =
      { coms := (comPolys C h).map (fun f => commit (P := P) τ f)
        limbs := ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
          (fun f => commit (P := P) τ f)
        evals := h.evals
        fCom := commit (P := P) τ h.fPoly
        qEvals := h.qEvals
        pi := commit (P := P) τ h.piPoly } := by
  have hdrop (n : ℕ) :
      List.drop ((comPolys C h).length + n)
        ((comPolys C h).map (fun f => (Msg.g1 (commit (P := P) τ f) : Msg (Fr p) G₁))) =
        ([] : List (Msg (Fr p) G₁)) :=
    List.drop_eq_nil_of_le (by simp)
  have hpi : List.drop (1 + h.qEvals.length)
      (Msg.g1 (commit (P := P) τ h.fPoly) ::
        (h.qEvals.map Msg.fr ++ [Msg.g1 (commit (P := P) τ h.piPoly)])) =
      [Msg.g1 (commit (P := P) τ h.piPoly)] := by
    rw [show 1 + h.qEvals.length = h.qEvals.length + 1 by omega, List.drop_succ_cons]
    exact List.drop_left' (by simp)
  unfold Abs.parse honestMsgs
  dsimp only
  simp only [← hcom, ← hev, ← hq]
  simp [Abstract.points, Abstract.scalarsOf, List.take_append, List.drop_append,
    List.filterMap_append, hdrop, hpi]

/-- The parsed honest proof, with the read-length hypotheses discharged from `honest_lengths`. -/
theorem parse_honestMsgs_of (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    Abs.parse vk F (honestMsgs (P := P) h τ) =
      { coms := (comPolys C h).map (fun f => commit (P := P) τ f)
        limbs := ((comPolys C h).drop ((comPolys C h).length - quotientLimbs vk F)).map
          (fun f => commit (P := P) τ f)
        evals := h.evals
        fCom := commit (P := P) τ h.fPoly
        qEvals := h.qEvals
        pi := commit (P := P) τ h.piPoly } := by
  obtain ⟨hcom, hev, hq⟩ := honest_lengths E F τ vk inst h ch hk hI hN
  exact parse_honestMsgs F vk τ h hcom hev hq

/-- The honest parsed evaluations have identity values: from the quotient identity at `x`,
    with `DeltaOf E C` and the parsed honest proof. -/
theorem identitiesOf_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) (hD : DeltaOf E C) :
    ∃ ids : List (Option Nat × Fr p),
      Formulas.identitiesOf E.delta vk F inst ch
        (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = some ids := by
  obtain ⟨ids, hids, -⟩ := hI.quotient ch.x hN.xOff
  refine ⟨ids, ?_⟩
  have hparse := parse_honestMsgs_of E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = h.evals := by
    rw [hparse]
  rw [hev, hI.evals]
  have hch : ({ ch with x := ch.x } : Challenges (Fr p)) = ch := by
    cases ch; rfl
  change Formulas.identitiesOf C.δ vk F inst ch (evalsAt F vk C h ch.x) = some ids at hids
  rw [hD]
  simpa [idsAt, hch] using hids

theorem lookupValues_den (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (θ β : Fr p) (arg : LogupChunkedArgument (Fr p)) (ev : Fr p × List (Fr p) × Fr p × Fr p)
    (v : List (Fr p)) :
    Formulas.lookupValues ae fe ie ch tri θ β arg ev = some v →
    ∃ fss, Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 = some fss := by
  intro h
  unfold Formulas.lookupValues at h
  simp only [bind, Option.bind] at h
  cases h1 : Formulas.compress ae fe ie ch θ arg.tableExpressions.toList with
  | none => simp [h1] at h
  | some t =>
    simp only [h1] at h
    cases h2 : Formulas.evalE ae fe ie ch arg.selector with
    | none => simp [h2] at h
    | some s =>
      simp only [h2] at h
      cases h3 : Formulas.lookupDenominators ae fe ie ch θ β arg ev.2.1 with
      | none => simp [h3] at h
      | some fss => exact ⟨fss, rfl⟩

theorem list_mapM_exists_of_pointwise {α β γ : Type} {f : α → Option β} {g : α → Option γ}
    (h : ∀ a b, f a = some b → ∃ c, g a = some c) :
    ∀ (l : List α) (r : List β), List.mapM f l = some r → ∃ s, List.mapM g l = some s := by
  intro l
  induction l with
  | nil =>
    intro r hr
    simp only [List.mapM_nil] at hr
    exact ⟨[], by simp⟩
  | cons a l ih =>
    intro r hr
    rw [List.mapM_cons] at hr
    cases hf : f a with
    | none => simp [hf] at hr
    | some b =>
      cases hm : List.mapM f l with
      | none => simp [hf, hm] at hr
      | some s =>
        simp [hf, hm] at hr
        obtain ⟨c, hc⟩ := h a b hf
        obtain ⟨t, ht⟩ := ih s hm
        refine ⟨c :: t, ?_⟩
        rw [List.mapM_cons]
        simp [hc, ht]

/-- `denominatorsOf` succeeds whenever `identitiesOf` does. -/
theorem denominatorsOf_exists_of_identitiesOf (δ : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p))
    (ids : List (Option Nat × Fr p))
    (hid : Formulas.identitiesOf δ vk F inst ch evals = some ids) :
    ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds := by
  unfold Formulas.identitiesOf at hid
  unfold Formulas.denominatorsOf
  simp only [bind, Option.bind] at hid ⊢
  cases hbf : vk.cs.blindingFactors.toOption with
  | none => simp [hbf] at hid
  | some bf =>
    simp only [hbf] at hid
    cases hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x (Formulas.splitEvals vk F evals).committed with
    | none => simp [hie] at hid
    | some ie =>
      simp only [hie] at hid ⊢
      cases hg : Formulas.gateValues vk.cs (Formulas.splitEvals vk F evals).advice.toArray
          (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray ch.user with
      | none => simp [hg] at hid
      | some gates =>
        simp only [hg] at hid
        cases hp : Formulas.permValues vk.cs vk.csDegree (permSets vk) (Formulas.splitEvals vk F evals).perm
            (Formulas.splitEvals vk F evals).sigma (Formulas.splitEvals vk F evals).advice.toArray
            (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
            (Formulas.lagrangeOf vk.domain bf ch.x) ch.β ch.γ ch.x δ with
        | none => simp [hp] at hid
        | some perm =>
          simp only [hp] at hid
          cases hc : List.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) vk.cs.lookups.toList with
          | none => simp [hc] at hid
          | some chunked =>
            simp only [hc] at hid ⊢
            cases hl : List.mapM (fun x =>
                Formulas.lookupValues (Formulas.splitEvals vk F evals).advice.toArray
                  (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
                  ch.user (Formulas.lagrangeOf vk.domain bf ch.x) ch.θ ch.β x.2 x.1)
                ((Formulas.splitEvals vk F evals).lookups.zip chunked) with
            | none => simp [hl] at hid
            | some lk =>
              simp only [hl] at hid
              cases ht : List.mapM (fun x =>
                  Formulas.trashValues (Formulas.splitEvals vk F evals).advice.toArray
                    (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
                    ch.user ch.trash x.2 x.1)
                  ((Formulas.splitEvals vk F evals).trash.zip vk.cs.trashcans.toList) with
              | none => simp [ht] at hid
              | some tr =>
                simp only [ht] at hid
                let e := Formulas.splitEvals vk F evals
                let ae := e.advice.toArray
                let fe := (Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray
                let tri := Formulas.lagrangeOf vk.domain bf ch.x
                let lkArgs := e.lookups.zip chunked
                have hl' : List.mapM (fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
                    LogupChunkedArgument (Fr p) =>
                    Formulas.lookupValues ae fe ie.toArray ch.user tri ch.θ ch.β x.2 x.1) lkArgs = some lk := by
                  simpa only [e, ae, fe, tri, lkArgs] using hl
                obtain ⟨dss, hdss⟩ := list_mapM_exists_of_pointwise
                  (f := fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
                    LogupChunkedArgument (Fr p) =>
                    Formulas.lookupValues ae fe ie.toArray ch.user tri ch.θ ch.β x.2 x.1)
                  (g := fun x : (Fr p × List (Fr p) × Fr p × Fr p) ×
                    LogupChunkedArgument (Fr p) =>
                    Formulas.lookupDenominators ae fe ie.toArray ch.user ch.θ ch.β x.2 x.1.2.1)
                  (fun x v hv => lookupValues_den _ _ _ _ _ _ _ _ _ v hv)
                  lkArgs lk hl'
                refine ⟨dss.flatten.flatten, ?_⟩
                simp only [e, ae, fe, lkArgs] at hdss ⊢
                rw [hdss]
                rfl

theorem mapM_some_exists {α β : Type} {f : α → Option β} :
    ∀ (l : List α) (r : List β), List.mapM f l = some r → ∀ x ∈ l, ∃ y, f x = some y := by
  intro l
  induction l with
  | nil => intro r _ x hx; cases hx
  | cons a l ih =>
    intro r hr x hx
    rw [List.mapM_cons] at hr
    cases hf : f a with
    | none => simp [hf] at hr
    | some b =>
      cases hm : List.mapM f l with
      | none => simp [hf, hm] at hr
      | some t =>
        simp [hf, hm] at hr
        rw [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ⟨b, hf⟩
        · exact ih t hm x hx

theorem mem_flatten_of_mem_mapM {α β : Type} {f : α → Option (List (List β))} :
    ∀ (l : List α) (r : List (List (List β))), List.mapM f l = some r →
      ∀ d ∈ r.flatten.flatten,
        ∃ x ∈ l, ∃ s, f x = some s ∧ ∃ fs ∈ s, d ∈ fs := by
  intro l
  induction l with
  | nil =>
    intro r hr d hd
    simp at hr
    subst hr
    simp at hd
  | cons a l ih =>
    intro r hr d hd
    rw [List.mapM_cons] at hr
    cases hf : f a with
    | none => simp [hf] at hr
    | some s =>
      cases hm : List.mapM f l with
      | none => simp [hf, hm] at hr
      | some t =>
        have hrt : r = s :: t := by simpa [hf, hm] using hr.symm
        subst r
        rw [List.flatten_cons, List.flatten_append, List.mem_append] at hd
        rcases hd with hd | hd
        · rw [List.mem_flatten] at hd
          obtain ⟨fs, hfs, hdfs⟩ := hd
          exact ⟨a, List.mem_cons_self, s, hf, fs, hfs, hdfs⟩
        · obtain ⟨x, hx, s', hs', fs, hfs, hdfs⟩ := ih t hm d hd
          exact ⟨x, List.mem_cons_of_mem _ hx, s', hs', fs, hfs, hdfs⟩

theorem denominatorsOf_nz {F : Features} {inst : Array (Fr p)} {ch : Challenges (Fr p)}
    {evals : List (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    (hN : DenominatorsNonzero F vk inst ch evals)
    {ds : List (Fr p)}
    (hds : Formulas.denominatorsOf vk F inst ch evals = some ds) :
    ∀ d ∈ ds, d ≠ 0 := by
  unfold Formulas.denominatorsOf at hds
  simp only [bind, Option.bind] at hds
  dsimp only [DenominatorsNonzero] at hN
  cases hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
      (Formulas.splitEvals vk F evals).committed with
  | none => simp [hie] at hds
  | some ie =>
    simp only [hie] at hds
    cases hc : List.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) vk.cs.lookups.toList with
    | none => simp [hc] at hds
    | some chunked =>
      simp only [hc] at hds
      cases hd : List.mapM (fun x =>
          Formulas.lookupDenominators (Formulas.splitEvals vk F evals).advice.toArray
            (Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead).toArray ie.toArray
            ch.user ch.θ ch.β x.2 x.1.2.1)
          ((Formulas.splitEvals vk F evals).lookups.zip chunked) with
      | none => simp [hd] at hds
      | some dss =>
        have hds' : ds = dss.flatten.flatten := by simpa [hd] using hds.symm
        subst ds
        intro d hmem
        obtain ⟨x, hx, fss, hfss, fs, hfs, hdfs⟩ :=
          mem_flatten_of_mem_mapM _ _ hd d (by simpa [List.flatten_append] using hmem)
        exact hN ie hie chunked hc x.1 x.2 hx fss hfss fs hfs d hdfs

/-- `denominatorsOf` succeeds with non-zero entries whenever `identitiesOf` does and the
    denominators are known non-zero (`NoFailurePoint.denominators`). -/
theorem denominatorsOf_spec_of_identitiesOf (δ : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p))
    (ids : List (Option Nat × Fr p))
    (hN : DenominatorsNonzero F vk inst ch evals)
    (hid : Formulas.identitiesOf δ vk F inst ch evals = some ids) :
    ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds ∧ ∀ d ∈ ds, d ≠ 0 := by
  obtain ⟨ds, hds⟩ := denominatorsOf_exists_of_identitiesOf δ vk F inst ch evals ids hid
  exact ⟨ds, hds, denominatorsOf_nz hN hds⟩

/-- The honest parsed proof has a denominator list, and every entry is non-zero. -/
theorem denominatorsOf_honest (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (inst : Array (Fr p))
    (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) (hD : DeltaOf E C) :
    ∃ ds, Formulas.denominatorsOf vk F inst ch
        (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = some ds ∧
      ∀ d ∈ ds, d ≠ 0 := by
  have hparse := parse_honestMsgs_of E H F vk τ inst h ch hk hI hN
  have hev : (Abs.parse vk F (honestMsgs (P := P) h τ)).evals = h.evals := by
    rw [hparse]
  have hN' : DenominatorsNonzero F vk inst ch
      (Abs.parse vk F (honestMsgs (P := P) h τ)).evals := by
    simpa [hev] using hN.denominators
  obtain ⟨ids, hid⟩ := identitiesOf_honest E H F vk τ inst h ch hk hI hN hD
  exact denominatorsOf_spec_of_identitiesOf E.delta vk F inst ch
    (Abs.parse vk F (honestMsgs (P := P) h τ)).evals ids hN' hid

end Midfall.Security.Completeness
