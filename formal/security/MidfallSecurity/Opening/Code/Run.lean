import MidfallSecurity.Opening.Code.Base

/-!
# Opening.Code.Run: the three phases of a run of `multiPrepare`, read backwards

* What this file is: from a run of `phaseA`, `phaseB`, `phaseC` (`Reference/Exec/Kzg/
  MultiOpen.lean:297-379`) that succeeds, the runs of the pure steps inside it: the grouping and
  `buildQ` (phase A), `fEval` and the cut of `x3` (phase B), `finalCom`, `vCalc` and the shape of
  the pairing input (phase C). Plus two list facts used to turn the code's indexed lists into the
  sums over `Fin` of `Opening/Rounds`.
* Where it sits: imports `Opening/Code/Base`; used by `Opening/Guard` (`phases_spec`).
* Status (2026-12-27, wave 2): everything here is proved.
* What it does not do: the dummy-query pass (phase A is read with `dummyQueries = false`, SPEC
  S12).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

/-! ## Runs in the transcript monad -/

/-- One bind of a run that succeeds: its first computation succeeds, and the rest runs from there. -/
theorem bind_run_ok {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B} {t t' : Transcript}
    {b : B} (h : (m >>= f).run t = .ok (b, t')) :
    ∃ a t'', m.run t = .ok (a, t'') ∧ (f a).run t'' = .ok (b, t') := by
  rw [StateT.run_bind] at h
  cases hm : m.run t with
  | error e =>
    rw [hm] at h
    cases h
  | ok x =>
    rw [hm] at h
    exact ⟨x.1, x.2, rfl, h⟩

/-- A lifted pure computation that succeeds in a run succeeds, and leaves the transcript. -/
theorem lift_run_ok {A : Type} {m : Except Fault A} {t t' : Transcript} {a : A}
    (h : (StateT.lift m : TranscriptM A).run t = .ok (a, t')) : m = .ok a ∧ t' = t := by
  cases m with
  | error e => cases h
  | ok x =>
    have h' : (Except.ok (x, t) : Except Fault (A × Transcript)) = .ok (a, t') := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj h')
    exact ⟨rfl, rfl⟩

/-- A `pure` that runs to `b` returns `b`. -/
theorem pure_run_ok {A : Type} {x b : A} {t t' : Transcript}
    (h : (pure x : TranscriptM A).run t = .ok (b, t')) : x = b :=
  (Prod.mk.inj (Except.ok.inj h)).1

/-- A `mapM` that runs returns one result per input. -/
theorem mapM_run_length {A B : Type} (f : A → TranscriptM B) :
    ∀ (l : List A) (t t' : Transcript) (r : List B), (l.mapM f).run t = .ok (r, t') →
      r.length = l.length
  | [], t, t', r, h => by
    rw [List.mapM_nil] at h
    rw [← pure_run_ok h]
    rfl
  | x :: l, t, t', r, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, t1, -, h⟩ := bind_run_ok h
    obtain ⟨ys, t2, h2, h⟩ := bind_run_ok h
    rw [← pure_run_ok h, List.length_cons, List.length_cons, mapM_run_length f l t1 t2 ys h2]

/-! ## Two list facts -/

/-- **A product of scalar multiples of one point, by position**, is the multiple by the sum. -/
theorem prod_mapIdx_gsmul {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁]
    [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] {α : Type} (Q : G₁) (l : List α) :
    ∀ f : ℕ → α → Fr p, (l.mapIdx fun i x => gsmul (f i x) Q).prod = gsmul (l.mapIdx f).sum Q := by
  induction l with
  | nil => intro f; exact (gsmul_zero Q).symm
  | cons a l ih =>
    intro f
    have h := ih (fun i => f (i + 1))
    simp only [List.mapIdx_cons, List.prod_cons, List.sum_cons, gsmul_add, h]

/-- **A sum by position is a sum over `Fin`.** -/
theorem sum_mapIdx_fin {α R : Type} [AddCommMonoid R] (d : α) (l : List α) :
    ∀ (f : ℕ → α → R) (n : ℕ), l.length = n →
      (l.mapIdx f).sum = ∑ i : Fin n, f i (l.getD i d) := by
  induction l with
  | nil => intro f n hn; subst hn; simp
  | cons a l ih =>
    intro f n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      rw [List.mapIdx_cons, List.sum_cons, Fin.sum_univ_succ,
        ih (fun i => f (i + 1)) n (by simpa using hn)]
      simp

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## The three phases -/

/-- **Phase A read backwards**: the grouping and `buildQ` succeeded, with the outputs that the
    record holds. -/
theorem phaseA_inv {g1 : G1Codec G₁} {fc : FieldConsts (Fr p)} {F : Features}
    {queries : Array (VerifierQuery (Fr p) G₁)} {t t₁ : Transcript}
    {a : MultiPrepare.PhaseA (Fr p) G₁}
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false queries).run t = .ok (a, t₁)) :
    ∃ cm ps, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) queries =
        .ok (cm, ps) ∧
      MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc a.x1 cm ps =
        .ok (a.qComs, a.qEvalSets, a.pointSets) := by
  -- Peel the binds one by one; the last `pure` is the record.
  unfold phaseA at ha
  simp only [Bool.false_eq_true, ite_false, pure_bind] at ha
  obtain ⟨x1, t1, -, ha⟩ := bind_run_ok ha
  obtain ⟨x2, t2, -, ha⟩ := bind_run_ok ha
  obtain ⟨⟨cm, ps⟩, t3, h3, ha⟩ := bind_run_ok ha
  obtain ⟨h3, -⟩ := lift_run_ok h3
  obtain ⟨⟨qc, qe, ps'⟩, t4, h4, ha⟩ := bind_run_ok ha
  obtain ⟨h4, -⟩ := lift_run_ok h4
  obtain rfl := pure_run_ok ha
  exact ⟨cm, ps, h3, h4⟩

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- **Phase B read backwards**: `x3` is the cut of the raw `x3`, one `u_i` was read per set, and
    `fEval` succeeded with the recorded value. -/
theorem phaseB_inv {g1 : G1Codec G₁} {fc : FieldConsts (Fr p)} {F : Features}
    {a : MultiPrepare.PhaseA (Fr p) G₁} {b : MultiPrepare.PhaseB (Fr p) G₁} {t₁ t₂ : Transcript}
    (hb : (phaseB g1 fc F a).run t₁ = .ok (b, t₂)) :
    b.x3 = x3Of F fc b.x3raw ∧ b.qEvalsOnX3.length = a.qEvalSets.size ∧
      MultiPrepare.fEval a.pointSets a.qEvalSets b.qEvalsOnX3 a.x2 b.x3 = .ok b.fEval := by
  -- Peel the binds; the length of the read block is that of `range`.
  unfold phaseB at hb
  obtain ⟨fCom, t1, -, hb⟩ := bind_run_ok hb
  obtain ⟨x3raw, t2, -, hb⟩ := bind_run_ok hb
  obtain ⟨us, t3, h3, hb⟩ := bind_run_ok hb
  obtain ⟨fe, t4, h4, hb⟩ := bind_run_ok hb
  obtain ⟨h4, -⟩ := lift_run_ok h4
  obtain rfl := pure_run_ok hb
  refine ⟨rfl, ?_, h4⟩
  rw [mapM_run_length _ _ _ _ _ h3, List.length_range]

/-- **Phase C read backwards**: `finalCom` and `vCalc` succeeded with the recorded values, and the
    pairing input is `(π, C + x3·π − v·g₁)` as MSMs. -/
theorem phaseC_inv {g1 : G1Codec G₁} {fc : FieldConsts (Fr p)} {F : Features}
    {a : MultiPrepare.PhaseA (Fr p) G₁} {b : MultiPrepare.PhaseB (Fr p) G₁}
    {c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ} {t₂ t₃ : Transcript}
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t₂ = .ok (c, t₃)) :
    MultiPrepare.finalCom F fc a.qComs b.fCom c.x4 = .ok c.finalCom ∧
      MultiPrepare.vCalc F fc b.qEvalsOnX3 b.fEval c.x4 = .ok c.v ∧
      c.dual.left = MSMKZG.appendTerm MSMKZG.init 1 c.pi (.custom "π") ∧
      c.dual.right = c.finalCom.addMsm
        { scalars := #[b.x3, c.v], bases := #[c.pi, P.g₁⁻¹],
          labels := #[.custom "π", .custom "-G"] } := by
  -- Peel the binds; the record's fields are the bound values.
  unfold phaseC at hc
  obtain ⟨x4, t1, -, hc⟩ := bind_run_ok hc
  obtain ⟨C, t2, h2, hc⟩ := bind_run_ok hc
  obtain ⟨h2, -⟩ := lift_run_ok h2
  obtain ⟨v, t3, h3, hc⟩ := bind_run_ok hc
  obtain ⟨h3, -⟩ := lift_run_ok h3
  obtain ⟨pi, t4, -, hc⟩ := bind_run_ok hc
  obtain rfl := pure_run_ok hc
  exact ⟨h2, h3, rfl, rfl⟩

end Midfall.Security.Opening
