import MidfallSecurity.Assembly.T6

/-!
# A concrete target beyond the length-aware T6

Use a natural-number height only for applications that authenticate this
height and prove the laws below. The law is local to positive output
heights so it can hold on a finite state space. It does not rule out a
reset to the origin before this history. Witnesses are newest first.
-/
set_option autoImplicit false
namespace Midfall.RepairPlan.History
open Midfall Midfall.Halo2 Midfall.Reference Midfall.Security
open Midfall.Security.Assembly Midfall.Security.Accumulator

variable {p : ℕ} (app : IvcApp p)

/-- These are application obligations. A flag called "genesis" is insufficient. -/
structure HeightLaw (origin : app.State) (height : app.State → ℕ) : Prop where
  initial : app.isGenesis origin
  zero : ∀ s, height s = 0 ↔ s = origin
  genesis : ∀ s, app.isGenesis s → s = origin
  next : ∀ s w, 0 < height (app.step s w) → height (app.step s w) = height s + 1

/-- Exactly the listed transitions from one distinguished origin. -/
inductive Trace (origin : app.State) : List app.TWit → app.State → Prop where
  | start : Trace origin [] origin
  | step {ws s} (w : app.TWit) : Trace origin ws s →
      ¬ app.isGenesis (app.step s w) → Trace origin (w :: ws) (app.step s w)

/-- Height rules out an early genesis and discharges the unrestricted stop
    case. This extra argument is needed even if the circuit enforces one step. -/
theorem exact_history (origin : app.State) (height : app.State → ℕ)
    (law : HeightLaw app origin height) (valid : app.State → Prop)
    {d : ℕ} {s : app.State} (h : Unroll app valid d s) (hd : height s = d) :
    ∃ ws, ws.length = d ∧ Trace app origin ws s := by
  have hnext : ∀ s, 0 < height s → ¬ app.isGenesis s := by
    intro s hp hz
    exact (Nat.ne_of_gt hp) ((law.zero _).mpr (law.genesis _ hz))
  induction h with
  | @genesis d s prev w hg he =>
    subst s
    have he := law.genesis _ hg
    subst prev
    have hp : 0 < height (app.step origin w) := by omega
    rw [law.next _ _ hp, (law.zero origin).mpr rfl] at hd
    exact ⟨[w], by simp; omega, .step w .start (hnext _ hp)⟩
  | @stop s _ =>
    rw [(law.zero s).mp hd]
    exact ⟨[], rfl, .start⟩
  | @step d s prev w he _ ih =>
    subst s
    have hp : 0 < height (app.step prev w) := by omega
    rw [law.next _ _ hp] at hd
    obtain ⟨ws, hl, ht⟩ := ih (by omega)
    exact ⟨w :: ws, by simp [hl], .step w ht (hnext _ hp)⟩

/-- A finite example with one transition out of genesis and a reset.
    A universal strict increase would be inconsistent with this state space. -/
def toggle : IvcApp 2 where
  State := Bool
  TWit := Unit
  step s _ := !s
  isGenesis s := s = false
  fmt s := #[if s then 1 else 0]
  fmtSize := 1
  fmt_size := by intro s; rfl
  fmt_inj := by
    intro a b
    cases a <;> cases b <;> decide

theorem finite_example :
    HeightLaw toggle false Bool.toNat ∧
    ∃ ws, ws.length = 1 ∧ Trace toggle false ws true := by
  constructor
  · refine ⟨rfl, ?_, fun _ h => h, ?_⟩
    · change ∀ s : Bool, s.toNat = 0 ↔ s = false
      intro s
      cases s <;> decide
    · change ∀ (s : Bool) (_ : Unit), 0 < (!s).toNat → (!s).toNat = s.toNat + 1
      intro s _
      cases s <;> decide
  · exact ⟨[()], rfl, Trace.step (app := toggle) (s := false) (origin := false)
      () .start (by change true ≠ false; decide)⟩

variable [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- A compile-time check on the intended upstream statement, outside the
    default security root as of 3a936316. -/
theorem length_aware : T6Statement (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) := t6

/-- An accepted, correctly encoded instance with the authenticated height d,
    yet no exact history. The consumer must actually check its length and height. -/
def missingHistory {Ω : Type} (origin : app.State) (height : app.State → ℕ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (d L : ℕ) (instAt : ℕ → Ω → Array (Fr p))
    (proofAt : ℕ → Ω → Bytes) : Set Ω :=
  {ω | (instAt 0 ω).size = L ∧
       verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
       accumulatorOk E params vk (some enc) (instAt 0 ω) ∧
       ∃ (s : app.State) (a : KzgAcc (Fr p) G₁ G₂ Gₜ),
         instAt 0 ω = ivcInst app enc E.g1 vk.transcriptRepr s a ∧ height s = d ∧
         ¬ ∃ ws, ws.length = d ∧ Trace app origin ws s}

/-- The extra height check buys exact depth without an extra term in the
    length-aware bound. The bound itself still needs the T6 premises. -/
theorem transfer {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (origin : app.State) (height : app.State → ℕ) (law : HeightLaw app origin height)
    (V : InnerVerifier p G₁) (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (d L : ℕ) (instAt : ℕ → Ω → Array (Fr p))
    (proofAt : ℕ → Ω → Bytes) (ε : ENNReal)
    (hb : μ (IvcFails app V E Hout F params vk enc d instAt proofAt ∩
      {ω | (instAt 0 ω).size = L}) ≤ ε) :
    μ (missingHistory app origin height E Hout F params vk enc d L instAt proofAt) ≤ ε := by
  refine le_trans (MeasureTheory.measure_mono ?_) hb
  rintro ω ⟨hl, hv, ha, s, a, he, hd, hbad⟩
  refine ⟨⟨hv, ha, s, a, he, ?_⟩, hl⟩
  exact fun h => hbad (exact_history app origin height law _ h hd)

#print axioms finite_example
#print axioms length_aware
#print axioms exact_history
#print axioms transfer
end Midfall.RepairPlan.History
