import Native
import Cslib.Probability.PMF
import Cslib.Probability.StatisticalDistance
import VCVio.OracleComp.Constructions.SampleableType.Measure
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# VCVio and CSLib at the native experiment boundary

Apply these lemmas to the joint event on the setup index and the entire tape.
A distance bound for each marginal alone would not justify the transfer.
-/
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
namespace Midfall.RepairPlan.Draws
open Midfall Midfall.Halo2 Classical
open scoped NNReal ENNReal

abbrev Draw {α : Type} (T : α → ℕ) := Σ t : α, Fin (T t) → H256

instance drawNE {α : Type} [Nonempty α] (T : α → ℕ) : Nonempty (Draw T) :=
  ⟨⟨Classical.arbitrary α, fun _ => 0⟩⟩

def probability {α : Type} [Fintype α] [Nonempty α] (T : α → ℕ)
    (event : (t : α) → (Fin (T t) → H256) → Prop) : ENNReal :=
  letI : SampleableType (Draw T) := SampleableType.ofFintype _
  Pr{let w ← $ᵗ (Draw T)}[event w.1 w.2]

open Cslib.Probability.PMF

def productDraw {α : Type} [Fintype α] [Nonempty α] (T : α → ℕ) (k : ℕ)
    (hk : ∀ t, T t = k) : PMF (Draw T) :=
  let e : Draw T ≃ α × (Fin k → H256) :=
    Equiv.sigmaEquivProdOfEquiv (fun t =>
      Equiv.cast (congrArg (fun l => Fin l → H256) (hk t)))
  ((uniformOfFintype α).bind fun t =>
    (uniformOfFintype (Fin k → H256)).map fun a => (t,a)).map e.symm

theorem independent_uniform {α : Type} [Fintype α] [Nonempty α] (T : α → ℕ) (k : ℕ)
    (hk : ∀ t, T t = k) :
    productDraw T k hk = uniformOfFintype (Draw T) := by
  unfold productDraw
  dsimp only
  rw [uniformOfFintype_prod, uniformOfFintype_map_equiv]

/-- The setup and reply table can be sampled independently. The two libraries'
    uniform distributions agree on every event after retagging equal-length tables. -/
theorem cslib_probability {α : Type} [Fintype α] [Nonempty α] (T : α → ℕ) (k : ℕ)
    (hk : ∀ t, T t = k) (event : (t : α) → (Fin (T t) → H256) → Prop) :
    ((productDraw T k hk).map (fun w => decide (event w.1 w.2))) true =
      probability T event := by
  let _ : SampleableType (Draw T) := SampleableType.ofFintype _
  unfold probability
  rw [independent_uniform, PMF.map_apply, tsum_fintype, SampleableType.prEvent_uniformSample]
  simp only [uniformOfFintype_apply, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

/-- Dependent table sizes can be handled without changing the existing game. -/
theorem uniform_count {α : Type} [Fintype α] [Nonempty α] (T : α → ℕ) (k : ℕ)
    (hk : ∀ t, T t = k) (event : (t : α) → (Fin (T t) → H256) → Prop) :
    probability T event =
      ((∑ t, (Finset.univ.filter (event t)).card : ℕ) : ENNReal) /
        ((Fintype.card α : ENNReal) * 2 ^ (256 * k)) := by
  have hc : Fintype.card (Draw T) = Fintype.card α * 2 ^ (256 * k) := by
    have univ : (Finset.univ : Finset (Draw T)) =
        Finset.univ.sigma (fun t => (Finset.univ : Finset (Fin (T t) → H256))) := by
      ext w
      simp
    rw [← Finset.card_univ, univ, Finset.card_sigma]
    simp [hk, pow_mul]
  have filter : Finset.univ.filter (fun w : Draw T => event w.1 w.2) =
      Finset.univ.sigma (fun t => Finset.univ.filter (event t)) := by
    ext w
    simp
  let _ : SampleableType (Draw T) := SampleableType.ofFintype _
  unfold probability
  rw [SampleableType.prEvent_uniformSample, filter, Finset.card_sigma, hc]
  simp

theorem bool_one (u : PMF Bool) : (u false).toReal + (u true).toReal = 1 := by
  have h : ∑ b, (u b).toReal = 1 := by
    rw [← ENNReal.toReal_one, ← u.tsum_coe, tsum_fintype,
      ENNReal.toReal_sum fun a _ => u.apply_ne_top a]
  simpa [Fintype.sum_bool, add_comm] using h

theorem event {α : Type} [Fintype α] {u v : PMF α} {ε : ℝ≥0}
    (hu : StatisticallyClose u v ε) (f : α → Bool) :
    u.map f true ≤ v.map f true + (ε : ℝ≥0∞) := by
  have h := hu.map f
  let s := u.map f
  let t := v.map f
  change dist s t ≤ _ at h
  have he : (s false).toReal - (t false).toReal = (t true).toReal - (s true).toReal := by
    linarith [bool_one s, bool_one t]
  rw [Cslib.Probability.PMF.dist_eq, Fintype.sum_bool, he,
    abs_sub_comm (t true).toReal (s true).toReal] at h
  change s true ≤ t true + (ε : ℝ≥0∞)
  rw [← ENNReal.toReal_le_toReal (s.apply_ne_top true)
    (ENNReal.add_ne_top.mpr ⟨t.apply_ne_top true, ENNReal.coe_ne_top⟩),
    ENNReal.toReal_add (t.apply_ne_top true) ENNReal.coe_ne_top, ENNReal.coe_toReal]
  linarith [le_abs_self ((s true).toReal - (t true).toReal)]

theorem move {α : Type} [Fintype α] [Nonempty α] {T : α → ℕ} {k : ℕ} {hk : ∀ a, T a = k}
    {u : PMF (Draw T)} {ε : ℝ≥0} (hu : StatisticallyClose u (productDraw T k hk) ε)
    (E : (t : α) → (Fin (T t) → H256) → Prop) :
    u.map (fun w => decide (E w.1 w.2)) true ≤ probability T E + (ε : ℝ≥0∞) := by
  rw [← cslib_probability T k hk E]
  exact event hu _

/-- One distribution for both setup and replies, with the native denominator. -/
theorem native_count {p : ℕ} [Fact (Nat.Prime p)] {k : ℕ}
    (E : Fr p → (Fin k → H256) → Prop) :
    probability (fun _ : Fr p => k) E = Native.mass E :=
  uniform_count _ k (fun _ => rfl) E

theorem native_transfer {p : ℕ} [Fact (Nat.Prime p)] {k : ℕ}
    {u : PMF (Draw (fun _ : Fr p => k))} {ε : ℝ≥0}
    (hu : StatisticallyClose u (productDraw (fun _ : Fr p => k) k (fun _ => rfl)) ε)
    (E : Fr p → (Fin k → H256) → Prop) :
    u.map (fun w => decide (E w.1 w.2)) true ≤ Native.mass E + (ε : ℝ≥0∞) := by
  rw [← native_count E]
  exact move hu E

#print axioms independent_uniform
#print axioms cslib_probability
#print axioms uniform_count
#print axioms bool_one
#print axioms event
#print axioms move
#print axioms native_count
#print axioms native_transfer
end Midfall.RepairPlan.Draws
end
