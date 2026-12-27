import MidfallSecurity.Opening.Rounds
import Midfall.Reference.Exec.Kzg.MultiOpen
import Midfall.Reference.AccumulatorVerdict

/-!
# Opening.Code.Base: the shared vocabulary of the five code lemmas of `phases_spec`

* What this file is: the definitions the code lemmas of chapter E §5 are stated with
  (`LabelsCover`, `refVal`, `members`, `setOrder`, `interpAt`), and the facts about the
  Reference's multi-scalar multiplications (`MSMKZG`) at a general prime `p` that two of them use:
  the value of a well-formed MSM is the product of its terms, and `addMsm`, `scale`,
  `msmInnerProduct`, `collapse` act on values as expected. The MSM facts are the main package's
  `Stages/OpeningMsm.lean` facts, which are stated at the fixed prime `r`, restated at `p` with the
  same proofs.
* Where it sits: imports `Opening/Rounds`, the Reference's `MultiOpen` and `AccumulatorVerdict`
  (for `msmSpecific_eq_prod`); imported by the files of `Opening/Code/` and by `Opening/Guard`.
* Status (2026-12-27, wave 2): everything here is proved.
* What it does not do: the code lemmas themselves (the other files of `Opening/Code/`).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## Definitions -/

/-- **Labels cover points** (proposal C10): a `Linear` commitment carries at least as many labels
    as points. `buildQ` zips the terms of a commitment with its labels (`MultiOpen.lean:160-166`)
    and drops the terms beyond the labels; under this hypothesis it drops none. Other commitments
    are unconstrained. -/
def LabelsCover : CommitmentReference (Fr p) G₁ → Prop
  | .linear pts _ labels => pts.size ≤ labels.size
  | _ => True

/-- The group element a commitment reference denotes: the same definition as `Guard.comValue`
    (repeated here because the code lemmas are imported by `Guard`; `Guard.comValue_eq_refVal`
    says they agree). -/
def refVal : CommitmentReference (Fr p) G₁ → G₁
  | .onePiece _ com => com
  | .linear points scalars _ => msmSpecific scalars points

/-- **The entries of set `s`** of the grouping, in the order `buildQ` pushes them into the slot
    of `s` (`MultiOpen.lean:375-388`). -/
def members (cm : Array (CD (Fr p) G₁)) (s : ℕ) : List (CD (Fr p) G₁) :=
  cm.toList.filter (·.setIndex == s)

/-- **The order of the sets after `buildQ`**: ascending by size, then by number
    (`MultiOpen.lean:409-424`). Position `i` of the output holds set `(setOrder ps).getD i 0`. -/
def setOrder (ps : Array (Array (Fr p))) : List ℕ :=
  MultiPrepare.sortById (fun i => ((ps.getD i #[]).size, i)) (List.range ps.size)

/-- The value at `x` of the Lagrange interpolant of `evals` on `points`, nodes indexed by
    position. What the Reference's `lagrangeInterpolate` then `evalPolynomial` compute
    (`lagrangeInterpolate_sound`). -/
noncomputable def interpAt (points evals : Array (Fr p)) (x : Fr p) : Fr p :=
  (Lagrange.interpolate (Finset.range points.size) (fun k => points.getD k 0)
    (fun k => evals.getD k 0)).eval x

/-! ## Facts about well-formed MSMs, at a general prime -/

/-- **The value of a well-formed MSM is the product of its terms.** Without `Wf` it is false
    (the shortcut of `eval` for the scalars `[1]` reads `bases[0]`). Proof: as `msm_eval_wf` of
    `Stages/OpeningMsm.lean`: the shortcut case has one base; otherwise `msmSpecific_eq_prod`. -/
theorem msm_eval_wf {m : MSMKZG (Fr p) G₁} (h : m.Wf) : m.eval =
    ((m.scalars.toList.zip m.bases.toList).map fun q => gsmul q.1 q.2).prod := by
  unfold MSMKZG.eval
  split
  next h1 =>
    -- the short cut: one scalar, so one point
    have hb : m.bases.toList.length = 1 := by
      rw [Array.length_toList, ← h.1, ← Array.length_toList, h1]; rfl
    obtain ⟨b, e⟩ := List.length_eq_one_iff.mp hb
    have hb' : m.bases = [b].toArray := by rw [← e]
    rw [h1, e, hb']
    simp [gsmul_one]
  next => exact msmSpecific_eq_prod _ _

/-- `addMsm` keeps `Wf`. -/
theorem wf_addMsm {m n : MSMKZG (Fr p) G₁} (hm : m.Wf) (hn : n.Wf) : (m.addMsm n).Wf := by
  obtain ⟨a, b⟩ := hm
  obtain ⟨c, d⟩ := hn
  exact ⟨by simp [MSMKZG.addMsm, a, c], by simp [MSMKZG.addMsm, b, d]⟩

/-- `scale` keeps `Wf`. -/
theorem wf_scale {m : MSMKZG (Fr p) G₁} (hm : m.Wf) (s : Fr p) : (m.scale s).Wf :=
  ⟨by simp [MSMKZG.scale, hm.1], hm.2⟩

/-- **The value of two MSMs in a row** is the product of the values. -/
theorem eval_addMsm {m n : MSMKZG (Fr p) G₁} (hm : m.Wf) (hn : n.Wf) :
    (m.addMsm n).eval = m.eval * n.eval := by
  rw [msm_eval_wf (wf_addMsm hm hn), msm_eval_wf hm, msm_eval_wf hn, ← List.prod_append,
    ← List.map_append, ← List.zip_append (by simpa using hm.1)]
  simp [MSMKZG.addMsm]

/-- `gsmul` distributes over the product of a list. -/
theorem gsmul_list_prod' (s : Fr p) (l : List G₁) :
    gsmul s l.prod = (l.map (gsmul s)).prod := by
  induction l with
  | nil => exact gsmul_one_pt s
  | cons a l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih, gsmul_mul]

/-- **The value of an MSM with every scalar times `s`** is `s` times the value. -/
theorem eval_scale {m : MSMKZG (Fr p) G₁} (hm : m.Wf) (s : Fr p) :
    (m.scale s).eval = gsmul s m.eval := by
  rw [msm_eval_wf (wf_scale hm s), msm_eval_wf hm, gsmul_list_prod', List.map_map]
  simp only [MSMKZG.scale, Array.toList_map, List.zip_map_left, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun b _ => ?_)
  simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, id]
  rw [mul_comm, gsmul_mul_gsmul]

/-- **Rust's `msm_inner_product` loop**, from any start: the value is the start's value times the
    values, each times its scalar. Proof: induction on the list (`eval_addMsm`, `eval_scale`). -/
theorem innerProduct_eval : ∀ (l : List (MSMKZG (Fr p) G₁ × Fr p)) (a : MSMKZG (Fr p) G₁), a.Wf →
    (∀ x ∈ l, x.1.Wf) →
    (l.foldl (fun acc (msm, s) => acc.addMsm (msm.scale s)) a).Wf ∧
    (l.foldl (fun acc (msm, s) => acc.addMsm (msm.scale s)) a).eval =
      a.eval * (l.map fun x => gsmul x.2 x.1.eval).prod
  | [], a, ha, _ => ⟨ha, by simp⟩
  | (m, s) :: l, a, ha, h => by
      have hm : m.Wf := h (m, s) List.mem_cons_self
      obtain ⟨h1, h2⟩ := innerProduct_eval l (a.addMsm (m.scale s)) (wf_addMsm ha (wf_scale hm s))
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, h2.trans ?_⟩
      rw [eval_addMsm ha (wf_scale hm s), eval_scale hm, List.map_cons, List.prod_cons, mul_assoc]

/-- The empty MSM is well formed and has value `1`. -/
theorem init_wf_eval : (MSMKZG.init : MSMKZG (Fr p) G₁).Wf ∧
    (MSMKZG.init : MSMKZG (Fr p) G₁).eval = 1 :=
  ⟨⟨rfl, rfl⟩, by rw [msm_eval_wf ⟨rfl, rfl⟩]; rfl⟩

/-- **`msmInnerProduct` of well-formed MSMs** is well formed and its value is the product of the
    values, each times its scalar (the zip truncates to the shorter list). -/
theorem msmInnerProduct_eval (ms : Array (MSMKZG (Fr p) G₁)) (ss : Array (Fr p))
    (hw : ∀ m ∈ ms.toList, m.Wf) :
    (msmInnerProduct ms ss).Wf ∧ (msmInnerProduct ms ss).eval =
      ((ms.toList.zip ss.toList).map fun x => gsmul x.2 x.1.eval).prod := by
  obtain ⟨h1, h2⟩ := innerProduct_eval (ms.toList.zip ss.toList) MSMKZG.init init_wf_eval.1
    fun x hx => hw _ (List.of_mem_zip hx).1
  refine ⟨h1, ?_⟩
  unfold msmInnerProduct
  rw [h2, init_wf_eval.2, one_mul]

/-- Replacing an MSM by its value does not panic when it is well formed. -/
theorem collapse_ok {m : MSMKZG (Fr p) G₁} (h : m.Wf) :
    m.collapse = .ok (MSMKZG.fromBase m.eval) := by
  unfold MSMKZG.collapse MSMKZG.evalChecked
  rw [ite_eq_right]
  · rfl
  · rintro ⟨h1, h2⟩
    have h3 := congrArg List.length h1
    rw [Array.length_toList, h.1.trans h2] at h3
    cases h3

/-- **A product of scalar multiples of one point** is the scalar multiple by the sum. -/
theorem prod_map_gsmul {α : Type} (f : α → Fr p) (Q : G₁) (l : List α) :
    (l.map fun x => gsmul (f x) Q).prod = gsmul (l.map f).sum Q := by
  induction l with
  | nil => exact (gsmul_zero Q).symm
  | cons a l ih => rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.sum_cons, gsmul_add]

end Midfall.Security.Opening
