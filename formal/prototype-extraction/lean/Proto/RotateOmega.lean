/- Trial 3. The Rust function is the unchanged `EvaluationDomain::rotate_omega`
   (`proofs/src/poly/domain.rs:410-418`), and it calls the translated `pow_vartime` of the crate `ff`.

   Main result: `rotate_omega_same`. The translated function returns the port's
   `EvaluationDomain.rotateOmega` for every rotation of type `i32`, negative ones included.

   How it is proved: `bits` says what the inner loop of the power does (induction over the number of
   bits left), `pow_vartime_one` runs the outer loop once (the exponent has one word), and the rest
   is two casts of integers. -/
import Proto.Rel
import Midfall.Reference.Exec.Domain
import Midfall.Proofs.Domain
open Aeneas Aeneas.Std Result ControlFlow
open Extracted
namespace Proto
open Midfall Midfall.Halo2
variable {p : ℕ} [Fact (Nat.Prime p)]

@[simp] theorem fr₀_square (a : Fr p) : (frField₀ p).square a = ok (a * a) := rfl
@[simp] theorem fr₀_one : (frField₀ p).ONE = ok 1 := rfl
@[simp] theorem fr₀_mul_assign (a b : Fr p) :
    (frField₀ p).coreopsarithMulAssignSelfSharedSelfInst.mul_assign a b = ok (a * b) := rfl

/-- The comparison of two `i32` is the comparison of their values. -/
theorem lt_i32 (a b : Std.I32) :
    core.iter.range.StepI32.partialOrdInst.lt a b = ok (decide (a.val < b.val)) := rfl

/-- A reversed range `0..k` of `i32` gives `k - 1` first. The library has this for unsigned
    integers only. -/
theorem back_next {e : Std.I32} (k : Nat) (h : e.val = k + 1) :
    ∃ j : Std.I32, j.val = k ∧
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) ⟨⟨0#i32, e⟩⟩ =
        ok (some j, ⟨⟨0#i32, j⟩⟩) := by
  have hlt : core.iter.range.StepI32.partialOrdInst.lt 0#i32 e = ok true := by
    rw [lt_i32]; simp [h]
  have hb := e.hBounds
  have h1 : (1#usize).val = 1 := by simp
  refine ⟨IScalar.ofIntCore (ty := .I32) (e.val - 1) (by omega), by simp [h], ?_⟩
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp only [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, hlt]
  have hbk : core.iter.range.Step.backward_checked core.iter.range.StepI32 e 1#usize =
      ok (some (IScalar.ofIntCore (ty := .I32) (e.val - 1) (by omega))) := by
    show core.iter.range.IScalarStep.backward_checked e 1#usize = _
    unfold core.iter.range.IScalarStep.backward_checked
    simp [show (1 : ℤ) ≤ e.val by omega]
  simp [hbk]

/-- The empty reversed range gives nothing. -/
theorem back_end :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
        (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepI32) ⟨⟨0#i32, 0#i32⟩⟩ =
        ok (none, ⟨⟨0#i32, 0#i32⟩⟩) := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  simp [core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, lt_i32]

/-- One word, from bit `k - 1` down: square, and multiply where the bit is set. -/
theorem bits (a : Fr p) (w : Std.U64) : ∀ (k : Nat) (e : Std.I32) (r : Fr p), e.val = k → k ≤ 64 →
    ff.Field.pow_vartime.default_loop0_loop0 (frField₀ p) ⟨⟨0#i32, e⟩⟩ a r w =
      ok (r ^ 2 ^ k * a ^ (w.val % 2 ^ k)) := by
  intro k
  induction k with
  | zero =>
    intro e r he _
    obtain rfl : e = 0#i32 := IScalar.eq_of_val_eq (by simpa using he)
    refine loop_done ?_
    simp [ff.Field.pow_vartime.default_loop0_loop0.body, back_end, Nat.mod_one]
  | succ k ih =>
    intro e r he hk
    obtain ⟨j, hj, hn⟩ := back_next k (by simpa using he)
    obtain ⟨s, hs, hsv, -⟩ := spec_imp_exists
      (UScalar.ShiftRight_IScalar_spec w j (by omega) (by simp [hj]; omega))
    have hs' : (s &&& 1#u64).val = w.val / 2 ^ k % 2 := by
      simp [hsv, IScalar.toNat, hj, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
    have hm : w.val % 2 ^ (k + 1) = 2 ^ k * (w.val / 2 ^ k % 2) + w.val % 2 ^ k := by
      rw [pow_succ, Nat.mod_mul]; ring
    by_cases hb : (s &&& 1#u64) = 1#u64
    · have h1 : w.val / 2 ^ k % 2 = 1 := by rw [← hs', hb]; simp
      refine (loop_cont ?_).trans ((ih j (r * r * a) hj (by omega)).trans ?_)
      · simp [ff.Field.pow_vartime.default_loop0_loop0.body, hn, hs, hb, lift]
      · rw [hm, h1]; congr 1; ring
    · have h0 : w.val / 2 ^ k % 2 = 0 := by
        have : ¬ (s &&& 1#u64).val = 1 := fun h => hb (UScalar.eq_of_val_eq (by simpa using h))
        omega
      refine (loop_cont ?_).trans ((ih j (r * r) hj (by omega)).trans ?_)
      · simp [ff.Field.pow_vartime.default_loop0_loop0.body, hn, hs, hb, lift]
      · rw [hm, h0]; congr 1; ring

/-- **Rust's `pow_vartime`, on one word, is the power.** -/
theorem pow_vartime_one (a : Fr p) (w : Std.U64) :
    (frField p).pow_vartime (Array.Insts.CoreConvertAsRefSlice Std.U64 1#usize) a
      (Array.make 1#usize [w]) = ok (a ^ w.val) := by
  show ff.Field.pow_vartime.default (frField₀ p) _ a _ = _
  unfold ff.Field.pow_vartime.default
  have hs : ∃ sl : Slice Std.U64, sl.val = [w] ∧
      Array.Insts.CoreConvertAsRefSlice.as_ref (Array.make 1#usize [w]) = ok sl :=
    ⟨_, by simp, rfl⟩
  obtain ⟨sl, hv, hs⟩ := hs
  have hd : sl.val.length = 1 := by simp [hv]
  obtain ⟨⟨o, r⟩, hr, h1, h2, h3⟩ := spec_imp_exists
    (core.slice.iter.IteratorSliceIter.next_back.spec ⟨sl, 0⟩ (by simp [hd]))
  simp only [hv] at h1 h2 h3
  have hend : core.slice.iter.IteratorSliceIter.next_back r = ok (none, r) := by
    unfold core.slice.iter.IteratorSliceIter.next_back
    simp [h2, h3]
  simp [hs, core.slice.Slice.iter,
    core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
  refine (loop_cont (y := (⟨r⟩, a ^ w.val)) ?_).trans (loop_done ?_)
  · simp [ff.Field.pow_vartime.default_loop0.body,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, hr, h1,
      core.iter.traits.iterator.Iterator.rev.trait_default,
      core.iter.traits.iterator.Iterator.rev.default, bits a w 64 64#i32 1 (by simp) le_rfl]
  · simp [ff.Field.pow_vartime.default_loop0.body,
      core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next, hend]

/-- A domain of the extraction and one of the port: the two fields that a rotation reads. -/
def RelDomain (d : poly.domain.EvaluationDomain (Fr p)) (d' : EvaluationDomain (Fr p)) : Prop :=
  d.omega = d'.getOmega ∧ d.omega_inv = d'.getOmegaInv

/-- **The unchanged `rotate_omega` and the port agree**, for every rotation of type `i32`. -/
theorem rotate_omega_same {Repr : Type} (I : ff.WithSmallOrderMulGroup (Fr p) Repr 3#u8)
    (hI : I.PrimeFieldInst.FieldInst = frField p) {d : poly.domain.EvaluationDomain (Fr p)}
    {d' : EvaluationDomain (Fr p)} (hd : RelDomain d d') (v : Fr p) (r : Std.I32) :
    poly.domain.EvaluationDomain.rotate_omega I d v r =
      ok (d'.rotateOmega v (.value r.val)) := by
  have hb := r.hBounds
  unfold poly.domain.EvaluationDomain.rotate_omega EvaluationDomain.rotateOmega
  by_cases h : r.val ≥ 0
  · have hc : (IScalar.hcast .U64 r).val = r.val.toNat := by
      have := IScalar.hcast_inBounds_spec .U64 r (by scalar_tac)
      simp only [lift, WP.spec_ok] at this
      omega
    simp [hI, h, poly.domain.EvaluationDomain.get_omega, lift, pow_vartime_one, hc, hd.1,
      Midfall.Proofs.powVartime_eq, Rotation.int, show r ≥ 0#i32 by scalar_tac]
  · have hc : ∃ m : Std.U64, core.num.I64.unsigned_abs (IScalar.cast .I64 r) = ok m ∧
        m.val = r.val.natAbs := by
      have := IScalar.cast_inBounds_spec .I64 r (by scalar_tac)
      simp only [lift, WP.spec_ok] at this
      have hlt : r.val.natAbs < 2 ^ 64 := by scalar_tac
      refine ⟨_, by unfold core.num.I64.unsigned_abs; rw [this]; exact dite_eq_left hlt, ?_⟩
      show (BitVec.ofNat 64 r.val.natAbs).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    obtain ⟨m, hm, hv⟩ := hc
    simp [hI, h, poly.domain.EvaluationDomain.get_omega_inv, lift, pow_vartime_one, hm, hv, hd.2,
      Midfall.Proofs.powVartime_eq, Rotation.int, show ¬ r ≥ 0#i32 by scalar_tac]
#print axioms rotate_omega_same
end Proto
