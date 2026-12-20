import Midfall.Compiler.Weights.Image

/-! Public instance evaluation recovered from the actual native reader.
The signed rotation window is checked before it is narrowed to i32. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.LoweringV3.TranscriptRows
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
open NativeSchedule (mapM_runs singleton_mapM)

variable {G : Type} {vk : VerifyingKey FrR G} {inst : Array FrR}
    {x xn : FrR} {t t' : Transcript}

@[simp] theorem publicWeights_size (vk : VerifyingKey FrR G) (x xn : FrR) (n : Nat) :
    (publicWeights vk x xn n).size = n := by
  simp [publicWeights, lIRange_size]

private theorem query_public {q : Query} {v : FrR}
    (hi : q.1.index = 1) (hr : q.2.int = 0)
    (h : (readAlgebraOneInstanceQuery #[inst] 1 0
      (publicWeights vk x xn inst.size) q).run t = .ok (v,t')) :
    v = publicValue vk x xn inst := by
  unfold readAlgebraOneInstanceQuery at h
  have htake : (publicWeights vk x xn inst.size).toList.take inst.size =
      (publicWeights vk x xn inst.size).toList :=
    List.take_of_length_le (by simp)
  simp [hi, hr, htake, computeInnerProduct, StateT.run_lift] at h
  cases h
  rfl

theorem public_rows {qs : List Query} {xs : List FrR}
    (hq : ∀ q ∈ qs, q.1.index < 2 ∧ q.2.int = 0)
    (h : (qs.mapM (readAlgebraOneInstanceQuery #[inst] 1 0
      (publicWeights vk x xn inst.size))).run t = .ok (xs,t')) :
    xs.length = qs.length ∧
    restrict (fun q => !committed q) qs xs =
      List.replicate (qs.filter (fun q => !committed q)).length (publicValue vk x xn inst) := by
  have hs := mapM_runs h
  clear h
  refine ⟨hs.length_eq.symm, ?_⟩
  induction hs with
  | nil => rfl
  | @cons q v qs xs hstep _ ih =>
    obtain ⟨ha,hr⟩ := hq q List.mem_cons_self
    have htail := ih (fun q h => hq q (List.mem_cons_of_mem _ h))
    by_cases hc : q.1.index < 1
    · have hn : committed q = true := decide_eq_true hc
      simp [hn, htail]
    · obtain ⟨_, _, hv⟩ := hstep
      have he := query_public (vk := vk) (inst := inst) (by omega) hr hv
      have hn : committed q = false := by simp [committed,hc]
      simp [hn, htail, he, List.replicate_succ]

theorem native_window (inst : Array FrR) (h : inst.size < 2^31) :
    let n := ((#[#[inst]] : Array (Array (Array FrR))).toList.flatMap fun row =>
      row.toList.map (fun col => col.size)).foldl max 0
    let start := Permutation.negI32 0
    let stop := Permutation.wrapI32 (Permutation.asI32 n + 0)
    (if stop > start then
      (List.range ((stop - start).toNat)).map (fun i => start + (i : Int))
    else []) = (List.range inst.size).map Int.ofNat := by
  have hm : ((#[#[inst]] : Array (Array (Array FrR))).toList.flatMap fun row =>
      row.toList.map (fun col => col.size)).foldl max 0 = inst.size := by simp
  dsimp only
  rw [hm]
  rw [readAlgebra_rotations_zero _ h]
  simp [zeroRotations]
  generalize List.range inst.size = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons, List.map_cons, ih]; rfl

#assert_axioms public_rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_window [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

