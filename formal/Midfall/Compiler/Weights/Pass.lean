import Midfall.Compiler.Weights.Reader
import Midfall.Compiler.Transcript.Pass

/-! Exact native read order. Every scalar spill corresponds to its
particular tmRead, not just to an endpoint or a total byte count. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.CheckedGenerator.Parser (Pass)
open Midfall.LoweringV3 (tmReadN_size parseTrace_shapes)
open Midfall.LoweringV3.TranscriptRows (readAlgebraOneInstanceQuery)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)

variable {A B G : Type} {vk : VerifyingKey FrR G} {g1 : G1Codec G} {xc : G} {inst : Array FrR}
    {tr : Trace G} {alg : Algebra G} {t t₁ t' : Transcript}

private theorem singleton {x : A} {ys : List B} {f : A → TranscriptM B}
    (h : ([x].mapM f).run t = .ok (ys,t')) :
    ∃ y, ys = [y] ∧ (f x).run t = .ok (y,t') := by
  rw [List.mapM_cons, List.mapM_nil] at h
  obtain ⟨_,_,hy,h1⟩ := run_bind_ok h
  obtain ⟨_,_,he,h2⟩ := run_bind_ok h1
  cases he
  cases h2
  exact ⟨_,rfl,hy⟩

private theorem lift_state {x : Except Fault A} {y : A}
    (h : (StateT.lift x : TranscriptM A).run t = .ok (y,t')) : t' = t := by
  cases x <;> cases h
  rfl

private theorem instance_pass {qs : List Query} {vs : List FrR}
    {row : Array (Array FrR)} {maxRot : Int} {weights : Array FrR}
    (h : (qs.mapM (readAlgebraOneInstanceQuery row 1 maxRot weights)).run t = .ok (vs,t')) :
    Pass (hashableFr (p := r)) t (restrict committed qs vs) t' := by
  induction qs generalizing vs t with
  | nil =>
    rw [List.mapM_nil] at h
    cases h
    exact .nil _
  | cons q qs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨v,u,hv,h1⟩ := run_bind_ok h
    obtain ⟨xs,_,hs,h2⟩ := run_bind_ok h1
    cases h2
    have ht := ih hs
    rw [restrict_cons]
    by_cases hc : q.1.index < 1
    · rw [ite_eq_left (show committed q = true from decide_eq_true hc)]
      rw [readAlgebraOneInstanceQuery, ite_eq_left hc] at hv
      exact .cons hv ht
    · rw [ite_eq_right (show ¬ committed q = true from by exact fun e => hc (of_decide_eq_true e))]
      rw [readAlgebraOneInstanceQuery, ite_eq_right hc] at hv
      dsimp only at hv
      split at hv
      · cases hv
      split at hv
      · rw [← lift_state hv]
        exact ht
      · obtain ⟨_,_,he,_⟩ := run_bind_ok hv
        cases he

private theorem fixed_state {cs : ConstraintSystem FrR} {steps : List (Nat × Query)}
    {raw out : List FrR}
    (h : (steps.foldlM (fixedStep cs) raw).run t = .ok (out,t')) : t' = t := by
  induction steps generalizing raw t with
  | nil =>
    rw [List.foldlM_nil] at h
    cases h
    rfl
  | cons p ps ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_,_,he,h1⟩ := run_bind_ok h
    rw [ih h1]
    unfold fixedStep at he
    split at he
    · exact lift_state he
    · cases he; rfl

private theorem fixed_pass {cs : ConstraintSystem FrR} {out : Array FrR}
    (hc : Readable cs) (h : (Verifier.readFixedEvals cs).run t = .ok (out,t')) :
    Pass (hashableFr (p := r)) t (restrict (ordinary cs) cs.fixedQueries.toList out.toList) t' := by
  obtain ⟨raw,t₂,hr,hval⟩ := (fixed_rows hc h).2.2
  rw [hval]
  unfold Verifier.readFixedEvals at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,he,_⟩ := run_bind_ok h
    cases he
  obtain ⟨_,_,hraw,h1⟩ := run_bind_ok h
  obtain ⟨_,_,hrest,h2⟩ := run_bind_ok h1
  cases h2
  rw [hr] at hraw
  cases hraw
  rw [fixed_state (cs := cs) hrest]
  exact Pass.many hr

private theorem forIn_pass {xs : List A} {seed ys : Array B}
    {f : A → Array B → TranscriptM (ForInStep (Array B))} (expand : B → List FrR)
    (h : (forIn xs seed f).run t = .ok (ys,t'))
    (hf : ∀ x acc a v b, (f x acc).run a = .ok (v,b) →
      ∃ y, v = .yield (acc.push y) ∧ Pass (hashableFr (p := r)) a (expand y) b) :
    ∃ zs, ys.toList = seed.toList ++ zs ∧ Pass (hashableFr (p := r)) t (zs.flatMap expand) t' := by
  induction xs generalizing seed t with
  | nil =>
    rw [List.forIn_nil] at h
    cases h
    exact ⟨[],(List.append_nil _).symm,.nil _⟩
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    obtain ⟨v,u,hv,hr⟩ := run_bind_ok h
    obtain ⟨y,rfl,hy⟩ := hf x seed t v u hv
    obtain ⟨zs,he,hp⟩ := ih (seed := seed.push y) (t := u) hr
    exact ⟨y::zs,by simpa using he,hy.append hp⟩

private theorem permutation_pass {pc : Permutation.Committed G}
    {ev : Permutation.Evaluated FrR G}
    (h : (pc.evaluate (p := r)).run t = .ok (ev,t')) :
    Pass (hashableFr (p := r)) t (ev.sets.toList.flatMap setWords) t' := by
  unfold Permutation.Committed.evaluate at h
  dsimp only at h
  obtain ⟨sets,_,hs,hrest⟩ := run_bind_ok h
  cases hrest
  obtain ⟨zs,he,hp⟩ := forIn_pass setWords hs (by
    intro i acc a v b hstep
    obtain ⟨_,_,ha,h1⟩ := run_bind_ok hstep
    obtain ⟨_,_,hb,h2⟩ := run_bind_ok h1
    split at h2
    · obtain ⟨_,_,hc,h3⟩ := run_bind_ok h2
      simp only [pure_bind] at h3
      cases h3
      exact ⟨_,rfl,.cons ha (.cons hb (.single hc))⟩
    · simp only [pure_bind] at h2
      cases h2
      exact ⟨_,rfl,.cons ha (.single hb)⟩)
  change Pass _ _ (sets.toList.flatMap setWords) _
  rw [he]
  exact hp

private theorem sigma_pass {key : Permutation.VerifyingKey G}
    {ev : Permutation.CommonEvaluated FrR}
    (h : (key.evaluate (p := r)).run t = .ok (ev,t')) :
    Pass (hashableFr (p := r)) t ev.permutationEvals.toList t' := by
  unfold Permutation.VerifyingKey.evaluate at h
  obtain ⟨_,_,he,h1⟩ := run_bind_ok h
  cases h1
  exact Pass.many he

private theorem lookup_pass {pc : Logup.Committed G} {ev : Logup.Evaluated FrR G}
    (h : (pc.evaluate (p := r)).run t = .ok (ev,t')) :
    Pass (hashableFr (p := r)) t (lookupWords ev.evaluated) t' := by
  unfold Logup.Committed.evaluate at h
  obtain ⟨_,_,ha,h1⟩ := run_bind_ok h
  obtain ⟨_,_,hb,h2⟩ := run_bind_ok h1
  obtain ⟨_,_,hc,h3⟩ := run_bind_ok h2
  obtain ⟨_,_,hd,h4⟩ := run_bind_ok h3
  cases h4
  exact .cons ha ((Pass.many hb).append (.cons hc (.single hd)))

private theorem trash_pass {pc : Trash.Committed G} {ev : Trash.Evaluated FrR G}
    (h : (pc.evaluate (p := r)).run t = .ok (ev,t')) :
    Pass (hashableFr (p := r)) t [ev.evaluated.trashEval] t' := by
  unfold Trash.Committed.evaluate at h
  obtain ⟨_,_,ha,h1⟩ := run_bind_ok h
  cases h1
  exact .single ha

private theorem flat_single (xs : List A) (f : A → B) :
    xs.flatMap (fun a => [f a]) = xs.map f := by
  induction xs <;> simp [*]

set_option maxHeartbeats 1300000 in
theorem evaluations_pass (hc : Readable vk.cs)
    (hparse : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t = .ok (tr,t₁))
    (hread : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t')) :
    ∃ u v, Pass (hashableG1 g1) t₁ alg.quotientLimbComs.toList u ∧
      (tmSqueezeChallenge (p := r)).run u = .ok (alg.x,v) ∧
      Pass (hashableFr (p := r)) v (evaluations vk alg) t' := by
  obtain ⟨hp,_,hl,_,ht,_⟩ := parseTrace_shapes _ _ _ _ _ hparse
  obtain ⟨pc,hps⟩ := Array.size_eq_one_iff.mp hp
  obtain ⟨ls,hls⟩ := Array.size_eq_one_iff.mp hl
  obtain ⟨ts,hts⟩ := Array.size_eq_one_iff.mp ht
  rw [hps,hls,hts] at hread
  unfold Verifier.readAlgebra at hread
  obtain ⟨_,u,hlimbs,h1⟩ := run_bind_ok hread
  obtain ⟨_,v,hx,h2⟩ := run_bind_ok h1
  obtain ⟨_,_,hmin,h3⟩ := run_bind_ok h2
  obtain ⟨_,_,hi,h4⟩ := run_bind_ok h3
  obtain ⟨_,_,ha,h5⟩ := run_bind_ok h4
  obtain ⟨_,_,hf,h6⟩ := run_bind_ok h5
  obtain ⟨_,_,hs,h7⟩ := run_bind_ok h6
  obtain ⟨_,_,hp,h8⟩ := run_bind_ok h7
  obtain ⟨_,_,hl,h9⟩ := run_bind_ok h8
  obtain ⟨_,_,ht,h10⟩ := run_bind_ok h9
  cases h10
  obtain ⟨_,rfl,hir⟩ := singleton (x := #[inst]) hi
  obtain ⟨_,rfl,har⟩ := singleton (x := 0) ha
  obtain ⟨_,rfl,hpr⟩ := singleton (x := pc) hp
  obtain ⟨_,rfl,hlr⟩ := singleton (x := ls) hl
  obtain ⟨_,rfl,htr⟩ := singleton (x := ts) ht
  refine ⟨u,v,Pass.many hlimbs,hx,?_⟩
  have he := ((((((instance_pass hir).append (Pass.many har)).append
    (fixed_pass hc hf)).append (sigma_pass hs)).append (permutation_pass hpr)).append
    (Pass.mapM (fun e => lookupWords e.evaluated) hlr (fun _ _ _ _ _ => lookup_pass))).append
    (Pass.mapM (fun e => [e.evaluated.trashEval]) htr (fun _ _ _ _ _ => trash_pass))
  rw [lift_state hmin] at he
  simpa [evaluations, stream, atTrace, List.flatMap_map, Function.comp_def,
    flat_single] using he

#assert_axioms evaluations_pass [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

