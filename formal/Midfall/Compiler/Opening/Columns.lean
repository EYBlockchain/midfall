import Midfall.Compiler.Opening.Collector

/-!
Preservation of the three indexed column-query functions. Each source
index is looked up in the same array before and after substitution.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)

open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn perProofQueries
  perProofQueries_parts except_bind_ok)
variable {G : Type} {u : Rename G}

theorem map_index {A B : Type} {xs : Array A} {i : Nat} {site : String} {x : A}
    (f : A → B) (h : Permutation.atIndex xs i site = .ok x) :
    Permutation.atIndex (xs.map f) i site = .ok (f x) := by
  unfold Permutation.atIndex at *
  rw [Array.getElem?_map]
  cases hi : xs[i]? <;> rw [hi] at h <;> cases h
  rfl

theorem map_run {A B C : Type} {xs : List A} {ys : List B}
    {f : A → Except Fault B} {g : A → Except Fault C}
    (k : B → C) (h : xs.mapM f = .ok ys)
    (hg : ∀ x y, f x = .ok y → g x = .ok (k y)) :
    xs.mapM g = .ok (ys.map k) := by
  induction xs generalizing ys with
  | nil => rw [List.mapM_nil] at h; cases h; rfl
  | cons x xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨y,hy,h1⟩ := except_bind_ok h
    obtain ⟨zs,hz,h2⟩ := except_bind_ok h1
    cases h2
    rw [List.mapM_cons,hg _ _ hy,ih hz]
    rfl

theorem Rename.rotate (u : Rename G) (d : EvaluationDomain FrR) (x : FrR) (r : Rotation) :
    d.rotateOmega (u.scale x) r = u.scale (d.rotateOmega x r) := by
  simp only [EvaluationDomain.rotateOmega,scale]
  split <;> rw [mul_assoc]

variable {vk : VerifyingKey FrR Nat} {x : FrR} {ac : Array Nat} {ae : Array FrR}
  {q : Nat × Column × Rotation}

theorem Rename.advice (hl : u.label = sourceLabel) {out : List (Query Nat)}
    (h : adviceQueryFn vk x ac ae 0 q = .ok out) :
    adviceQueryFn (mapVK u.point vk) (u.scale x) (ac.map u.point) (ae.map u.eval) 0 q =
      .ok (out.map u.query) := by
  unfold adviceQueryFn at *
  obtain ⟨c,hc,h1⟩ := except_bind_ok h
  obtain ⟨v,hv,h2⟩ := except_bind_ok h1
  cases h2
  rw [map_index u.point hc,map_index u.eval hv]
  simp only [mapVK,Bind.bind,Except.bind,u.rotate,List.map_singleton,query,hl]
  rfl

theorem Rename.instanceQ (hl : u.label = sourceLabel) {out : List (Query Nat)}
    (h : instanceQueryFn 1 vk x ac ae 0 q = .ok out) :
    instanceQueryFn 1 (mapVK u.point vk) (u.scale x) (ac.map u.point) (ae.map u.eval) 0 q =
      .ok (out.map u.query) := by
  unfold instanceQueryFn at *
  split at h
  next hj =>
    obtain ⟨c,hc,h1⟩ := except_bind_ok h
    obtain ⟨v,hv,h2⟩ := except_bind_ok h1
    cases h2
    rw [ite_eq_left hj,map_index u.point hc,map_index u.eval hv]
    simp only [mapVK,Bind.bind,Except.bind,u.rotate,List.map_singleton,query,hl]
    rfl
  next hj =>
    cases h
    rw [ite_eq_right hj]
    rfl

theorem Rename.fixed (hl : u.label = sourceLabel) {out : Query Nat}
    (h : fixedQueryFn vk x ae q = .ok out) :
    fixedQueryFn (mapVK u.point vk) (u.scale x) (ae.map u.eval) q = .ok (u.query out) := by
  unfold fixedQueryFn at *
  obtain ⟨c,hc,h1⟩ := except_bind_ok h
  obtain ⟨v,hv,h2⟩ := except_bind_ok h1
  cases h2
  simp only [mapVK,map_index u.point hc,map_index u.eval hv,Bind.bind,Except.bind,
    u.rotate,query,hl]
  rfl

theorem Rename.sigma (hl : u.label = sourceLabel) (c : Permutation.CommonEvaluated FrR)
    (k : Permutation.VerifyingKey Nat) (x : FrR) :
    (Permutation.CommonEvaluated.mk (c.permutationEvals.map u.eval)).queries
        ⟨k.commitments.map u.point⟩ (u.scale x) =
      (c.queries k x).map u.query := by
  simp only [Permutation.CommonEvaluated.queries,Array.toList_map,List.zip_map,List.length_map]
  simp only [List.zip_map_right,List.map_map,List.map_toArray]
  apply congrArg List.toArray
  apply List.map_congr_left
  rintro ⟨i,q,e⟩ _
  simp only [Function.comp_apply,query,hl]
  rfl

#assert_axioms Rename.advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rename.sigma [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
