import Midfall.Compiler.Opening.Columns

/-!
Substitution through the two permutation passes and through each
log-derivative lookup and trash row. The reverse permutation tail is
kept intact, including the optional last evaluation field.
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

theorem ok_bind {A B : Type} {m : Except Fault A} {f : A → Except Fault B} {a : A}
    {b : B} (hm : m = .ok a) (hf : f a = .ok b) : (m >>= f) = .ok b := by
  rw [hm]
  exact hf

theorem Rename.permutation (hl : u.label = sourceLabel)
    {e : Permutation.Evaluated FrR Nat} {d : EvaluationDomain FrR}
    {x : FrR} {bf : Nat} {q : Array (Query Nat)}
    (h : e.queries d bf x 0 = .ok q) :
    (mapPerm u.point u.eval e).queries d bf (u.scale x) 0 = .ok (q.map u.query) := by
  unfold Permutation.Evaluated.queries at *
  obtain ⟨a,ha,h1⟩ := except_bind_ok h
  obtain ⟨b,hb,h2⟩ := except_bind_ok h1
  cases h2
  simp only [mapPerm,Array.size_map,Array.toList_map,List.zip_map_right,List.mapM_map]
  refine ok_bind (map_run (List.map u.query) ha ?_) ?_
  · rintro ⟨i,s⟩ out ho
    obtain ⟨c,hc,h3⟩ := except_bind_ok ho
    obtain ⟨c',hc',h4⟩ := except_bind_ok h3
    cases h4
    dsimp only [Function.comp_apply,Prod.map,id_eq]
    rw [map_index u.point hc,map_index u.point hc']
    simp only [Bind.bind,Except.bind,u.rotate,List.map_cons,List.map_nil,query,hl]
    rfl
  refine ok_bind (map_run (List.map u.query) hb ?_) ?_
  · intro i out ho
    obtain ⟨s,hs,h3⟩ := except_bind_ok ho
    obtain ⟨c,hc,h4⟩ := except_bind_ok h3
    cases he : s.permutationProductLastEval <;> rw [he] at h4 <;> cases h4
    rw [map_index (mapSet u.eval) hs,map_index u.point hc]
    simp only [Bind.bind,Except.bind,mapSet,he,Option.map_some,u.rotate,
      List.map_singleton,query,hl]
    simp only [VerifierQuery.new,sourceLabel,ref,Pure.pure,Except.pure]
  simp only [Array.map_append,List.map_toArray,List.map_flatten]
  rfl

theorem Rename.lookup (hl : u.label = sourceLabel) (e : Logup.Evaluated FrR Nat)
    (d : EvaluationDomain FrR) (x : FrR) (i : Nat) :
    (mapLookup u.point u.eval e).queries d (u.scale x) 0 i = (e.queries d x 0 i).map u.query := by
  simp only [Logup.Evaluated.queries,mapLookup,mapComms,mapEvals,u.rotate,
    Array.toList_map,Array.size_map,List.zip_map]
  simp only [List.zip_map_right,List.map_map,List.map_toArray,List.map_append,List.map_cons,
    List.map_nil,query,hl,VerifierQuery.new,ref,sourceLabel]
  congr 4
  funext p
  obtain ⟨j,c,v⟩ := p
  simp only [Function.comp_apply,query,hl]
  rfl

theorem Rename.trash (hl : u.label = sourceLabel) (e : Trash.Evaluated FrR Nat)
    (x : FrR) (i : Nat) :
    (mapTrash u.point u.eval e).queries (u.scale x) 0 i = (e.queries x 0 i).map u.query := by
  apply Array.toList_inj.mp
  simp only [Array.toList_map,Trash.Evaluated.queries,List.map_singleton,query,hl]
  rfl

theorem Rename.proof (hl : u.label = sourceLabel) (c : Collector Nat) {out : List (Query Nat)}
    (h : perProofQueries 1 c.vk c.x 0 c.committed c.inst c.advice c.adv c.perm c.lookup c.trash =
      .ok out) :
    let w := u.collector c
    perProofQueries 1 w.vk w.x 0 w.committed w.inst w.advice w.adv w.perm w.lookup w.trash =
      .ok (out.map u.query) := by
  obtain ⟨adv,inst,bf,perm,_,_,ha,hi,hbf,hp,rfl,rfl,rfl⟩ :=
    perProofQueries_parts _ _ _ _ _ _ _ _ _ _ _ _ h
  dsimp only [collector]
  unfold perProofQueries
  refine ok_bind (map_run (List.map u.query) ha (fun _ _ h => u.advice hl h)) ?_
  refine ok_bind (map_run (List.map u.query) hi (fun _ _ h => u.instanceQ hl h)) ?_
  refine ok_bind hbf ?_
  refine ok_bind (u.permutation hl hp) ?_
  simp only [Array.size_map,Array.toList_map,List.zip_map_right,List.flatMap_map,
    List.map_append,List.map_flatten,List.map_flatMap,Prod.map,id_eq]
  simp only [mapVK,u.lookup hl,u.trash hl,Array.toList_map]
  rfl

#assert_axioms Rename.proof [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
