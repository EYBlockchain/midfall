import Midfall.Compiler.Coverage.Flow.PcsCommitRows

/-! Compiler rotation vectors decode at the native catalog indices, without point collisions. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section


variable {xs ys : List Int} {ix : List Nat} {ps : List (List Int)} {t : Pcs.Index}

def pointArray (v : Key) (xs : List Int) := (xs.map (Pcs.point v)).toArray

def readArray (v : Key) (qs : List Generator.Query) (p : List Nat × Nat) :=
  (p.1.filterMap (fun i => listAt (pts v qs) i)).toArray

theorem retrieved (v : Key) (qs : List Generator.Query)
    (h : Pcs.Retrieval (firsts (rot qs)) ix ys) :
    ix.filterMap (fun i => listAt (pts v qs) i) = ys.map (Pcs.point v) := by
  induction h with
  | nil => rfl
  | @cons i x is xs he _ ih =>
    have hi : listAt (pts v qs) i = some (Pcs.point v x) := by
      obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp he
      rw [pts,listAt_eq_getElem _ _ (by rw [List.length_map];exact hi),List.getElem_map]
    rw [List.filterMap_cons,hi,List.map_cons,ih]

theorem retrieved_nd (h : Pcs.Retrieval xs ix ys) (hd : xs.Nodup) (hi : ix.Nodup) : ys.Nodup := by
  induction h with
  | nil => exact List.nodup_nil
  | @cons i x is xs he hp ih =>
    rw [List.nodup_cons] at hi ⊢
    refine ⟨?_,ih hi.2⟩
    intro hx
    obtain ⟨j,hj,hj'⟩ := Pcs.pair_mem_right hp hx
    obtain ⟨hi',he⟩ := List.getElem?_eq_some_iff.mp he
    obtain ⟨hj'',he'⟩ := List.getElem?_eq_some_iff.mp hj'
    have eq : i = j := hd.getElem_inj_iff.mp (he.trans he'.symm)
    exact hi.1 (eq ▸ hj)

theorem Stream.retrieved (h : Stream v l qs) (hr : Pcs.Retrieval (firsts (rot qs)) ix ys)
    (hi : ix.Nodup) : (ys.map (Pcs.point v)).Nodup := by
  have hm (x : Int) (hx : x ∈ ys) : x ∈ rot qs := by
    obtain ⟨_,_,hp⟩ := Pcs.pair_mem_right hr hx
    exact (Pcs.first_mem _ _).mp (List.mem_of_getElem? hp)
  apply List.Nodup.map_on _ (retrieved_nd hr (Pcs.first_nd _) hi)
  exact fun x hx y hy => h.points x (hm _ hx) y (hm _ hy)

theorem numbered_index {i : Nat} {e : List Nat × Nat}
    (hp : (numbering rs)[i]? = some e) : e.2 = i := by
  have hs := (numbered rs).ids
  have hh : ((numbering rs).map Prod.snd)[i]? = some e.2 := by rw [List.getElem?_map,hp]; rfl
  rw [hs] at hh
  exact (range_at hh).symm

structure Matches (qs : List Generator.Query) (ps : List (List Int)) : Prop where
  size : ps.length = (Pcs.build (rows qs)).length
  get : ∀ p ∈ Pcs.build (rows qs), ∃ xs, Pcs.Retrieval (firsts (rot qs)) p.1 xs ∧
    ps[p.2]? = some xs

theorem Matches.array (v : Key) (h : Matches qs ps) :
    (numbering (rows qs)).map (readArray v qs) = ps.map (pointArray v) := by
  apply List.ext_getElem (by rw [List.length_map,List.length_map,(numbered _).size,h.size])
  intro i hi hj
  rw [List.getElem_map,List.getElem_map]
  have hi' : i < (numbering (rows qs)).length := by simpa using hi
  have hp := List.getElem_mem hi'
  have ht := ((numbered _).same _).mp hp
  obtain ⟨xs,hx,hget⟩ := h.get _ ht
  rw [numbered_index (List.getElem?_eq_getElem hi'),List.getElem?_eq_getElem
    (show i < ps.length by simpa using hj)] at hget
  rw [readArray,retrieved v qs hx,pointArray,Option.some.inj hget]

#assert_axioms Matches.array [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stream.retrieved [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
