import Midfall.Compiler.Coverage.Flow.GuardColumns

/-! The previous permutation set has a last-row evaluation at every middle transition. -/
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

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Guards

open Direct.Structured
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {I : Inputs} {δ : Fr r}


open Flow.Bind (zTerm zTerms)
variable {i j d : Nat}

def Chained (xs : List (Permutation.SetEvaluated Vm.Term)) :=
  ∀ p ∈ (xs.drop 1).zip xs, ∃ x, p.2.permutationProductLastEval = some x

theorem linked (f : Nat → Vm.Term) (i n : Nat) :
    Chained (zTerms f i n) := by
  intro p hp
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hp
  obtain ⟨hc,hl⟩ := List.getElem?_zip_eq_some.mp hj
  have hb := List.getElem?_eq_some_iff.mp hc
  obtain ⟨hb,_⟩ := hb
  rw [List.length_drop,zTerms,List.length_map,List.length_range] at hb
  have hj : j < n := by omega
  rw [zTerms,List.getElem?_map,List.getElem?_eq_getElem (by simpa using hj),
    List.getElem_range,Option.map_some] at hl
  rw [← Option.some.inj hl]
  simp only [zTerm,show (j+1 != n) = true by simp; omega,↓reduceIte]
  exact ⟨_,rfl⟩

theorem permutation (hc : Circuit v n) (hz : Chained B.input.pe.toList) :
    Produces (permutationTerms v.cs v.csDegree (values v B) B.input) := by
  obtain ⟨_,hd⟩ := hc.bounded
  have hd' : v.csDegree - 2 > 0 := by have := hd.degree.1; omega
  simp only [permutationTerms,hd',↓reduceIte]
  refine Produces.bind (Produces.mapM ?_) ?_
  · intro p hp
    obtain ⟨x,hx⟩ := hz _ hp
    rcases p with ⟨x,y⟩
    change y.permutationProductLastEval = _ at hx
    rw [hx]
    exact ⟨_,rfl⟩
  · intro _
    refine Produces.bind (Produces.mapM ?_) (fun _ => ⟨_,rfl⟩)
    intro i hi
    exact product hc (lt_of_lt_of_le (List.mem_range.mp hi) (min_le_left _ _))

theorem compile (hc : Circuit v n) (h : Reader v B) (hz : Chained B.input.pe.toList) :
    ∃ O, Direct.Structured.compile v B.input = .ok O ∧ guardValid B O = true := by
  obtain ⟨perm,hp⟩ := permutation hc hz
  obtain ⟨chunks',hc',ha⟩ := chunk_groups hc
  obtain ⟨look,hl,hg⟩ := h.lookupList
    (ps := B.input.le.toList.zip chunks'.toList) (fun _ hp => ha _ (List.of_mem_zip hp).2) #[]
  obtain ⟨trash,ht⟩ := h.trashList hc
  unfold values at hp hl ht
  simp only [Direct.Structured.compile,hp,hc',hl,ht,bind,Except.bind]
  exact ⟨_,rfl,hg⟩

#assert_axioms compile [propext, Classical.choice, Quot.sound] native []

end Guards

namespace Bind
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}

theorem Seated.compile (h : Seated v n a cs k l) (δ : Fr r)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length)
    (ho : Origin (ofInput v n a cs k l.vk.len) l cfg)
    (hf : (ofInput v n a cs k l.vk.len).Fits) :
    ∃ O, Direct.Structured.compile v (binding v (schedule v a cs) l δ).input = .ok O ∧
      Direct.Structured.guardValid (binding v (schedule v a cs) l δ) O = true := by
  apply Guards.compile h.init.key (Guards.reader (h.binds δ he ho hf))
  exact Guards.linked _ _ _

#assert_axioms Seated.compile [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
