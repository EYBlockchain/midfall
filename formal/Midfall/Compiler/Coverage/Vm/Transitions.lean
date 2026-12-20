import Midfall.Compiler.Coverage.Vm.Products

/-! All permutation rows including the first and last boundary constraints and every quoted transition. A missing previous-set value cannot contribute an unchecked term. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}


namespace Reader
open Permutation (SetEvaluated)

def start (B : Bindings) :=
  match B.input.pe[0]? with
  | some s => [Vm.Term.mul B.input.tri.l0 (minus (.lit 1) s.permutationProductEval)]
  | none => []

def finish (B : Bindings) :=
  match B.input.pe.toList.reverse.head? with
  | some s => [Vm.Term.mul (minus (.mul s.permutationProductEval s.permutationProductEval)
      s.permutationProductEval) B.input.tri.lLast]
  | none => []

theorem boundaries (h : Reader v B) :
    (start B).length + (finish B).length = (if B.input.pe.size = 0 then 0 else 2) ∧
    ∀ t ∈ start B ++ finish B, Good B 400 t := by
  rw [start,finish]
  by_cases he : B.input.pe.size = 0
  · have hnil : B.input.pe.toList = [] := List.eq_nil_of_length_eq_zero
      (Array.length_toList.trans he)
    simp only [Array.getElem?_eq_none (show B.input.pe.size ≤ 0 by omega),hnil,List.reverse_nil,
      List.head?_nil,List.length_nil,he,↓reduceIte]
    exact ⟨trivial,fun _ h => (List.not_mem_nil h).elim⟩
  · have hi : 0 < B.input.pe.size := by omega
    have hj : 0 < B.input.pe.toList.reverse.length := by simpa
    have hs := h.sets _ (List.mem_of_getElem?
      (show B.input.pe.toList[0]? = some B.input.pe[0] by
        rw [Array.getElem?_toList,Array.getElem?_eq_getElem hi]))
    have ht := h.sets _ (List.mem_reverse.mp (List.getElem_mem hj))
    rw [Array.getElem?_eq_getElem hi,List.head?_eq_getElem?,List.getElem?_eq_getElem hj,ite_eq_right he]
    refine ⟨rfl, List.forall_mem_append.mpr ⟨List.forall_mem_singleton.mpr ?_,
      List.forall_mem_singleton.mpr ?_⟩⟩
    · exact (h.zero.times ((Good.lit B 1).minus hs.1)).mono (by decide)
    · exact (((ht.1.times ht.1).minus ht.1).times h.last).mono (by decide)

def transition (B : Bindings) (p : SetEvaluated Vm.Term × SetEvaluated Vm.Term) :=
  match p.2.permutationProductLastEval with
  | none => Except.error (Fault.panic "missing previous-set last evaluation")
  | some x => Except.ok (Vm.Term.mul (minus p.1.permutationProductEval x) B.input.tri.l0)

theorem middle (h : Reader v B) {p : SetEvaluated Vm.Term × SetEvaluated Vm.Term}
    (hp : p ∈ (B.input.pe.toList.drop 1).zip B.input.pe.toList) :
    Gives (transition B p) (Good B 400) := by
  obtain ⟨hs,ht⟩ := List.of_mem_zip hp
  have ha := h.sets _ (List.mem_of_mem_drop hs)
  have hb := h.sets _ ht
  unfold transition
  split
  · intro _ h; contradiction
  · rename_i x hx
    have hg := hb.2.2 x (by rw [hx]; exact List.mem_cons_self)
    exact Gives.ok (((ha.1.minus hg).times h.zero).mono (by decide))

theorem permutation (h : Reader v B) (hi : Initial v n b cs) (ds : Direct.Chunks r) :
    Gives (permutationTerms v.cs v.csDegree (vals v B) B.input)
      (Counted B (Vm.counts v B.input.widths ds).1) := by
  have hd := hi.dimensions.degree
  have hp : v.csDegree - 2 > 0 := by omega
  have hm := Gives.list (as := (B.input.pe.toList.drop 1).zip B.input.pe.toList) (f := transition B) (fun _ hx => h.middle hx)
  simp only [permutationTerms,hp,↓reduceIte]
  refine Gives.step hm ?_
  rintro mid ⟨nm,gm⟩
  refine Gives.step (Gives.list (fun i _ => h.product_term i (show v.csDegree-2 ≤ 7 by omega))) ?_
  rintro terms ⟨nt,gt⟩
  refine Gives.ok ⟨?_,?_⟩
  · rw [Produced,List.toList_toArray,List.forall_mem_append,List.forall_mem_append]
    exact ⟨⟨h.boundaries.2,gm⟩,gt⟩
  · change (start B ++ finish B ++ mid ++ terms).toArray.size = _
    simp only [List.size_toArray,List.length_append,h.boundaries.1,nm,nt,List.length_zip,
      List.length_drop,Array.length_toList,List.length_range,Vm.counts,Inputs.widths]
    rw [min_eq_left (Nat.sub_le _ _)]
    rfl'

end Reader

#assert_axioms Reader.boundaries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.middle [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reader.permutation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

