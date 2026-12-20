import Midfall.Compiler.Opening.PointFacts

/-!
Reconstruct a lookup or trash array from independent point and scalar
slices. The helper cursor advances by the length of each helper row.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

variable {G : Type}

theorem slots_add (p n m : Nat) :
    slots p (n+m) = slots p n ++ slots (p+128*n) m := by
  rw [slots,slots,slots,List.range_add,List.map_append,List.map_map]
  simp only [Function.comp_def,Nat.mul_add,Nat.add_assoc]

theorem slots_succ (p n : Nat) : slots p (n+1) = p :: slots (p+128) n := by
  rw [Nat.add_comm,slots_add]
  simp [slots,List.range_one]

theorem lookup_rebuild (f : Nat → G) (g : FrR → FrR) (pm ph pz : Nat)
    (xs : List (Logup.Evals FrR)) (ys : List (Logup.Evaluated FrR G))
    (he : xs.map (mapEvals g) = ys.map (·.evaluated))
    (hl : xs.map (·.helperEvals.size) = ys.map (·.committed.helperPolys.size))
    (hm : (slots pm xs.length).map f = ys.map (·.committed.multiplicities))
    (hh : (slots ph (xs.map (·.helperEvals.size)).sum).map f =
      ys.flatMap (·.committed.helperPolys.toList))
    (hz : (slots pz xs.length).map f = ys.map (·.committed.accumulator)) :
    (lookupImages pm ph pz xs).map (mapLookup f g) = ys := by
  induction xs generalizing ys pm ph pz with
  | nil =>
    cases ys with
    | nil => rfl
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [List.map_cons,List.map_cons,List.cons.injEq] at he hl
      rw [List.length_cons,slots_succ,List.map_cons,List.map_cons,List.cons.injEq] at hm hz
      rw [List.map_cons,List.sum_cons,slots_add,List.map_append,List.flatMap_cons] at hh
      have hl₁ : ((slots ph x.helperEvals.size).map f).length =
          y.committed.helperPolys.toList.length := by simp [slots,hl.1]
      have ha := List.append_inj hh hl₁
      rw [lookupImages,List.map_cons,ih _ _ _ ys he.2 hl.2 hm.2 ha.2 hz.2]
      rw [mapLookup,mapComms,hm.1,hz.1,he.1,List.map_toArray,ha.1,Array.toArray_toList]

theorem trash_rebuild (f : Nat → G) (g : FrR → FrR) (l : Vm.Plan)
    (xs : List (Trash.Eval FrR)) (ys : List (Trash.Evaluated FrR G))
    (he : (xs.map fun z => Trash.Eval.mk (g z.trashEval)) = ys.map (·.evaluated))
    (hp : (slots (pn l.memory.trashcanCommsMptrBase) xs.length).map f =
       ys.map (·.committed.trashCommitment)) :
    (trashImages l xs).map (mapTrash f g) = ys := by
  have hl : xs.length = ys.length := by simpa using congrArg List.length he
  apply List.ext_getElem
  · simp [trashImages,hl]
  intro i _ hi
  have hx : i < xs.length := hl.symm ▸ hi
  have ha := congrArg (fun zs => zs[i]?) he
  have hb := congrArg (fun zs => zs[i]?) hp
  simp only [List.getElem?_map,List.getElem?_eq_getElem hx,List.getElem?_eq_getElem hi,
    Option.map_some,Option.some.injEq] at ha
  simp only [slots,List.getElem?_map,List.getElem?_range hx,List.getElem?_eq_getElem hi,
    Option.map_some,Option.some.injEq] at hb
  simp only [trashImages,List.getElem_map,List.getElem_zipIdx,Nat.zero_add,mapTrash,ha,hb]

#assert_axioms lookup_rebuild [propext, Quot.sound] native []
#assert_axioms trash_rebuild [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
