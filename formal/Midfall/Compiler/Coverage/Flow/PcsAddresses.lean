import Midfall.Compiler.Coverage.Flow.PcsBounds

/-! The source openings and symbolic variables satisfy all PCS input-address obligations. -/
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


def Positive (xs : List Nat) := ∀ p ∈ xs, 0 < p

theorem append {xs ys : List Nat} (hx : Positive xs) (hy : Positive ys) : Positive (xs ++ ys) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hx p) (hy p)

theorem points {base : Nat} (h : 0 < base) (width : Nat) :
    Positive (Opening.slots base width) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem advice_points {m : Vm.Plan} (h : 0 < pn m.memory.adviceCommsMptrBase) :
    Positive (Opening.adviceSlots m) := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hp
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

theorem point_ptr (ho : Origin z l cfg) (v : Key) (e : Weights.Openings (Fr r)) :
    Positive (Opening.pointInputs v l e) := by
  have hd := ho.addresses
  have ht := header_start z
  have hv := z.v_le
  have ha := z.evals_le
  refine append (append (append (append (append (append (append (append (append
    ?_ (points ?_ _)) (points ?_ _)) (advice_points ?_))
      (points ?_ _)) (points ?_ _)) (points ?_ _)) (points ?_ _)) (points ?_ _)) (points ?_ _)
  · intro p hp
    simp only [List.mem_cons,List.not_mem_nil,or_false,Opening.header,hd.vk,hd.fCom,hd.pi,
      pn_offset] at hp
    omega
  · rw [Opening.fixedBase,hd.vk,pn_offset]; omega
  · rw [Opening.sigmaBase,Opening.fixedBase,hd.vk,pn_offset]; omega
  · rw [hd.adviceComms,pn_offset]; omega
  · rw [hd.permZComms,pn_offset]; omega
  · rw [hd.lookupMComms,pn_offset]; omega
  · rw [hd.lookupHelperComms,pn_offset]; omega
  · rw [hd.lookupZComms,pn_offset]; omega
  · rw [hd.trashcanComms,pn_offset]; omega
  · rw [hd.quotientLimbComms,pn_offset]; omega

theorem advice_indices (h : Assembler v n a cs k cfg l) :
    l.meta_.adviceIndices = List.range v.cs.numAdviceColumns := by
  rw [h.origin.metadata]; rfl

theorem encoded (h : Assembler v n a cs k cfg l) (hw : Weights.check v l B = true) :
    Weights.stream v.cs (Opening.symbols v l B) = (Weights.spills v l).map Nat.cast ∧
    Weights.selectors v.cs (Opening.symbols v l B) = List.replicate (Weights.SelectorCount v.cs) 1 ∧
    Weights.publicEntries v.cs (Opening.symbols v l B) =
      List.replicate (Weights.PublicCount v.cs) 2 := by
  obtain ⟨_,_,_,⟨_,hs,hc,hp,_⟩,_⟩ := Weights.check_ok hw
  simp only [Opening.symbols,Weights.stream_evaluate,Weights.selectors_evaluate,
    Weights.public_evaluate,hs,hc,hp,List.map_replicate,List.map_map]
  refine ⟨List.map_congr_left ?_,?_⟩
  · intro p hm
    simp only [Function.comp_def,load,Vm.Term.eval,Opening.language,far h p hm,↓reduceIte]
  · simp [load,Vm.Term.eval,Opening.language]

theorem addresses (h : Assembler v n a cs k cfg o.out.plan)
    (hw : Weights.check v o.out.plan B = true) :
    Opening.Addresses v o (Opening.symbols v o.out.plan B) :=
  ⟨scalar_ptr h,point_ptr h.origin _ _,by rw [advice_indices h,List.length_range],
    selectors h,encoded h hw⟩

#assert_axioms addresses [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
