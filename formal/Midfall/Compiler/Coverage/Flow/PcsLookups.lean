import Midfall.Compiler.Coverage.Flow.PcsTrash

/-! Each symbolic lookup row uses the corresponding multiplicity, helper and product slots. -/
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


open Allocation (LookupResult)
variable (δ : Fr r)
variable {x : Logup.Evaluated (Fr r) Nat}

theorem range_cons (a n : Nat) :
    ecRange a (n+1) = concrete a :: ecRange (a+128) n := by
  rw [ecRange,List.range_succ_eq_map,List.map_cons,List.map_map,Nat.mul_zero,Nat.add_zero,ecRange]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_def]
  exact congrArg concrete (by omega)

def lookupRow (l : Vm.Plan) (m : EcPoint) (hs : List EcPoint) (z : EcPoint)
    (e : LookupResult) : Logup.Evaluated (Fr r) Nat :=
  ⟨⟨base m,(hs.map base).toArray,base z⟩,lEval l e⟩

theorem project_rows {ws : List LookupResult} {ns : List Nat} {pm ph pz : Nat}
    (hw : ws.map (fun t => t.2.1.length) = ns) (hi : ns[i]? = some j)
    (hx : (Opening.lookupImages pm ph pz (ws.map (lEval l)))[i]? = some x) :
    ∃ m hs z e, (ecRange pm ns.length)[i]? = some m ∧ (ecRows ph ns)[i]? = some hs ∧
      (ecRange pz ns.length)[i]? = some z ∧ ws[i]? = some e ∧ hs.length = j ∧
      e.2.1.length = j ∧ x = lookupRow l m hs z e := by
  induction ws generalizing ns i pm ph pz with
  | nil => subst ns; contradiction
  | cons e ws ih =>
    cases ns with
    | nil => contradiction
    | cons n ns =>
      obtain ⟨hn,hw⟩ := List.cons.inj hw
      change e.2.1.length = n at hn
      have he : (lEval l e).helperEvals.size = n := by simp [lEval,hn]
      rw [List.map_cons,Opening.lookupImages,he] at hx
      rw [List.length_cons,range_cons,range_cons,ecRows]
      cases i with
      | zero =>
        cases hi
        cases hx
        exact ⟨_,_,_,e,rfl,rfl,rfl,rfl,by simp [ecRange],hn,
          by rw [lookupRow,base_map]; rfl⟩
      | succ i => exact ih hw hi hx

theorem row_length (xs : List (Logup.Evals (Fr r))) (a b c : Nat) :
    (Opening.lookupImages a b c xs).length = xs.length := by
  induction xs generalizing a b c with
  | nil => rfl
  | cons e es ih => rw [Opening.lookupImages,List.length_cons,ih,List.length_cons]

theorem Frame.lookup_count (h : Frame v n a cs k cfg l) :
    l.data.lookupEvals.map (fun x => x.2.1.length) = (schedule v a cs).chunks := by
  rw [h.allocated]
  exact Pcs.l_widths _ _ _

theorem Frame.lookup_size (h : Frame v n a cs k cfg l) :
    (collector v (schedule v a cs) l δ).lookup.size = (schedule v a cs).chunks.length := by
  change (Opening.lookups l (model v (schedule v a cs) l δ).lookups).toArray.size = _
  rw [List.size_toArray,Opening.lookups,row_length,h.l_terms,List.length_map]
  simpa only [List.length_map] using congrArg List.length h.lookup_count

theorem Frame.lookup_row (h : Frame v n a cs k cfg l) (hi : (schedule v a cs).chunks[i]? = some j)
    (hx : (collector v (schedule v a cs) l δ).lookup.toList[i]? = some x) :
    ∃ m hs z e, l.data.lookupMComms[i]? = some m ∧ l.data.lookupHelperComms[i]? = some hs ∧
      l.data.lookupZComms[i]? = some z ∧ l.data.lookupEvals[i]? = some e ∧ hs.length = j ∧
      e.2.1.length = j ∧ x = lookupRow l m hs z e := by
  change (Opening.lookups l (model v (schedule v a cs) l δ).lookups)[i]? = some x at hx
  rw [Opening.lookups,h.l_terms,h.addrs.lookupMComms,h.addrs.lookupHelperComms,
    h.addrs.lookupZComms,pn_offset,pn_offset,pn_offset] at hx
  have hproj := project_rows h.lookup_count hi hx
  rw [h.allocated,mult_points h.addrs,lookup_points h.addrs,product_points h.addrs]
  rw [h.allocated] at hproj
  exact hproj

#assert_axioms Frame.lookup_row [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
