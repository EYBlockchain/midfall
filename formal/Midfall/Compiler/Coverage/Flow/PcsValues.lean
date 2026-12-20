import Midfall.Compiler.Coverage.Flow.PcsPairs

/-! An array write of a native scalar agrees with the compiler's optional-word insertion. -/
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


variable {xs ys : List (Option Generator.Word)} {w : Generator.Word}
  {ps : List (Nat × Generator.Word)} {cd : Opening.Data Nat}

def projectCell (l : Vm.Plan) (w : Option Generator.Word) := (w.map (value l)).getD 0

def payload (l : Vm.Plan) (xs : List (Option Generator.Word)) : Array (Fr r) :=
  (xs.map (projectCell l)).toArray

theorem set_payload (l : Vm.Plan) (h : i < xs.length) (w : Generator.Word) :
    arraySetD (payload l xs) i (value l w) = payload l (xs.set i (some w)) := by
  have hm : i < (xs.map (projectCell l)).length := by rw [List.length_map]; exact h
  rw [payload,payload,arraySetD,dite_eq_left (by rw [List.size_toArray]; exact hm),List.map_set]
  exact List.set_toArray _ _ _ hm

theorem copy_aligned (rs : List Pcs.Row)
    (hm : ∀ p ∈ ps, p.1 ∈ Pcs.key b) (hl : xs.length = (Pcs.key b).length)
    (hc : cd.evals = payload l xs)
    (he : ps.foldlM (Pcs.align (Pcs.key b)) xs = .ok ys) :
    ps.foldl (applyPair l rs b) cd =
      ⟨cd.commitmentLabel,cd.commitment,if ps.isEmpty then cd.setIndex else slotNo rs b,
        cd.pointIndices,payload l ys⟩ := by
  induction ps generalizing xs cd with
  | nil => cases he; rw [← hc]; rfl
  | cons p ps ih =>
    obtain ⟨i,w⟩ := p
    have hi : i ∈ Pcs.key b := hm _ List.mem_cons_self
    have hk : (Pcs.key b).idxOf i < xs.length := hl.symm ▸ List.idxOf_lt_length_of_mem hi
    have hp : Pcs.align (Pcs.key b) xs (i,w) =
        .ok (xs.set ((Pcs.key b).idxOf i) (some w)) := by
      simp only [Pcs.align,index_at hi]
      exact Pcs.put _ _ _ _ hk
    rw [List.foldlM_cons,hp] at he
    rw [List.foldl_cons]
    have ha : (applyPair l rs b cd (i,w)).evals =
        payload l (xs.set ((Pcs.key b).idxOf i) (some w)) := by
      simp only [applyPair,hc,set_payload l hk]
    rw [ih (fun p hp => hm p (List.mem_cons_of_mem _ hp)) ((List.length_set ..).trans hl) ha he]
    simp [applyPair]

theorem payload_eq {ws : List Generator.Word} (l : Vm.Plan) (h : xs.mapM Pcs.unwrap = .ok ws) :
    payload l xs = (ws.map (value l)).toArray := by
  unfold payload
  apply congrArg List.toArray
  have hp := Pcs.mapped_pairs h
  clear h
  induction hp with
  | nil => rfl
  | @cons x y xs ys he _ ih =>
    cases x <;> cases he
    rw [List.map_cons,List.map_cons,ih]
    rfl

theorem zeros (l : Vm.Plan) (b : Pcs.Row) (hd : b.2.1.Nodup) :
    (prepare l.data b).evals = payload l (List.replicate (Pcs.key b).length none) := by
  rw [prepare,payload,List.map_replicate,(key_perm hd).length_eq]
  rfl

#assert_axioms copy_aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms payload_eq [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
