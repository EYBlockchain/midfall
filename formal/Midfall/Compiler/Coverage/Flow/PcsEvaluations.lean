import Midfall.Compiler.Coverage.Flow.PcsFixed

/-! The interpreter's symbolic permutation and look-up evaluations are the allocated cells. -/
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


open Allocation (assign zPart zAt zResult lPart tPart results tStart lStart lookupAt LookupResult ZResult)
open Flow.Bind (term ptr run lTerm lTerms zTerm zTerms)
variable (δ : Fr r)

def memory (l : Vm.Plan) : Vm.Memory := fun _ => Opening.language l

def zEval (l : Vm.Plan) (z : ZResult) : Permutation.SetEvaluated (Fr r) :=
  ⟨value l z.1,value l z.2.1,z.2.2.map (value l)⟩

def lEval (l : Vm.Plan) (z : LookupResult) : Logup.Evals (Fr r) :=
  ⟨value l z.1,(z.2.1.map (value l)).toArray,value l z.2.2.1,value l z.2.2.2⟩

def tEval (l : Vm.Plan) (z : Allocation.Cell) : Trash.Eval (Fr r) := ⟨value l z⟩

theorem cell (h : Vk.Relative.Located l.memory) (i : Nat) :
    (Bind.term l.memory i).eval (memory l) = value l (Allocation.cells l.memory i) := by
  rw [value,evalAddr,Bind.cell_addr h]; rfl

theorem cells (h : Vk.Relative.Located l.memory) (i n : Nat) :
    (Bind.run (Bind.term l.memory) i n).map (Vm.Term.eval (memory l)) =
      (Allocation.span (Allocation.cells l.memory) i n).map (value l) := by
  simp only [Allocation.span,Bind.run,List.map_map,Function.comp_def,cell h]

theorem sets (h : Vk.Relative.Located l.memory) (s : Streams) (i : Nat) :
    (zTerms (Bind.term l.memory) i s.sets).map (Direct.Structured.evalSet (memory l)) =
      ((List.range s.sets).map (zAt s (Allocation.cells l.memory) i)).map (zEval l) := by
  rw [zTerms,List.map_map,List.map_map]
  apply List.map_congr_left
  intro j _
  cases he : (j+1 != s.sets) <;> simp only [Function.comp_def,zTerm,zAt,zResult,
    he,↓reduceIte,Bool.false_eq_true,Direct.Structured.evalSet,zEval,Option.map_none,
    Option.map_some,cell h]

theorem lookup (h : Vk.Relative.Located l.memory) (xs : List Nat) (i : Nat) :
    (lTerms (Bind.term l.memory) i xs).map (Direct.Structured.evalLookup (memory l)) =
      (results (Allocation.cells l.memory) i xs).map (lEval l) := by
  induction xs generalizing i with
  | nil => rfl
  | cons n xs ih =>
    rw [lTerms,results,List.map_cons,List.map_cons,ih]
    simp only [Direct.Structured.evalLookup,lTerm,lEval,lookupAt,cell h,List.map_toArray,cells h]

theorem assigned {α : Type} (h : Vk.Relative.Located l.memory) (xs : List α) (i : Nat) :
    (Bind.run (Bind.term l.memory) i xs.length).map (Vm.Term.eval (memory l)) =
      ((Allocation.assign (Allocation.cells l.memory) i xs).map Prod.snd).map (value l) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,Bind.run_succ,Allocation.assign,List.map_cons,List.map_cons,List.map_cons,cell h,ih]

theorem Frame.sigma_terms (h : Frame v n a cs k cfg l) :
    (model v (schedule v a cs) l δ).sigma = (l.data.permutationEvals.map Prod.snd).map (value l) := by
  rw [h.allocated]
  exact assigned h.seated.placed (schedule v a cs).columns (Bind.sigmaStart (schedule v a cs))

theorem Frame.z_terms (h : Frame v n a cs k cfg l) :
    (model v (schedule v a cs) l δ).sets = l.data.permutationZEvals.map (zEval l) := by
  rw [h.allocated]
  exact sets h.seated.placed (schedule v a cs) (Allocation.queries (schedule v a cs)).length

theorem Frame.l_terms (h : Frame v n a cs k cfg l) :
    (model v (schedule v a cs) l δ).lookups = l.data.lookupEvals.map (lEval l) := by
  rw [h.allocated]
  exact lookup h.seated.placed (schedule v a cs).chunks (lStart (schedule v a cs))

theorem Frame.t_terms (h : Frame v n a cs k cfg l) :
    (model v (schedule v a cs) l δ).trash = l.data.trashcanEvals.map (tEval l) := by
  let s := schedule v a cs
  rw [h.allocated]
  change ((Bind.run (Bind.term l.memory) (tStart s) s.trash).map Trash.Eval.mk).map
    (Direct.Structured.evalTrash (memory l)) =
    (Allocation.span (Allocation.cells l.memory) (tStart s) s.trash).map (tEval l)
  simp only [Bind.run,Allocation.span,List.map_map,Function.comp_def,tEval,
    Direct.Structured.evalTrash,cell h.seated.placed]

#assert_axioms Frame.l_terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.z_terms [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
