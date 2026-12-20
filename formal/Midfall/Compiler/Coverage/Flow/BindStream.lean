import Midfall.Compiler.Coverage.Flow.BindRestrict

/-! The certified symbolic binding image contains precisely the scalar and spill addresses. -/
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


namespace Bind
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig}


open Weights (atImage stream setWords lookupWords)
variable (δ : Fr r)

def committedRun (s : Streams) (l : Vm.Plan) := run (term l.memory) 0 s.committed.length
def adviceRun (s : Streams) (l : Vm.Plan) := run (term l.memory) s.committed.length s.adviceQ.length
def fixedRun (s : Streams) (l : Vm.Plan) :=
  run (term l.memory) (s.committed.length + s.adviceQ.length) s.ordinary.length

theorem opening_words (I : Inputs) :
    I.openings = I.common.permutationEvals.toList ++ I.pe.toList.flatMap setWords ++
      I.le.toList.flatMap lookupWords ++ I.te.toList.map (·.trashEval) := by
  simp [Inputs.openings]
  rfl

theorem stream_concat (v : Key) (I : Inputs) :
    stream v.cs (atImage v.cs I) =
      Weights.restrict Weights.committed v.cs.instanceQueries.toList (atImage v.cs I).inst ++
      (atImage v.cs I).advice ++
      Weights.restrict (Weights.ordinary v.cs) v.cs.fixedQueries.toList (atImage v.cs I).fixed ++
      I.openings := by
  simp only [stream,opening_words,atImage,List.append_assoc]

theorem join {α : Type} (f : Nat → α) (n m : Nat) :
    run f 0 n ++ run f n m = run f 0 (n+m) := by
  rw [run_add f 0 n m,Nat.zero_add]

theorem query_length (s : Streams) : (Allocation.queries s).length = sigmaStart s + s.columns.length := by
  simp only [Allocation.queries,List.length_append,List.length_map,sigmaStart]

theorem flatten (s : Streams) (l : Vm.Plan) :
    committedRun s l ++ adviceRun s l ++ fixedRun s l ++ (readAt s l δ).openings =
      run (term l.memory) 0 s.evals.length := by
  simp only [opening_words,readAt,symbolic,z_words,l_words,t_words,
    committedRun,adviceRun,fixedRun,← List.append_assoc]
  simp only [join,Allocation.tStart,Allocation.lStart,query_length,sigmaStart,Streams.length_evals]

theorem Seated.stream_words (h : Seated v n a cs k l) :
    stream v.cs (atImage v.cs (readAt (schedule v a cs) l δ)) =
      run (term l.memory) 0 (schedule v a cs).evals.length := by
  rw [stream_concat,h.instance_eval,h.advice_eval,h.fixed_eval]
  exact flatten _ _ _

theorem spill_terms (v : Key) (l : Vm.Plan) :
    (Weights.spills v l).map load = run (term l.memory) 0 (NativeSchedule.evalCount v) := by
  simp [Weights.spills,Weights.blockPointers,term,ptr,run,Function.comp_def]

theorem Seated.spills (h : Seated v n a cs k l)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length) :
    stream v.cs (atImage v.cs (readAt (schedule v a cs) l δ)) =
      (Weights.spills v l).map load := by
  rw [spill_terms,h.stream_words,he]

#assert_axioms Seated.spills [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
