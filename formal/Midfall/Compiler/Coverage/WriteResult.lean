import Midfall.Compiler.Coverage.Filled

/-! Exact data allocation for any actual or symbolic set of memory bases. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

def cells (m : VerifierMemoryLayout) := Generator.Word.range (Generator.Word.fromPtr m.reversedEvalsMptr)

def points (p : Ptr) (n : Nat) := takeIter (EcPoint.range (EcPoint.fromPtr p)) n

def helperPoints (cs : List Nat) (p : Ptr) :=
  (cs.foldl (fun st n =>
    (st.1.add (g1WordsCount * n),st.2 ++ [points st.1 n])) (p,[])).2

def position (key : Halo2VerifyingKey) (m : VerifierMemoryLayout) :=
  m.vkMptr.add key.constants.length

def sigma (key : Halo2VerifyingKey) (m : VerifierMemoryLayout) :=
  (position key m).add (g1WordsCount * key.fixedComms.length)

def result (s : Streams) (key : Halo2VerifyingKey) (m : VerifierMemoryLayout) : Data :=
  let f := cells m
  let table := tables s f
  { challengeMptr := m.challengeMptr
    thetaMptr := m.thetaMptr
    fixedComms := points (position key m) s.fixed
    permutationComms := s.columns.zip (points (sigma key m) s.columns.length)
    adviceComms := (List.range s.adv).map fun i =>
      EcPoint.fromPtr (m.commsMptrBase.add (g1WordsCount * i))
    committedInstanceComms := [EcPoint.new (ptrMemory (valueFromStr "G1_IDENTITY_MPTR"))]
    permutationZComms := points m.permZCommsMptrBase s.sets
    lookupMComms := points m.lookupMCommsMptrBase s.chunks.length
    lookupHelperComms := helperPoints s.chunks m.lookupHelperCommsMptrBase
    lookupZComms := points m.lookupZCommsMptrBase s.chunks.length
    trashcanComms := points m.trashcanCommsMptrBase s.trash
    computedQuotientComm := EcPoint.new (ptrMemory (valueFromStr "QUOTIENT_MPTR"))
    challenges := []
    instanceEval := Generator.Word.fromPtr (ptrMemory (valueFromStr "INSTANCE_EVAL_MPTR"))
    committedInstanceEvals := table.committedInstanceEvals
    adviceEvals := table.adviceEvals
    fixedEvals := table.fixedEvals
    permutationEvals := table.permutationEvals
    permutationZEvals := zPart s f
    lookupEvals := lPart s f
    trashcanEvals := tPart s f
    computedQuotientEval := Generator.Word.fromPtr (ptrMemory (valueFromStr "QUOTIENT_EVAL_MPTR"))
    commsMptrBase := m.commsMptrBase
    reversedEvalsMptr := m.reversedEvalsMptr
    dummyEvalWords := [] }

private theorem consume {α β : Type} {e : Except Fault α} {v : α} {g : α → Except Fault β}
    {out : β} (he : e = .ok v) (hg : g v = .ok out) : (e >>= g) = .ok out := by
  rw [he]; exact hg

private theorem consume_slots {α β : Type} {pack : α → β} (vs : List α)
    {g : Nat × β → Except Fault α} {k : List α → Except Fault Data} {out : Data}
    (good : ∀ i a, g (i,pack a) = .ok a) (hk : k vs = .ok out) :
    (((List.range (vs.map pack).length).zip (vs.map pack)).mapM g >>= k) = .ok out :=
  consume (unlock good vs) hk

set_option maxHeartbeats 750000 in
theorem data_exact (h : Fresh s) (key : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    Data.new (s.metadata.setNumPointSets k) key m = .ok (result s key m) := by
  have hlen : ((s.metadata.setNumPointSets k).protocol.proof.evals.length !=
      (s.metadata.setNumPointSets k).numMainEvals) = false := by
    change (s.evals.length != s.evals.length) = false
    simp
  have hw := walk_all h (cells m)
  unfold walk pairs at hw
  rw [← List.range_eq_range'] at hw
  unfold Data.new
  simp only [hlen,Bool.false_eq_true,ite_false]
  refine consume hw ?_
  refine consume_slots (pack := zReady) (zPart s (cells m)) ?_ ?_
  · intro i a; rfl
  refine consume_slots (pack := lookupReady) (lPart s (cells m)) ?_ ?_
  · intro i a
    simp only [lookupReady,bind,Except.bind]
    have hu := unlock_lookup a
    simp only [lookupReady] at hu
    erw [hu]
  refine consume_slots (pack := some) (tPart s (cells m)) ?_ ?_
  · intro i a; rfl
  rfl

end Allocation


#assert_axioms Allocation.data_exact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
