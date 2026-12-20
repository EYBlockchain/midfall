import Midfall.Compiler.Coverage.Vm.Index

/-! Bridge protocol indexes to the actual quotation callbacks. The same read index resolves through either the ordinary integer pointers or the relocatable theta offsets. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

variable {v : Key} {n b j k : Nat} {cs : Array Nat} {s : Streams}
  {u : Slot} {f : Vm.Frame} {m l : VerifierMemoryLayout} {d : Data}
  {x y : Halo2VerifyingKey} {rows : Gates}

open Vk.Relative (Located cell symbolic operand offset start)

def input (s : Streams) (x : Halo2VerifyingKey) (m : VerifierMemoryLayout) (k : Nat) :
    Vm.Frame := ⟨s.metadata.setNumPointSets k,Allocation.result s x m⟩

theorem index_lookup (h : Index s u j) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    Vm.lookup (input s x m k) u = wordToQuotientExpr (cell m j) := by
  cases h with
  | advice _ H =>
    have hw : hashMapGet (input s x m k).data.adviceEvals _ = some (cell m j) :=
      H (cell m)
    simp only [Vm.lookup,DataQuotientExpressionEnv.env,hw,expectQVM]
    rfl
  | @fixed a _ _ _ hn H =>
    have hw : hashMapGet (input s x m k).data.fixedEvals _ = some (cell m j) :=
      H (cell m)
    have hr : (input s x m k).meta_.simpleSelectorCols.contains a = false := by
      change s.selectors.contains a = false
      simp [hn]
    simp only [Vm.lookup,DataQuotientExpressionEnv.env,hw,hr,Bool.false_eq_true,ite_false,expectQVM]
    rfl
  | committed _ H =>
    have hw : hashMapGet (input s x m k).data.committedInstanceEvals _ = some (cell m j) :=
      H (cell m)
    have hn : 0 < (input s x m k).meta_.numCommittedInstances := Nat.zero_lt_succ 0
    simp only [Vm.lookup,DataQuotientExpressionEnv.env,hw,hn,ite_true,expectQVM]
    rfl

theorem index_resolve (h : Index s u j) (x : Halo2VerifyingKey)
    (m l : VerifierMemoryLayout) (k base width : Nat) :
    (Direct.layoutOf (input s x m k) l base width).resolve u = Direct.wordAddress (cell m j) := by
  cases h with
  | advice _ H =>
    have hw : hashMapGet (input s x m k).data.adviceEvals _ = some (cell m j) := H (cell m)
    simp only [Direct.Layout.resolve,Direct.layoutOf,hw,Option.bind_some]
  | fixed _ _ H =>
    have hw : hashMapGet (input s x m k).data.fixedEvals _ = some (cell m j) := H (cell m)
    simp only [Direct.Layout.resolve,Direct.layoutOf,hw,Option.bind_some]
  | committed _ H =>
    have hw : hashMapGet (input s x m k).data.committedInstanceEvals _ = some (cell m j) :=
      H (cell m)
    have hn : 0 < (input s x m k).meta_.numCommittedInstances := Nat.zero_lt_succ 0
    simp only [Direct.Layout.resolve,Direct.layoutOf,hn,ite_true,hw,Option.bind_some]

theorem public_lookup (s : Streams) (x : Halo2VerifyingKey) (m : VerifierMemoryLayout) (k : Nat) :
    Vm.lookup (input s x m k) (.instanceCol 1 0) = .ok (.mem (.token qMemInstanceEval)) := rfl

theorem public_resolve (s : Streams) (x : Halo2VerifyingKey)
    (m l : VerifierMemoryLayout) (k base width : Nat) :
    (Direct.layoutOf (input s x m k) l base width).resolve (.instanceCol 1 0) =
      some (pn l.instanceEvalMptr) := rfl

theorem relative_lookup (h : Index s u j) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    Vm.lookup (input s x (symbolic m) k) u = .ok (.mem (operand j)) :=
  (index_lookup h ..).trans (Vk.Relative.symbolic_operand m j)

theorem literal_operand (h : Located m) (j : Nat) :
    wordToQuotientExpr (cell m j) = .ok (.mem (.literal (pn m.thetaMptr + offset j))) := by
  have hw := Vk.Relative.concrete_cell h j
  generalize cell m j = c at *
  rcases c with ⟨⟨loc,val⟩⟩
  cases loc <;> cases val <;> simp [Direct.wordAddress,Generator.Word.loc] at hw
  rename_i i
  simp only [wordToQuotientExpr,Generator.Word.loc,ptrToQuotientMem,
    ge_iff_le,hw.1,ite_true,hw.2]
  rfl

theorem literal_lookup (h : Index s u j) (x : Halo2VerifyingKey)
    (loc : Located m) (k : Nat) :
    Vm.lookup (input s x m k) u = .ok (.mem (.literal (pn m.thetaMptr + offset j))) :=
  (index_lookup h ..).trans (literal_operand loc j)

/-- Only the reference VM's *absolute* memory encoding requires this
additional range premise. It does not restrict symbolic offsets. -/
structure Narrow (s : Streams) (m : VerifierMemoryLayout) : Prop where
  loc : Located m
  aligned : pn m.thetaMptr % 32 = 0
  limit : pn m.thetaMptr + start + s.evals.length * 32 ≤ 2^32

theorem Narrow.fit (h : Narrow s m) (hj : j < s.evals.length) :
    Vm.fits (.literal (pn m.thetaMptr + offset j)) = true := by
  have hl := h.limit
  have ha := h.aligned
  rw [Vk.Relative.start_value] at hl
  apply decide_eq_true
  unfold offset
  rw [Vk.Relative.start_value]
  omega


end Qvm

#assert_axioms Qvm.index_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.index_resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.public_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.public_resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.relative_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.literal_operand [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.literal_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Narrow.fit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

