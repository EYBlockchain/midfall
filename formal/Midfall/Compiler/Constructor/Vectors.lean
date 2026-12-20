import Midfall.Compiler.Constructor.Guards

/-!
Known-answer vectors at the precompile boundary, in EVM word order.
Input words and output words are independent of Yul state. The caller
must establish the exact input span before invoking a probe.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)


def invTwo : Nat := ((2:Fr r)⁻¹).val

theorem two_ne_zero : (2:ZMod r) ≠ 0 := by decide

theorem two_val : (2:ZMod r).val = 2 := by
  simpa using (ZMod.val_natCast_of_lt (n := r) (a := 2) (by decide))

theorem invTwo_lt : invTwo < 2^256 := (ZMod.val_lt _).trans Vm.Execution.r_bound

theorem invTwo_correct : invTwo * 2 % r = 1 := by
  unfold invTwo
  have he := ZMod.val_mul ((2:ZMod r)⁻¹) 2
  rw [inv_mul_cancel₀ two_ne_zero,two_val,ZMod.val_one] at he
  exact he.symm

namespace Probe

def inputs (l : Layout) : Probe → List Nat
  | .inverse => [32,32,32,2,r-2,r]
  | .addZero => List.replicate 8 0
  | .addGen => katG1GenWords ++ katG1GenWords
  | .scaleGen => katG1GenWords ++ [2]
  | .subgroup => katOffSubgroupWords ++ [1]
  | .cancel => (katG1GenWords ++ katG2GenWords) ++ (katG1NegWords ++ katG2GenWords)
  | .twice => (katG1GenWords ++ katG2GenWords) ++ (katG1GenWords ++ katG2GenWords)
  | .wide => List.replicate l.words 0
  | .identity => List.replicate 24 0

def outputs : Probe → List Nat
  | .inverse => [invTwo]
  | .addZero | .wide => List.replicate 4 0
  | .addGen | .scaleGen => katG1DoubleWords
  | .subgroup => []
  | .cancel | .identity => [1]
  | .twice => [0]

def expected (a : Probe) (s : EvmState) : CallResponse :=
  match a.test with
  | none => Yul.Bridge.failResp s
  | some _ => Opening.response s (bytesOfWords a.outputs)

theorem input_width (a : Probe) (l : Layout) : 32*(a.inputs l).length = a.length l := by
  cases a <;> first | rfl | simp only [inputs,List.length_replicate,length,Layout.width]

theorem output_size {a : Probe} {k : Test} (ht : a.test = some k) :
    (bytesOfWords a.outputs).size = a.size := by
  rw [words_size]
  cases a <;> first | rfl | cases ht

theorem request_input {a : Probe} {l : Layout} {s : EvmState}
    (h : Span s (a.base l) (a.inputs l)) :
    ByteArray.mk (a.request l s).input.toArray = bytesOfWords (a.inputs l) :=
  h.get (a.input_width l)

theorem expected_span (a : Probe) (l : Layout) (s : EvmState) :
    Span (a.reply l s (a.expected s)) a.dest a.outputs := by
  unfold expected
  cases ht : a.test with
  | none =>
    have he : a.outputs = [] := by cases a <;> first | rfl | cases ht
    rw [he]
    exact Span.empty _ _
  | some k =>
    exact Span.of_bytes (Opening.returned_bytes _ _ _ _ _ (output_size ht))

#assert_axioms invTwo_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms expected_span [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
