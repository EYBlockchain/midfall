import Midfall.Compiler.Constructor.Vectors

/-!
The in-memory known-answer predicates accept the specified output
words. Each assertion reads the exact destination of the call,
including both separate pairing-output locations.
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


variable {s : EvmState} {p n : Nat}

theorem Span.seen (h : Span s p [n]) (i : Option Nat) (hp : p = scratch+i.getD 0)
    (hn : n < 2^256) (hb : p < 2^256) :
    loadWord s.memory (word (scratch + i.getD 0)).toNat = word n := by
  rw [← hp,word_nat hb]
  exact h.read hn

theorem zero4_ok (h : Span s scratch (List.replicate 4 0)) : zero4.eval s.memory = 0 := by
  obtain ⟨h0,h⟩ := h.head
  obtain ⟨h1,h⟩ := h.head
  obtain ⟨h2,h3⟩ := h.head
  simp only [zero4,Test.eval]
  rw [h0.seen none rfl (by decide) (by decide),
    h1.seen (some 32) rfl (by decide) (by decide),
    h2.seen (some 64) rfl (by decide) (by decide),
    h3.seen (some 96) rfl (by decide) (by decide)]
  rfl

theorem double_ok (h : Span s scratch katG1DoubleWords) : badDouble.eval s.memory = 0 := by
  obtain ⟨h0,h⟩ := h.head
  obtain ⟨h1,h⟩ := h.head
  obtain ⟨h2,h3⟩ := h.head
  simp only [badDouble,equalsDouble,Test.eval]
  simp only [h0.seen (some (32*0)) rfl (by decide) (by decide),
    h1.seen (some (32*1)) rfl (by decide) (by decide),
    h2.seen (some (32*2)) rfl (by decide) (by decide),
    h3.seen (some (32*3)) rfl (by decide) (by decide)]
  decide

namespace Probe

theorem content_ok {a : Probe} {k : Test} (ht : a.test = some k)
    (h : Span s a.dest a.outputs) : k.eval s.memory = 0 := by
  cases a <;> simp only [test] at ht <;> cases ht
  · simp only [Test.eval]
    simp only [h.seen none rfl invTwo_lt (by decide),word_nat invTwo_lt,invTwo_correct]
    decide
  · exact zero4_ok h
  · exact double_ok h
  · exact double_ok h
  · simp only [Test.eval]
    simp only [h.seen (some 768) rfl (by decide) (by decide)]
    decide
  · simp only [Test.eval]
    simp only [h.seen (some 768) rfl (by decide) (by decide)]
    decide
  · exact zero4_ok h
  · simp only [Test.eval]
    simp only [h.seen none rfl (by decide) (by decide)]
    decide

theorem expected_passes (a : Probe) (l : Layout) (s : EvmState) :
    a.Passed (a.reply l s (a.expected s)) (a.expected s) := by
  cases ht : a.test with
  | none =>
    apply (negative_iff ht).mpr
    simp only [expected,ht]
    rfl
  | some k =>
    simp only [Passed,ht]
    refine ⟨?_,?_,content_ok ht (a.expected_span l s)⟩
    · simp only [expected,ht]
      rfl
    · simp only [expected,ht]
      change word (bytesOfWords a.outputs).data.toList.length = word a.size
      rw [Array.length_toList,ByteArray.size_data,output_size ht]

#assert_axioms expected_passes [propext, Classical.choice, Quot.sound] native []

end Probe

end Midfall.CheckedGenerator.Constructor
