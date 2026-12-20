import Midfall.Compiler.Accumulator.Program

/-! The three memory regions needed by accumulator batching.
This frame composes across transcript, quotient and PCS stages,
including the optional external evaluator. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

variable {s t u : EvmState} {l : Vm.Plan} {p n : Nat}

structure Carry (l : Vm.Plan) (s t : EvmState) : Prop where
  digest : loadWord t.memory (pn l.memory.vkMptr) = loadWord s.memory (pn l.memory.vkMptr)
  left : bytesAt t (lhs l) 128 = bytesAt s (lhs l) 128
  right : bytesAt t (rhs l) 128 = bytesAt s (rhs l) 128

theorem Carry.refl (l : Vm.Plan) (s : EvmState) : Carry l s s := ⟨rfl,rfl,rfl⟩

theorem Carry.trans (h : Carry l s t) (k : Carry l t u) : Carry l s u :=
  ⟨k.digest.trans h.digest,k.left.trans h.left,k.right.trans h.right⟩

def Away (l : Vm.Plan) (p n : Nat) : Prop :=
  (pn l.memory.vkMptr + 32 ≤ p ∨ p+n ≤ pn l.memory.vkMptr) ∧
  (lhs l + 128 ≤ p ∨ p+n ≤ lhs l) ∧
  (rhs l + 128 ≤ p ∨ p+n ≤ rhs l)

instance (l : Vm.Plan) (p n : Nat) : Decidable (Away l p n) := by
  unfold Away
  infer_instance

theorem Carry.of_outside (ha : Away l p n) (h : Opening.Outside s t p n) : Carry l s t := by
  refine ⟨?_,h.bytes ha.2.1,h.bytes ha.2.2⟩
  apply Midfall.Yul.Word.loadWord_congr
  intro i hi
  apply h
  have := ha.1
  omega

theorem Carry.of_memory (h : t.memory = s.memory) : Carry l s t := by
  constructor <;> simp only [bytesAt,h]

theorem Away.sub {i k : Nat} (h : Away l p n) (h₁ : p ≤ i) (h₂ : i+k ≤ p+n) :
    Away l i k := by
  unfold Away at *
  omega

#assert_axioms Carry.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms Carry.of_outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Away.sub [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

