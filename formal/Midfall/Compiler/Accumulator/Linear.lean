import Midfall.Compiler.Accumulator.Carry
import Midfall.Compiler.Middle.Frame

/-! Preservation through the two adjacent linearization stores.
The frame is also usable after returning from an external evaluator. -/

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

open Direct (heap)
variable {s t : EvmState} {l : Vm.Plan} {p n : Nat}

theorem point_frame {a : Nat}
    (ha : a+128 ≤ p ∨ p+n ≤ a)
    (h : ∀ q, q+32 ≤ p ∨ p+n ≤ q → heap t q = heap s q) :
    bytesAt t a 128 = bytesAt s a 128 := by
  unfold bytesAt readBytes
  congr 2
  refine List.map_congr_left fun i hi => ?_
  have hi' := List.mem_range.mp hi
  let j := min i 96
  have hj : j ≤ i ∧ j ≤ 96 ∧ i-j < 32 := by unfold j; omega
  have hp := h (a+j) (by omega)
  have hb := Middle.byte_of_word hp hj.2.2
  rwa [show a+j+(i-j) = a+i by omega] at hb

theorem Carry.of_words (ha : Away l p n)
    (h : ∀ q, q+32 ≤ p ∨ p+n ≤ q → heap t q = heap s q) : Carry l s t :=
  ⟨h _ ha.1,point_frame ha.2.1 h,point_frame ha.2.2 h⟩

theorem Carry.linear {art : Solidity.Artifact} {G : Type} {alg : Weights.Algebra G}
    (ha : Away art.output.out.plan (Source.quotientSlot art.output) 64)
    (h : Solidity.Delivered art s t alg) : Carry art.output.out.plan s t :=
  Carry.of_words ha h.2.2.1

#assert_axioms Carry.of_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms Carry.linear [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

