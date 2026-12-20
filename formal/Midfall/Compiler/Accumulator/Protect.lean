import Midfall.Compiler.Accumulator.Linear
import Midfall.Compiler.Transcript.Spared

/-! Extra interval checks for the three words or byte ranges needed after
the final PCS stage. These checks use the actual transcript effects and
the existing quotient and weight frame analyses. -/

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


open Midfall.Generator.Certified (CertOut)
variable {l : Vm.Plan} {o : CertOut} {w : Weights.Config}
  {s t : EvmState} {cd : Bytes} {xs : List Parser.Effect}

def ParserSafe (l : Vm.Plan) (xs : List Parser.Effect) : Prop :=
  Parser.Spared (pn l.memory.vkMptr) 32 xs ∧
  Parser.Spared (lhs l) 128 xs ∧ Parser.Spared (rhs l) 128 xs

instance (l : Vm.Plan) (xs : List Parser.Effect) : Decidable (ParserSafe l xs) := by
  unfold ParserSafe
  infer_instance

theorem Carry.parser (hs : ParserSafe l xs) (h : Parser.Same s t (Parser.applyAll cd s.memory xs)) :
    Carry l s t := by
  refine ⟨?_,?_,?_⟩
  · rw [h.memory]
    exact hs.1.load
  · change Parser.bytes t.memory _ _ = _
    rw [h.memory]
    exact hs.2.1.bytes
  · change Parser.bytes t.memory _ _ = _
    rw [h.memory]
    exact hs.2.2.bytes

def WeightSafe (l : Vm.Plan) (w : Weights.Config) : Prop :=
  w.free (pn l.memory.vkMptr) 32 ∧ w.free (lhs l) 128 ∧ w.free (rhs l) 128

instance (l : Vm.Plan) (w : Weights.Config) : Decidable (WeightSafe l w) := by
  unfold WeightSafe
  infer_instance

theorem Carry.weights (hs : WeightSafe l w) (h : Weights.Changed w s t) : Carry l s t :=
  ⟨h.word hs.1,h.bytes hs.2.1,h.bytes hs.2.2⟩

def MiddleSafe (o : CertOut) (w : Weights.Config) : Prop :=
  Middle.Safe o w (pn o.out.plan.memory.vkMptr) 32 ∧
  Middle.Safe o w (lhs o.out.plan) 128 ∧ Middle.Safe o w (rhs o.out.plan) 128

instance (o : CertOut) (w : Weights.Config) : Decidable (MiddleSafe o w) := by
  unfold MiddleSafe
  infer_instance

theorem Carry.middle (hs : MiddleSafe o w) (h : Middle.Preserves o w s t) : Carry o.out.plan s t :=
  ⟨h.word _ hs.1,h.bytes hs.2.1 (by decide),h.bytes hs.2.2 (by decide)⟩

#assert_axioms Carry.parser [propext, Classical.choice, Quot.sound] native []
#assert_axioms Carry.weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms Carry.middle [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

