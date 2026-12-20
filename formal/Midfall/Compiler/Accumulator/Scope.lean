import Midfall.Compiler.Accumulator.Program

/-! Resolve the six accumulator helpers at the exact lexical site of
their definitions. Every parameter, result name, and instruction
belongs to the closed checked program. -/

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

variable {c : ExternalCalls} {gas : ExternalGas}
  {f : FunEnv (Dialect c gas)} {V W : VEnv (Dialect c gas)}
  {s t : EvmState} {l : Vm.Plan} {offset : Nat}

def bodyOf (xs : Body) : Body :=
  match xs with
  | [.funDef _ _ _ b] => b
  | _ => []

def shiftCode := bodyOf emitLoadAccCoordShifted
def sentinelCode := bodyOf (Inline.inlineContractConstants bls emitIsBlsPMinusOne)
def packingCode := bodyOf emitCheckAccCoordPacking
def coordCode := bodyOf (Inline.inlineContractConstants bls emitLoadAccCoord)
def pointCode := bodyOf (emitLoadAccPoint 4)

def shiftDecl : FDecl (Dialect c gas) :=
  ⟨["src", "bits", "n", "base", "limbs_per_word"], ["hi", "lo"], shiftCode⟩
def sentinelDecl : FDecl (Dialect c gas) :=
  ⟨["hi", "lo"], ["yes"], sentinelCode⟩
def packingDecl : FDecl (Dialect c gas) :=
  ⟨["src", "bits", "n", "limbs_per_word"], ["ok"], packingCode⟩
def coordDecl : FDecl (Dialect c gas) :=
  ⟨["src", "bits", "n", "base", "limbs_per_word"], ["ok", "hi", "lo"], coordCode⟩
def pointDecl : FDecl (Dialect c gas) :=
  ⟨["dst", "src", "bits", "n", "base"], ["ok", "is_id"], pointCode⟩
def validateDecl (l : Vm.Plan) (offset : Nat) : FDecl (Dialect c gas) :=
  ⟨["success", "r"], ["out", "precompile_failed"], validation (scratch l) offset (sites l)⟩

structure HasHelpers (f : FunEnv (Dialect c gas)) (l : Vm.Plan) (offset : Nat) : Prop where
  shift : lookupFun f "load_acc_coord_shifted" = some (shiftDecl, f)
  sentinel : lookupFun f "is_bls_p_minus_one" = some (sentinelDecl, f)
  packing : lookupFun f "check_acc_coord_packing" = some (packingDecl, f)
  coord : lookupFun f "load_acc_coord" = some (coordDecl, f)
  point : lookupFun f "load_acc_point" = some (pointDecl, f)
  validate : lookupFun f "validate_public_accumulator" = some (validateDecl l offset, f)

def reserved : List String :=
  ["load_acc_coord_shifted", "is_bls_p_minus_one", "check_acc_coord_packing",
   "load_acc_coord", "load_acc_point", "validate_public_accumulator"]

def clear (xs : Body) : Bool :=
  xs.all fun st => match st with
  | .funDef n _ _ _ => !reserved.contains n
  | _ => true

theorem find_after {pre : Body} (hc : clear pre = true) {name : String} (hn : name ∈ reserved)
    (post : Body) :
    (hoist (Dialect c gas) (pre ++ post)).find? (fun p => p.1 = name) =
    (hoist (Dialect c gas) post).find? (fun p => p.1 = name) := by
  induction pre with
  | nil => rfl
  | cons st pre ih =>
    simp only [clear, List.all_cons, Bool.and_eq_true] at hc
    cases st <;> try exact ih hc.2
    rename_i n ps rs b
    have hne : n ≠ name := by
      intro he
      subst n
      simpa [hn] using hc.1
    unfold hoist
    rw [List.cons_append, List.filterMap_cons, List.find?_cons_of_neg]
    · exact ih hc.2
    · simp [hne]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem hasHelpers {pre : Body} (hc : clear pre = true) (post : Body) :
    HasHelpers (Solidity.top c gas (pre ++ (helpers l offset ++ post))) l offset := by
  constructor <;>
    rw [Solidity.top,lookupFun,find_after hc (by decide)] <;> kernel_rfl

theorem checked_helpers {pre : Body} {cs : Table} (h : Checked l offset cs)
    (hc : clear pre = true) (post : Body) :
    HasHelpers (Solidity.top c gas
      (pre ++ (Inline.inlineContractConstants cs (rawHelpers l offset) ++ post))) l offset := by
  rw [h.functions]
  exact hasHelpers hc post

theorem definitions (f : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (s : EvmState) (l : Vm.Plan) (offset : Nat) :
    ExecStmts (Dialect c gas) f V s (helpers l offset) V s .normal := by
  exact Step.seqCons Step.funDef (Step.seqCons Step.funDef (Step.seqCons Step.funDef
    (Step.seqCons Step.funDef (Step.seqCons Step.funDef (Step.seqCons Step.funDef Step.seqNil)))))

#assert_axioms hasHelpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms definitions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

