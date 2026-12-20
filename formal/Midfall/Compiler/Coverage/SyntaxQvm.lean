import Midfall.Compiler.Scope.Names
import Midfall.Lowering.GenAstQvm
import Midfall.Compiler.Coverage.Vm.Tree

/-! Structured target of the certified compact program. The callback
stores are actual typed writes in native family order. No callback is
identified by the text-only lexer of the legacy generator. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

structure Replies where
  permutation : List Write
  lookup : List Write
  trash : List Write

def replies (l : Vm.Plan) (o : Direct.Structured.Output) : Replies :=
  let put := Callback.horner l.memory.quotientTmpMptr (pn l.memory.yMptr)
  ⟨o.permutation.toList.map put,o.lookup.toList.map put,o.trash.toList.map put⟩

structure Valid (a : Replies) : Prop where
  permutation : Writes.Valid (2^40) a.permutation
  lookup : Writes.Valid (2^40) a.lookup
  trash : Writes.Valid (2^40) a.trash

structure Match (c : PartialCtx) (a : Replies) : Prop where
  inlines : c.quotientInlineComputations = []
  permutation : c.quotientNativePermutationComputation = a.permutation.map Write.text
  lookup : c.quotientNativeLookupComputation = a.lookup.map Write.text
  identity : c.quotientNativeIdentityComputations = []
  post : c.quotientPostVmComputations = [a.trash.map Write.text]

def boundary (p : QuotientProgram) : Scope.S :=
  yif (yop .or [yvar "q_has_top",yop .xor [yvar "q_sp",ylit p.stackMptr]])
    [yexpr (ycall "q_program_fail" [])]

def respond (p : QuotientProgram) (ws : List Write) : Body :=
  boundary p :: ws.map Write.emit

def native (p : QuotientProgram) (a : Replies) : List (Literal × Body) :=
  let tc := templateConstantsDefault.quotientVm.op
  (if p.opUsage.nativePermutation && a.permutation.length > 0 then
      [(.number tc.nativePermutation,respond p a.permutation)] else []) ++
  (if p.opUsage.nativeLookup && a.lookup.length > 0 then
      [(.number tc.nativeLookup,respond p a.lookup)] else [])

def arms (c : PartialCtx) (p : QuotientProgram) (a : Replies) : List (Literal × Body) :=
  let tc := templateConstantsDefault.quotientVm
  qvmOpcodeArms c p tc ++ native p a ++ qvmFoldArms c p tc

def dispatch (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Scope.S :=
  .switch (yvar "q_op") (arms c p a) (some [yexpr (ycall "q_program_fail" [])])

def loop (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Scope.S :=
  .forLoop [] (yop .lt [yvar "q_pc",yvar "q_end"]) []
    (qvmLoopPre ++ [dispatch c p a])

def tests (p : QuotientProgram) : Body :=
  [yif (yop .iszero [yop .eq [yvar "q_pc",yvar "q_end"]]) [yexpr (ycall "q_program_fail" [])],
   yif (yvar "q_has_top") [yexpr (ycall "q_program_fail" [])],
   yif (yop .iszero [yop .eq [yvar "q_sp",ylit p.stackMptr]]) [yexpr (ycall "q_program_fail" [])]]

def update (p : QuotientProgram) (u : QuotientSelectorTail) : Scope.S :=
  yblock [ylet "q_sel_ptr" (yop .add [yvar "SELECTOR_ACC_MPTR",ylit u.selectorOffset]),
    yexpr (yop .mstore [yvar "q_sel_ptr",yop .mulmod [yop .mload [yvar "q_sel_ptr"],
      yop .mload [yop .add [ylit p.selectorPowerMptr,ylit u.powerOffset]],yvar "r"]])]

def finish (p : QuotientProgram) : Body :=
  [ylet "linearization_expected_eval" (yop .addmod [ylit 0,
    yop .sub [yvar "r",yop .mload [ylit p.evalNumerMptr]],yvar "r"]),
   yexpr (yop .mstore [yvar "QUOTIENT_EVAL_MPTR",yvar "linearization_expected_eval"]),
   yexpr (yop .pop [yvar "y"])]

def suffix (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Body :=
  tests p ++ a.trash.map Write.emit ++
    (if c.simpleSelectorCols.length > 0 then p.selectorTailUpdates.map (update p) else []) ++ finish p

def inner (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Body :=
  qvmPrologue c p templateConstantsDefault.quotientVm ++ [loop c p a] ++ suffix c p a

def program (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Body :=
  emitQuotientHelpersAt false ++ [.block (inner c p a)]

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
