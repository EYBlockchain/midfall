import Midfall.Compiler.Evaluator.Packing

/-! Actual mstore, selector loop and return proof for the evaluator suffix. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}


theorem Ports.Fits.output_range (h : d.Fits) :
    Permissions.Range d.output d.output d.outputLen := by
  unfold Ports.Fits at h
  exact .inr (.inr ⟨le_rfl,by omega⟩)

theorem tag_exec (support : Supports d.output impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (V : VEnv (machine impl)) (s : EvmState) :
    ExecStmt (machine impl) f V s (storeMagic d) V (tagged d s) .normal := by
  unfold Ports.Fits at fit
  exact store support (.num _ _) ⟨le_rfl,by omega⟩ (.lit (l := .number d.magic))

theorem pack_exec (support : Supports d.output impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (V : VEnv (machine impl)) (s : EvmState) :
    ∃ t, ExecStmts (machine impl) f V s
        ([storeMagic d,copyOne (second (num d.output)) (num d.expected)] ++
          copyWords d.count (compact (num d.output)) (slot d)) V t .normal ∧ Packed d s t := by
  have hs : d.output ≤ d.output+32 ∧ d.output+32+32 ≤ 2^256 := by
    unfold Ports.Fits at fit;omega
  have secondSlot := one support (Plain.second support (.num V d.output)) (.num _ _) hs
    fit.expected f (tagged d s)
  have dest : Pointer V (compact (num d.output)) (d.output+64) :=
    Pointer.compact support (fun _ => .num _ _)
  obtain ⟨t,h,done⟩ := copy_words support f dest (Pointer.slot support V d)
    fit.compact (firstTwo d s)
  exact ⟨_,.seqCons (tag_exec support fit f V s) (.seqCons secondSlot h),packed fit done⟩

def returned (d : Ports) (s : EvmState) : EvmState :=
  {touchMemory s d.output d.outputLen with
    halted := some (.ret, readBytes s.memory d.output d.outputLen)}

theorem return_exec (support : Supports d.output impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (V : VEnv (machine impl)) (s : EvmState) :
    ExecStmt (machine impl) f V s (.exprStmt (.builtin .ret [num d.output,num d.outputLen]))
      V (returned d s) .halt := by
  refine .exprStmtHalt (.builtinHalt (.argsCons (.argsCons .argsNil .lit) .lit)
    (support ⟨?_,?_⟩))
  · change Permissions.Range d.output (word d.output).toNat (word d.outputLen).toNat
    rw [word_nat fit.output,word_nat fit.outputLen]
    exact fit.output_range
  · change stepOp .ret [word d.output,word d.outputLen] s = _
    simp only [stepOp,word_nat fit.output,word_nat fit.outputLen]
    rfl

theorem finish_exec (support : Supports d.output impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (V : VEnv (machine impl)) (s : EvmState) :
    ∃ t bs, ExecStmts (machine impl) f V s (finish d) V t .halt ∧
      Ended d.output s t ∧ t.halted = some (.ret,bs) ∧
      Payload d (result d s) (coefficient d s) bs := by
  obtain ⟨t,run,h⟩ := pack_exec support fit f V s
  have endFrame := (h.writes.frame le_rfl).trans (Frame.touch _ t d.output d.outputLen)
  exact ⟨_,_,Sequence.append run (Sequence.cons (return_exec support fit f V t)),
    endFrame.stop _ _,rfl,h.payload fit⟩

#assert_axioms tag_exec [propext, Quot.sound] native []
#assert_axioms pack_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms return_exec [propext, Quot.sound] native []
#assert_axioms finish_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

