import Midfall.Compiler.Evaluator.Guards

/-! Fallback input copy. The length guard uses the EVM size word.
For request bytes read by STATICCALL the upper bound follows from
the checked operand, so this is also exact equality of lengths. -/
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


def restored (d : Ports) (s : EvmState) : EvmState :=
  {touchMemory s d.frameBase d.frameLen with
    memory := copyInto s.memory d.frameBase 0 d.frameLen s.env.calldata}

def Request (d : Ports) (s : EvmState) : List UInt8 :=
  readBytes s.memory d.frameBase d.frameLen

def SameFrame (d : Ports) (s t : EvmState) : Prop :=
  ∀ i, d.frameBase ≤ i → i < d.frameEnd → t.memory i = s.memory i

def Admitted (d : Ports) (a : Window) (s : EvmState) : Prop :=
  free s ≤ d.output ∧ Length d s ∧ a.Fixed (restored d s)

theorem Ports.Fits.frameRange (fit : d.Fits) :
    d.output ≤ d.frameBase ∧ d.frameBase+d.frameLen ≤ 2^256 := by
  unfold Ports.Fits QuotientExternal.frameEnd at fit
  omega

theorem Length.exact (fit : d.Fits) (hl : s.env.calldata.length < 2^256) :
    Length d s ↔ s.env.calldata.length = d.frameLen := by
  constructor
  · intro h
    have he := congrArg BitVec.toNat h
    rwa [word_nat hl,word_nat fit.frameLen] at he
  · exact congrArg word

@[simp] theorem Request.length (d : Ports) (s : EvmState) :
    (Request d s).length = d.frameLen := by simp [Request,readBytes]

theorem Request.bound (fit : d.Fits) (s : EvmState) : (Request d s).length < 2^256 := by
  rw [Request.length]
  exact fit.frameLen

theorem restored_writes (d : Ports) (s : EvmState) :
    Writes d.frameBase d.frameLen s (restored d s) := by
  refine ⟨rfl,?_⟩
  intro i hi
  change copyInto _ _ _ _ _ i = _
  rw [copyInto,ite_eq_right (by omega)]

theorem Quiet.restored (quiet : Quiet s t) (d : Ports) :
    (Evaluator.restored d t).memory = (Evaluator.restored d s).memory := by
  simp only [Evaluator.restored,quiet.env,quiet.mem]

theorem hydrate_exec (support : Supports d.output impl) (fit : d.Fits)
    (f : FunEnv (machine impl)) (s : EvmState) :
    ExecStmt (machine impl) f [] s (hydrate d) [] (restored d s) .normal := by
  refine .exprStmt (.builtinOk (.argsCons (.argsCons (.argsCons .argsNil .lit) .lit) .lit)
    (support ⟨?_,?_⟩))
  · change Permissions.Range d.output (word d.frameBase).toNat (word d.frameLen).toNat
    rw [word_nat fit.frameBase,word_nat fit.frameLen]
    exact .inr (.inr fit.frameRange)
  · change stepOp .calldatacopy [word d.frameBase,word 0,word d.frameLen] s = _
    simp only [stepOp,word_nat fit.frameBase,word_nat fit.frameLen]
    rfl

theorem restored_frame (h : t.env.calldata = Request d s) : SameFrame d s (restored d t) := by
  intro i lo hi
  unfold QuotientExternal.frameEnd at hi
  change copyInto t.memory d.frameBase 0 d.frameLen t.env.calldata i = _
  rw [copyInto,ite_eq_left ⟨lo,hi⟩,Nat.zero_add,h,Request,byte_read _ (by omega),Nat.add_sub_of_le lo]

theorem SameFrame.load (h : SameFrame d s t) (lo : d.frameBase ≤ p) (hi : p+32 ≤ d.frameEnd) :
    loadWord t.memory p = loadWord s.memory p := by
  apply Midfall.Yul.Word.loadWord_congr
  intro j hj
  exact h _ (by omega) (by omega)

theorem SameFrame.fixed (h : SameFrame d s t) (ha : d.Contains a) (hs : a.Fixed s) : a.Fixed t := by
  unfold Ports.Contains Window.stop at ha
  intro i hi
  exact (h _ (by omega) (by omega)).trans (hs i hi)

theorem admit (h : t.env.calldata = Request d s) (hf : free t ≤ d.output)
    (ha : d.Contains a) (hs : a.Fixed s) : Admitted d a t :=
  ⟨hf,congrArg word (by rw [h,Request.length]), (restored_frame h).fixed ha hs⟩

#assert_axioms Length.exact [propext, Quot.sound] native []
#assert_axioms Request.bound [propext, Quot.sound] native []
#assert_axioms restored_writes [propext, Quot.sound] native []
#assert_axioms hydrate_exec [propext, Classical.choice, Quot.sound] native []
#assert_axioms restored_frame [propext, Quot.sound] native []
#assert_axioms SameFrame.load [propext, Quot.sound] native []
#assert_axioms admit [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

