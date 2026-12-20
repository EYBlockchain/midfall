import Midfall.Compiler.Coverage.SyntaxQvmParsed
import Midfall.Compiler.Coverage.SyntaxWidth
import Midfall.Compiler.Evaluator.Generate

/-! Every constant of the standalone evaluator is an unambiguous Yul-sized numeral. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Eval

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (cAddr)
open Evaluator
open Scope.Grammar (body statement declaration braces)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {l : Vm.Plan} {ext : QuotientExternal} {o : CertOut} {q : PlannedQuotient}
  {a : Window} {d : Ports} {c : PartialCtx}

open Midfall.Assumptions (r)

structure Layout (l : Vm.Plan) (ext : QuotientExternal) : Prop where
  vkMptr : Offset l.memory.vkMptr
  challengeMptr : Offset l.memory.challengeMptr
  thetaMptr : Offset l.memory.thetaMptr
  betaMptr : Offset l.memory.betaMptr
  gammaMptr : Offset l.memory.gammaMptr
  trashChallengeMptr : Offset l.memory.trashChallengeMptr
  yMptr : Offset l.memory.yMptr
  xMptr : Offset l.memory.xMptr
  x1Mptr : Offset l.memory.x1Mptr
  x2Mptr : Offset l.memory.x2Mptr
  x3Mptr : Offset l.memory.x3Mptr
  x4Mptr : Offset l.memory.x4Mptr
  xNMptr : Offset l.memory.xNMptr
  xNMinus1InvMptr : Offset l.memory.xNMinus1InvMptr
  lLastMptr : Offset l.memory.lLastMptr
  lBlindMptr : Offset l.memory.lBlindMptr
  l0Mptr : Offset l.memory.l0Mptr
  instanceEvalMptr : Offset l.memory.instanceEvalMptr
  quotientEvalMptr : Offset l.memory.quotientEvalMptr
  reversedEvalsMptr : Offset l.memory.reversedEvalsMptr
  selectorAccMptr : l.memory.selectorAccMptr < 2^128
  quotientReturnMptr : l.memory.quotientReturnMptr < 2^128
  frameBase : ext.frameBase < 2^128
  frameLen : ext.frameLen < 2^128
  outputLen : ext.outputLen < 2^128
  magic : ext.magic < 2^256

theorem layout (h : Constants.Fits c) (he : c.memory = l.memory)
    (hp : (ports l ext).Fits) (hw : ext.frameLen < 2^128) : Layout l ext := by
  have e : pn l.memory.quotientEvalMptr < 2^128 := by
    rw [← he]; exact h.quotientEvalMptr.bound
  have f : ext.frameBase ≤ pn l.memory.quotientEvalMptr := hp.2.2.2.2.1
  have u : l.memory.quotientReturnMptr + ext.outputLen ≤ ext.frameBase := hp.2.2.1
  exact ⟨he ▸ h.vkMptr,
    he ▸ h.challengeMptr,
    he ▸ h.thetaMptr,
    he ▸ h.betaMptr,
    he ▸ h.gammaMptr,
    he ▸ h.trashChallengeMptr,
    he ▸ h.yMptr,
    he ▸ h.xMptr,
    he ▸ h.x1Mptr,
    he ▸ h.x2Mptr,
    he ▸ h.x3Mptr,
    he ▸ h.x4Mptr,
    he ▸ h.xNMptr,
    he ▸ h.xNMinus1InvMptr,
    he ▸ h.lLastMptr,
    he ▸ h.lBlindMptr,
    he ▸ h.l0Mptr,
    he ▸ h.instanceEvalMptr,
    he ▸ h.quotientEvalMptr,
    he ▸ h.reversedEvalsMptr,
    he ▸ h.selectorAccMptr,
    he ▸ h.quotientReturnMptr,
    by omega,hw,by omega,hp.2.2.2.2.2.2.2⟩

def values (l : Vm.Plan) (ext : QuotientExternal) : Table :=
  [("VK_MPTR",pn l.memory.vkMptr),
   ("CHALLENGE_MPTR",pn l.memory.challengeMptr),
   ("THETA_MPTR",pn l.memory.thetaMptr),
   ("BETA_MPTR",pn l.memory.betaMptr),
   ("GAMMA_MPTR",pn l.memory.gammaMptr),
   ("TRASH_CHALLENGE_MPTR",pn l.memory.trashChallengeMptr),
   ("Y_MPTR",pn l.memory.yMptr),
   ("X_MPTR",pn l.memory.xMptr),
   ("X1_MPTR",pn l.memory.x1Mptr),
   ("X2_MPTR",pn l.memory.x2Mptr),
   ("X3_MPTR",pn l.memory.x3Mptr),
   ("X4_MPTR",pn l.memory.x4Mptr),
   ("X_N_MPTR",pn l.memory.xNMptr),
   ("X_N_MINUS_1_INV_MPTR",pn l.memory.xNMinus1InvMptr),
   ("L_LAST_MPTR",pn l.memory.lLastMptr),
   ("L_BLIND_MPTR",pn l.memory.lBlindMptr),
   ("L_0_MPTR",pn l.memory.l0Mptr),
   ("INSTANCE_EVAL_MPTR",pn l.memory.instanceEvalMptr),
   ("QUOTIENT_EVAL_MPTR",pn l.memory.quotientEvalMptr),
   ("REVERSED_EVALS_MPTR",pn l.memory.reversedEvalsMptr),
   ("SELECTOR_ACC_MPTR",l.memory.selectorAccMptr),
   ("TRACE_U256_MPTR",l.memory.quotientReturnMptr),
   ("QUOTIENT_OUTPUT_MPTR",l.memory.quotientReturnMptr),
   ("QUOTIENT_FRAME_BASE",ext.frameBase),
   ("QUOTIENT_FRAME_LEN",ext.frameLen),
   ("QUOTIENT_OUTPUT_LEN",ext.outputLen),
   ("QUOTIENT_MAGIC",ext.magic)]

def constants (l : Vm.Plan) (ext : QuotientExternal) : Table :=
  ("FR_MODULUS",r) :: values l ext

def labels := ["FR_MODULUS","VK_MPTR",
  "CHALLENGE_MPTR",
  "THETA_MPTR",
  "BETA_MPTR",
  "GAMMA_MPTR",
  "TRASH_CHALLENGE_MPTR",
  "Y_MPTR",
  "X_MPTR",
  "X1_MPTR",
  "X2_MPTR",
  "X3_MPTR",
  "X4_MPTR",
  "X_N_MPTR",
  "X_N_MINUS_1_INV_MPTR",
  "L_LAST_MPTR",
  "L_BLIND_MPTR",
  "L_0_MPTR",
  "INSTANCE_EVAL_MPTR",
  "QUOTIENT_EVAL_MPTR",
  "REVERSED_EVALS_MPTR",
  "SELECTOR_ACC_MPTR",
  "TRACE_U256_MPTR",
  "QUOTIENT_OUTPUT_MPTR",
  "QUOTIENT_FRAME_BASE",
  "QUOTIENT_FRAME_LEN",
  "QUOTIENT_OUTPUT_LEN",
  "QUOTIENT_MAGIC"]

theorem map_labels (l : Vm.Plan) (ext : QuotientExternal) :
    (constants l ext).map Prod.fst = labels := rfl

theorem titles : Constants.Titles labels := by decide +kernel

private theorem wide {n : Nat} (h : n < 2^128) : n < 2^256 := by omega

theorem Layout.scope (h : Layout l ext) : Scope.Constants (constants l ext) := by
  apply Constants.closed (by rw [map_labels]; exact titles)
  simp only [Constants.Width,constants,values,List.forall_mem_cons,List.not_mem_nil,
    false_implies,forall_const,and_true]
  exact ⟨by decide +kernel,
    wide h.vkMptr.bound,
    wide h.challengeMptr.bound,
    wide h.thetaMptr.bound,
    wide h.betaMptr.bound,
    wide h.gammaMptr.bound,
    wide h.trashChallengeMptr.bound,
    wide h.yMptr.bound,
    wide h.xMptr.bound,
    wide h.x1Mptr.bound,
    wide h.x2Mptr.bound,
    wide h.x3Mptr.bound,
    wide h.x4Mptr.bound,
    wide h.xNMptr.bound,
    wide h.xNMinus1InvMptr.bound,
    wide h.lLastMptr.bound,
    wide h.lBlindMptr.bound,
    wide h.l0Mptr.bound,
    wide h.instanceEvalMptr.bound,
    wide h.quotientEvalMptr.bound,
    wide h.reversedEvalsMptr.bound,
    wide h.selectorAccMptr,
    wide h.quotientReturnMptr,
    wide h.quotientReturnMptr,
    wide h.frameBase,
    wide h.frameLen,
    wide h.outputLen,
    h.magic⟩

theorem Layout.supply (h : Layout l ext) : Typing.Supply Qvm.names (constants l ext) :=
  Typing.Supply.of_scope h.scope (by rw [map_labels]; decide +kernel)
    (by rw [map_labels]; decide +kernel)

#assert_axioms layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms map_labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms titles [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms Layout.supply [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
