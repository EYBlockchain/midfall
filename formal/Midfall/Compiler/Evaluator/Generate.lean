import Midfall.Compiler.Evaluator.Total
import Midfall.Compiler.Evaluator.Template

/-!
Split-render production. The compact blocks are computed before the
choice between inline and external lowering. Restore those exact
blocks and their helper flags for the separate evaluator. Both the
generated file and any supplied replacement go through the full parser
and the same semantic checks.
-/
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

variable {b : Body} {src : Bytes} {c : ExternalCalls} {g : ExternalGas}
  {xs : List (Ident × U256)} {o : Outcome} {bs : List UInt8}

open Midfall.Generator (PlannedQuotient EvaluatorCtx
  hexFilter hexPaddedFilter partialCtxOfVerifier renderQuotientHelpers renderQuotientNumeratorBlock)
open Vm.Execution (vkBase)

def compactModel (out : CertOut) (q : PlannedQuotient) : CertOut :=
  let blocks := out.out.qblocks
  let m := { out.out.model with
    quotientExternal := none
    -- The auxiliary contract is compiled before either deployment pin is known.
    expectedQuotientCodehash := none
    expectedQuotientLen := none
    quotientProgram := some q.program
    quotientPow5Helper := blocks.helperFlags.pow5
    quotientLimb7Helper := blocks.helperFlags.limb7
    quotientWideLimb7Helper := blocks.helperFlags.wideLimb7
    quotientInlineComputations := blocks.inlineComputations
    quotientEvalNumerComputations := blocks.evalNumerComputations
    quotientPostVmComputations := blocks.postVmComputations
    quotientNativePermutationComputation := blocks.nativePermutationComputation
    quotientNativeLookupComputation := blocks.nativeLookupComputation
    quotientNativeIdentityComputations := blocks.nativeIdentityComputations }
  {out with out := {out.out with model := m}}

def offset (l : Vm.Plan) := 32 * (l.vk.quotientProgramOffsetWords.getD 0)

/-- An unaligned interpreter read may start at the last instruction
byte. Round up the end of that read to an aligned guard boundary. -/
def spanWords (q : PlannedQuotient) := (q.program.len + 62) / 32

def stream (l : Vm.Plan) (q : PlannedQuotient) : Window :=
  ⟨vkBase l + offset l,spanWords q,
    l.vk.bytes.extract (offset l) (offset l + 32 * spanWords q)⟩

def core (out : CertOut) (q : PlannedQuotient) : Body :=
  Vm.Execution.program (compactModel out q)

def generated (out : CertOut) (ext : QuotientExternal) (q : PlannedQuotient) : Body :=
  let l := out.out.plan
  fallback (ports l ext) (stream l q) (core out q)

def context (l : Vm.Plan) (ext : QuotientExternal) : EvaluatorCtx :=
  let m := l.memory
  { vkMptr := m.vkMptr
    challengeMptr := m.challengeMptr
    thetaMptr := m.thetaMptr
    betaMptr := m.betaMptr
    gammaMptr := m.gammaMptr
    trashChallengeMptr := m.trashChallengeMptr
    yMptr := m.yMptr
    xMptr := m.xMptr
    x1Mptr := m.x1Mptr
    x2Mptr := m.x2Mptr
    x3Mptr := m.x3Mptr
    x4Mptr := m.x4Mptr
    xNMptr := m.xNMptr
    xNMinus1InvMptr := m.xNMinus1InvMptr
    lLastMptr := m.lLastMptr
    lBlindMptr := m.lBlindMptr
    l0Mptr := m.l0Mptr
    instanceEvalMptr := m.instanceEvalMptr
    quotientEvalMptr := m.quotientEvalMptr
    reversedEvalsMptr := m.reversedEvalsMptr
    selectorAccMptr := m.selectorAccMptr
    quotientReturnMptr := m.quotientReturnMptr
    quotientExternal := ext
    simpleSelectorCols := l.sortedSimple
    trace := false }

def guardLines (a : Window) : String :=
  String.join ((List.range a.count).map fun i =>
    "\n            if iszero(eq(mload(" ++ hexFilter (a.base+32*i) ++ "), " ++
      hexPaddedFilter 64 (a.atWord i).toNat ++ ")) { revert(0, 0) }")

def renderWith (out : CertOut) (ext : QuotientExternal) (q : PlannedQuotient) : Bytes :=
  let l := out.out.plan
  let ctx := partialCtxOfVerifier (compactModel out q).out.model
  (Template.render (context l ext) (guardLines (stream l q))
    (renderQuotientHelpers ctx) (renderQuotientNumeratorBlock ctx)).toUTF8

def render (out : CertOut) : Option Bytes := do
  let ext ← out.out.model.quotientExternal
  let q ← out.out.plan.quotient
  return renderWith out ext q

def checkShell (fuel : Nat) (out : CertOut) (ext : QuotientExternal)
    (q : PlannedQuotient) (src : Bytes) : Bool :=
  let l := out.out.plan
  let d := ports l ext
  let a := stream l q
  let b := core out q
  checkSource src (fallback d a b) && checkBody (8 * Vm.Execution.allowance fuel (compactModel out q) q + 32) d a b

structure Shell (out : CertOut) (ext : QuotientExternal) (q : PlannedQuotient) (src : Bytes) :
    Prop where
  source : Bound src (generated out ext q)
  safe : Safe (ports out.out.plan ext) (stream out.out.plan q) (core out q)

variable {out : CertOut} {ext : QuotientExternal} {plan : PlannedQuotient}

theorem checkShell_sound (ok : checkShell n out ext plan src = true) : Shell out ext plan src :=
  ⟨checkSource_sound (Bool.and_eq_true_iff.mp ok).1,
    checkBody_sound (Bool.and_eq_true_iff.mp ok).2⟩

theorem Shell.transfer {other : Bytes} {ts : List Parity.Token}
    (h : Shell out ext plan src) (ha : Parity.Scanned src ts) (hb : Parity.Scanned other ts) :
    Shell out ext plan other := ⟨h.source.transfer ha hb,h.safe⟩

#assert_axioms checkShell_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.transfer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator
