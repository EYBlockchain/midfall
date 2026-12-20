import Midfall.Compiler.Coverage.SyntaxDeploy
import Midfall.Compiler.Coverage.Flow.Closing

/-! Trace-free ABI notice, local bindings and first two assembly guards. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Envelope
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Source (Body Table Verifier)
open Direct (num)
open YulSemantics.EVM
open Backend
variable {ctx : PartialCtx} {p : Shell.Pin} {m : Model}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)


def notice (two : Bool) :=
  includeGlue ++ vhVerifyNotice ++ vhNatSpecA ++ vhGasFailure ++ vhNatSpecB ++
  vhViewReturns ++ vhGuardOpen ++ hexFilter 4 ++ vhGuardSep1 ++ hexFilter 64 ++
  vhGuardSep2 ++ hexFilter 36 ++ vhGuardSep3 ++ hexFilter 4 ++ vhGuardClose ++
  vhNonEmbeddedVk ++ (if two then vhSplitQuotient else "") ++ vhMainAssemblyOpen

def rows (two : Bool) : {cs : Chars // (notice two).toList = cs} :=
  ⟨_,by
    rewrite [Text.extend_empty]
    delta notice includeGlue vhVerifyNotice vhNatSpecA vhGasFailure vhNatSpecB vhViewReturns
      vhGuardOpen vhGuardSep1 vhGuardSep2 vhGuardSep3 vhGuardClose vhNonEmbeddedVk
      vhSplitQuotient vhMainAssemblyOpen
    simp only [Text.extend_append]
    simp only [Text.extend,Text.hex_eq,Text.toList_ite,Text.literalChars]
    rfl⟩

def chars (p : Shell.Pin) :=
  let s := (rows p.isSome).val
  (s.drop 1).take (if p.isSome then 5693 else 5486)

def abi : Body :=
  [.cond
    (.builtin .iszero [.builtin .and
      [.builtin .eq [.builtin .calldataload [num 4],num 64],
       .builtin .eq [.builtin .calldataload [num 36],.builtin .sub [.var "NUM_INSTANCE_CPTR",num 4]]]])
    [.exprStmt (.builtin .mstore [num 0,.builtin .shl [num 224,.var "ERR_BAD_CALLDATA_SHAPE"]]),
     .exprStmt (.builtin .revert [num 0,num 4])]]

def tokens (p : Shell.Pin) : Toks :=
  Source.entry ++ braces (body abi) ++ Shell.addresses p ++ ["{"] ++ body mainGuardBlock

theorem abi_eq {pv : PlanView} {xs : Table} (a : Solidity.Parameters pv m xs) :
    abiGuardBlock m = abi := by
  rw [abiGuardBlock,a.2.1,a.2.2.1,a.2.2.2.1]
  rfl

theorem cut (p : Shell.Pin) : (notice p.isSome).toList = '\n' :: chars p ++ ('\n' :: light) := by
  rw [(rows _).property]
  cases p with
  | none => decide +kernel
  | some p =>
    change (rows true).val = '\n' :: chars (some (0,0)) ++ ('\n' :: light)
    decide +kernel

theorem notice_ok (p : Shell.Pin) : Lex.Segment (chars p) (tokens p) := by
  cases p with
  | none => exact Lex.Local.verified_ok (by decide +kernel)
  | some p =>
    change Lex.Segment (chars (some (0,0))) (tokens (some (0,0)))
    exact Lex.Local.verified_ok (by decide +kernel)

structure Release (ctx : PartialCtx) : Prop where
  trace : ctx.trace = false
  gas : ctx.gasCheckpoints = false
  probe : ctx.quotientProbe = false
  embedded : ctx.embeddedVk = none
  defaults : ctx.templateConstants = templateConstantsDefault

omit [DecidableEq G₂] in
theorem release (a : Accepted gi) (h : Built gi out) :
    Release (partialCtxOfVerifier out.out.model) := by
  have ht : gi.flags.trace = false := a.shape.production.1
  have hg : gi.flags.gasCheckpoints = false := a.shape.production.2
  have hs : gi.flags.separate = true := a.shape.separate
  exact ⟨(Assembly.trace h).trans ht,(Assembly.gasCheckpoints h).trans hg,
    Assembly.probe h,(Assembly.key h hs).2,Assembly.template h⟩

theorem notice_eq {r : RootCtx} (h : Release r.base) (e : Constants.Linked r.base p)
    (hs : r.abiSelectorBytes = 4) (hp : r.abiProofHeadOffset = 64)
    (hi : r.abiInstancesHeadCptr = 36) :
    verifierNoticeSection r = notice p.isSome := by
  simp only [verifierNoticeSection,h.probe,h.trace,h.gas,h.embedded,hs,hp,hi,notice,
    Bool.false_eq_true,ite_false]
  cases p with
  | none => rw [show r.base.quotientExternal = none from e]; rfl
  | some p =>
    obtain ⟨_,he⟩ := Option.isSome_iff_exists.mp e.1
    rw [he]; rfl

#assert_axioms rows [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms notice_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms abi_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms release [propext, Classical.choice, Quot.sound] native []
#assert_axioms notice_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
