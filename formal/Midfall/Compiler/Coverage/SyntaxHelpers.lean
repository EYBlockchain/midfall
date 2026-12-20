import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxFence

/-! The fixed helper region has one layout-dependent literal in scalar_inv. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Helpers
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


open Envelope (light)
open GenAst


def runs : {xs : Chars × Chars // ∀ {ctx : PartialCtx}, Envelope.Release ctx →
    ctx.finalPairingScratchMptr = 4672 →
    (renderAssemblyHelpers ctx).toList =
      xs.1 ++ (Text.hex ctx.scalarInvScratchMptr ++ xs.2)} := by
  refine ⟨⟨?_,?_⟩,by
    intro ctx h he
    rewrite [Text.extend_empty]
    delta renderAssemblyHelpers
    simp only [h.trace,Bool.false_eq_true,ite_false,Text.extend_append]
    simp only [Text.extend,Text.hex_eq,Text.literalChars,h.defaults,he]
    fill_runs⟩

def first := light ++ runs.val.1
def last := runs.val.2

def code (n : Nat) : Body :=
  emitFail ++ emitScalarInv n templateConstantsDefault ++ emitTranscriptHelpers ++ emitBatchInvertAt ++
  emitEcPairing 4672 templateConstantsDefault.eip2537.pairingAddress
    templateConstantsDefault.pairingTwoPairBytes templateConstantsDefault.wordBytes


theorem cut (n : Nat) :
    body (code n) = projected first ++ toString n :: projected last := by kernel_rfl

theorem beginning : Piece first (projected first) := closed (by decide +kernel)
theorem rest : Fenced last (projected last) := fence (by decide +kernel)

theorem helper (h : Envelope.Release ctx) (hp : ctx.finalPairingScratchMptr = 4672)
    (n : ctx.scalarInvScratchMptr < 2^256) :
    Piece (light ++ (renderAssemblyHelpers ctx).toList) (body (code ctx.scalarInvScratchMptr)) := by
  rw [cut,runs.property h hp,←List.append_assoc]
  exact beginning.append (rest.hex n)

theorem emitted {pv : PlanView} (h : Envelope.Release ctx)
    (hp : ctx.finalPairingScratchMptr = 4672)
    (hv : pv.memory.finalPairingScratchMptr = 4672)
    (hx : ctx.scalarInvScratchMptr = pv.memory.scalarInvScratchMptr)
    (n : ctx.scalarInvScratchMptr < 2^256) :
    Lex.Segment (light ++ (renderAssemblyHelpers ctx).toList) (body (emitHelpers pv)) := by
  have e : emitHelpers pv = code ctx.scalarInvScratchMptr := by
    rw [emitHelpers,emitEcPairingAt,pairingScratchOf,hv,hx]
    rfl
  rw [e]
  exact (helper h hp n).segment

#assert_axioms runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut [propext, Classical.choice, Quot.sound] native []
#assert_axioms beginning [propext, Classical.choice, Quot.sound] native []
#assert_axioms rest [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Helpers
