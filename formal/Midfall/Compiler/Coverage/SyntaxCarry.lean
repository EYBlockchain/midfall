import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxFence

/-! The five accumulator helpers and the optional carried-pair validator. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Carry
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


structure Tail (ctx : PartialCtx) : Prop where
  base : Envelope.Release ctx
  active : ctx.expectedHasAccumulator = true
  bits : ctx.expectedNumAccLimbBits = 56
  limbs : ctx.expectedNumAccLimbs = 7
  scalars : ctx.expectedAccHasCarriedScalars = true
  fixed : ctx.accFixedBases = []

def empty : {xs : Chars // ∀ {ctx : PartialCtx}, Envelope.Release ctx →
    ctx.expectedHasAccumulator = false →
    (renderAccumulatorHelpers ctx).toList = xs} :=
  ⟨_,by
    intro ctx h e
    rewrite [Text.extend_empty]
    delta renderAccumulatorHelpers
    simp only [h.defaults,e,Bool.false_eq_true,ite_false,Text.extend_append]
    simp only [Text.extend,Text.decimal_chars,Text.literalChars]
    rfl⟩

theorem no_tail {ctx : PartialCtx} (h : Envelope.Release ctx)
    (e : ctx.expectedHasAccumulator = false) :
    Lex.Segment (light ++ (renderAccumulatorHelpers ctx).toList) (body emitAccumulatorHelpers) := by
  rw [empty.property h e]
  exact Lex.Local.verified_ok (by decide +kernel)

def runs : {d : Chars × Chars × Chars // ∀ {ctx : PartialCtx}, Tail ctx →
    (renderAccumulatorHelpers ctx).toList = d.1 ++ (Text.hex (ctx.expectedAccOffset*32) ++
      (d.2.1 ++ (Text.hex ctx.accMsmScratch ++ d.2.2)))} := by
  refine ⟨⟨?_,?_,?_⟩,by
    intro ctx h
    rewrite [Text.extend_empty]
    delta renderAccumulatorHelpers
    simp only [h.active,h.base.defaults,h.bits,h.limbs,h.scalars,h.fixed,List.length_nil,
      beq_self_eq_true,lt_self_iff_false,ite_false,ite_true,Text.extend_append]
    simp only [Text.extend,Text.hex_eq,Text.decimal_chars,Text.literalChars]
    fill_runs⟩

def first := light ++ runs.val.1
def middle := runs.val.2.1
def last := runs.val.2.2
def code (n p : Nat) := emitAccumulatorHelpers ++ [Accumulator.validator p n Accumulator.names]


theorem shape (n p : Nat) :
    body (code n p) = projected first ++ toString (n*32) ::
      (projected middle ++ toString p :: projected last) := by kernel_rfl

theorem one : Piece first (projected first) := closed (by decide +kernel)
theorem two : Fenced middle (projected middle) := fence (by decide +kernel)
theorem three : Fenced last (projected last) := fence (by decide +kernel)

theorem carried (h : Tail ctx) (n : ctx.expectedAccOffset*32 < 2^256)
    (p : ctx.accMsmScratch < 2^256) :
    Lex.Segment (light ++ (renderAccumulatorHelpers ctx).toList)
      (body (code ctx.expectedAccOffset ctx.accMsmScratch)) := by
  rw [shape,runs.property h,←List.append_assoc]
  exact (one.append ((two.more (three.hex p)).hex n)).segment

#assert_axioms empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms carried [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Carry
