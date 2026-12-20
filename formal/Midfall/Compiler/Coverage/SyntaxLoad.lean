import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxFence

/-! The loaded key, ABI and optional carried-point guards use nine layout-dependent numerals. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Load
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


def runs (c : Bool) : {d : Chars × Chars × Chars × Chars × Chars × Chars × Chars × Chars × Chars × Chars // ∀ {ctx : PartialCtx}, Envelope.Release ctx →
    ctx.expectedHasAccumulator = c → (renderVkLoading ctx).toList = d.1 ++ (Nat.toDigits 10 (ctx.numInstances) ++
      (d.2.1 ++ (Nat.toDigits 10 (ctx.k) ++
      (d.2.2.1 ++ (Nat.toDigits 10 (ctx.expectedHasAccumulatorWord) ++
      (d.2.2.2.1 ++ (Nat.toDigits 10 (ctx.expectedAccOffset) ++
      (d.2.2.2.2.1 ++ (Nat.toDigits 10 (ctx.expectedNumAccLimbs) ++
      (d.2.2.2.2.2.1 ++ (Nat.toDigits 10 (ctx.expectedNumAccLimbBits) ++
      (d.2.2.2.2.2.2.1 ++ (Text.hex (ctx.proofLen) ++
      (d.2.2.2.2.2.2.2.1 ++ (Nat.toDigits 10 (ctx.numInstances) ++
      (d.2.2.2.2.2.2.2.2.1 ++ (Text.hex (ctx.numInstances * 32) ++
      (d.2.2.2.2.2.2.2.2.2))))))))))))))))))} := by
  cases c <;> refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,by
    intro ctx h ha
    rewrite [Text.extend_empty]
    delta renderVkLoading
    simp only [h.gas,h.embedded,ha,Bool.false_eq_true,ite_true,ite_false,Text.extend_append]
    simp only [Text.extend,Text.hex_eq,Text.decimal_chars,Text.literalChars]
    fill_runs⟩

def f0 (c : Bool) := (runs c).val.1.drop 1
def f1 (c : Bool) := (runs c).val.2.1
def f2 (c : Bool) := (runs c).val.2.2.1
def f3 (c : Bool) := (runs c).val.2.2.2.1
def f4 (c : Bool) := (runs c).val.2.2.2.2.1
def f5 (c : Bool) := (runs c).val.2.2.2.2.2.1
def f6 (c : Bool) := (runs c).val.2.2.2.2.2.2.1
def f7 (c : Bool) := (runs c).val.2.2.2.2.2.2.2.1
def f8 (c : Bool) := (runs c).val.2.2.2.2.2.2.2.2.1
def f9 (c : Bool) := (runs c).val.2.2.2.2.2.2.2.2.2

theorem front (c : Bool) : (runs c).val.1 = '\n' :: (f0 c) := by cases c <;> kernel_rfl
theorem t0 (c : Bool) : Piece (f0 c) (projected (f0 c)) := closed (by cases c <;> decide +kernel)
theorem t1 (c : Bool) : Fenced (f1 c) (projected (f1 c)) := fence (by cases c <;> decide +kernel)
theorem t2 (c : Bool) : Fenced (f2 c) (projected (f2 c)) := fence (by cases c <;> decide +kernel)
theorem t3 (c : Bool) : Fenced (f3 c) (projected (f3 c)) := fence (by cases c <;> decide +kernel)
theorem t4 (c : Bool) : Fenced (f4 c) (projected (f4 c)) := fence (by cases c <;> decide +kernel)
theorem t5 (c : Bool) : Fenced (f5 c) (projected (f5 c)) := fence (by cases c <;> decide +kernel)
theorem t6 (c : Bool) : Fenced (f6 c) (projected (f6 c)) := fence (by cases c <;> decide +kernel)
theorem t7 (c : Bool) : Fenced (f7 c) (projected (f7 c)) := fence (by cases c <;> decide +kernel)
theorem t8 (c : Bool) : Fenced (f8 c) (projected (f8 c)) := fence (by cases c <;> decide +kernel)
theorem t9 (c : Bool) : Fenced (f9 c) (projected (f9 c)) := fence (by cases c <;> decide +kernel)

theorem step (c : Bool) (n k has off limbs bits len : Nat) :
    body (emitVkLoadingArms c n k has off limbs bits len) =
      projected (f0 c) ++ toString (n) ::
      (projected (f1 c) ++ toString (k) ::
      (projected (f2 c) ++ toString (has) ::
      (projected (f3 c) ++ toString (off) ::
      (projected (f4 c) ++ toString (limbs) ::
      (projected (f5 c) ++ toString (bits) ::
      (projected (f6 c) ++ toString (len) ::
      (projected (f7 c) ++ toString (n) ::
      (projected (f8 c) ++ toString (n*32) ::
      (projected (f9 c)))))))))) := by cases c <;> kernel_rfl

structure Fits (ctx : PartialCtx) : Prop where
  n : ctx.numInstances < 2^256
  k : ctx.k < 2^256
  has : ctx.expectedHasAccumulatorWord < 2^256
  off : ctx.expectedAccOffset < 2^256
  limbs : ctx.expectedNumAccLimbs < 2^256
  bits : ctx.expectedNumAccLimbBits < 2^256
  len : ctx.proofLen < 2^256
  bytes : ctx.numInstances * 32 < 2^256

def code (ctx : PartialCtx) (c : Bool) :=
  emitVkLoadingArms c ctx.numInstances ctx.k ctx.expectedHasAccumulatorWord ctx.expectedAccOffset
    ctx.expectedNumAccLimbs ctx.expectedNumAccLimbBits ctx.proofLen

theorem emitted (r : Envelope.Release ctx) (h : Fits ctx) :
    ∃ cs, (renderVkLoading ctx).toList = '\n' :: cs ∧
      Piece cs (body (code ctx ctx.expectedHasAccumulator)) := by
  let c := ctx.expectedHasAccumulator
  rw [(runs c).property r rfl,front,List.cons_append,code,step]
  exact ⟨_,rfl,(t0 c).append (((t1 c).more (((t2 c).more (((t3 c).more (((t4 c).more (((t5 c).more (((t6 c).more (((t7 c).more (((t8 c).more ((t9 c).hex h.bytes)).dec h.n)).hex h.len)).dec h.bits)).dec h.limbs)).dec h.off)).dec h.has)).dec h.k)).dec h.n)⟩

#assert_axioms runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms step [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Load
