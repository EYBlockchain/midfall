import Midfall.Compiler.Coverage.SyntaxPatchWindow
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Backend.Replace

/-! Lex both the original and repaired Lagrange fragments at symbolic size and domain parameters. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Patch
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Backend.Text (Prefix matchHead replaceLoop replaceChars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {ds new xs ys rest tail : Chars} {n k m : Nat}


variable {ctx : PartialCtx} {z : Bool} {pv : PlanView}

def update (k n m : Nat) := Weights.patch
    (Weights.window (Weights.nodeCount n m) (emitLagrangeAt k n m))

structure Fits (k n m : Nat) : Prop where
  kBound : k < 2^256
  nBound : n < 2^128
  mBound : m < 2^128

theorem Fits.windows (h : Fits k n m) :
    (n+m)*32 < 2^256 ∧ Weights.nodeCount n m *32 < 2^256 ∧
    m * 32 < 2^256 ∧ n * 32 < 2^256 := by
  obtain ⟨_,a,b⟩ := h
  unfold Weights.nodeCount
  omega

theorem raw_piece (h : Fits k n m) :
    Piece ((surface false).val.render k n m (n+m)) (body (emitLagrangeAt k n m)) := by
  obtain ⟨a,_,b,e⟩ := h.windows
  have w := h.kBound
  simp only [Form.render] <;> lexical_runs
  all_goals assumption

theorem final_piece (h : Fits k n m) :
    Piece ((patched false).render k n m (Weights.nodeCount n m)) (body (update k n m)) := by
  obtain ⟨_,a,b,e⟩ := h.windows
  have w := h.kBound
  simp only [Form.render] <;> lexical_runs
  all_goals assumption

theorem original (h : Envelope.Release ctx) (hf : Fits pv.k pv.numInstances pv.numNegLagranges)
    (hk : ctx.k = pv.k) (hn : ctx.numInstances = pv.numInstances)
    (hm : ctx.numNegLagranges = pv.numNegLagranges) :
    Piece (unbumped ctx.numInstances (renderLagrange ctx)).toList (body (emitLagrange pv)) := by
  rw [normalized h,hk,hn,hm]
  exact raw_piece hf

theorem final (h : Envelope.Release ctx) (hf : Fits pv.k pv.numInstances pv.numNegLagranges)
    (hk : ctx.k = pv.k) (hn : ctx.numInstances = pv.numInstances)
    (hm : ctx.numNegLagranges = pv.numNegLagranges) :
    Piece (Weights.repairFor ctx.numInstances ctx.numNegLagranges (renderLagrange ctx)).toList
      (body (Weights.emit pv)) := by
  rw [repairFor h,hk,hn,hm]
  exact final_piece hf

#assert_axioms original [propext, Classical.choice, Quot.sound] native []
#assert_axioms final [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Patch
