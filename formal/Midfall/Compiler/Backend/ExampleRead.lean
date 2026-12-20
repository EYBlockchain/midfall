import Midfall.Compiler.Backend.Templates
import Midfall.Compiler.Backend.ExampleSmoke

/-!
Lexical validation of the VK loading and transcript templates.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance readModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance readModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def vkLoadText : Chars := (Text.loadChars qCtx).val.drop 1

def vkLoadWords : Source.Toks := body pieces.load

private theorem vkLoad_0 : Local.verified vkLoadText
    vkLoadWords = true := by decide +kernel

theorem vkLoad_ok : Segment vkLoadText vkLoadWords := by
  exact Local.verified_ok vkLoad_0

#assert_axioms vkLoad_ok [propext, Classical.choice, Quot.sound] native []

theorem vk_newline : (Text.loadChars qCtx).val = '\n' :: vkLoadText := by
  have h : (Text.loadChars qCtx).val.head? = some '\n' := by decide +kernel
  unfold vkLoadText
  cases e : (Text.loadChars qCtx).val with
  | nil => rw [e] at h; contradiction
  | cons c cs =>
    rw [e,List.head?_cons] at h
    cases h
    rfl

def transcriptText : Chars := light ++ (Text.transcriptChars qCtx).val

def transcriptWords : Source.Toks := body pieces.transcript

private theorem transcript_0 : Local.verified (transcriptText.take 5096)
    (transcriptWords.take 164) = true := by decide +kernel

private theorem transcript_1 : Local.verified ((transcriptText.drop 5097).take 5088)
    ((transcriptWords.drop 164).take 267) = true := by decide +kernel

private theorem transcript_2 : Local.verified ((transcriptText.drop 5097).drop 5089)
    ((transcriptWords.drop 164).drop 267) = true := by decide +kernel

theorem transcript_ok : Segment transcriptText transcriptWords := by
  refine cut 5096 164 (by decide +kernel) (Local.verified_ok transcript_0) ?_
  refine cut 5088 267 (by decide +kernel) (Local.verified_ok transcript_1) ?_
  exact Local.verified_ok transcript_2

#assert_axioms transcript_ok [propext, Classical.choice, Quot.sound] native []
end Example
end Midfall.CheckedGenerator.Backend
