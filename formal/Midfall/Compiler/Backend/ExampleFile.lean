import Midfall.Compiler.Backend.ExampleHeader
import Midfall.Compiler.Backend.ExamplePcs
import Midfall.Compiler.Backend.ExamplePoint
import Midfall.Compiler.Backend.ExampleHelpers
import Midfall.Compiler.Backend.ExampleRead
import Midfall.Compiler.Backend.ExampleWeights
import Midfall.Compiler.Backend.ExampleMain

/-!
Assemble certified scans at newline boundaries. The first function
fixes numeric provenance and all subsequent fragments have both the
normalizing and the spelling-preserving token certificates.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance fileModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance fileModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def vkStage (m : Edition) :=
  if m = .stamped then join preflightText vkLoadText else vkLoadText

def vkWords (m : Edition) : Source.Toks :=
  if m = .stamped then preflightWords ++ vkLoadWords else vkLoadWords

def lagStage (m : Edition) :=
  if m = .base then oldLagText else join newLagText gatesText

def lagWords (m : Edition) : Source.Toks :=
  if m = .base then oldLagWords else newLagWords ++ gatesWords

theorem vk_stage (m : Edition) : Segment (vkStage m) (vkWords m) := by
  unfold vkStage vkWords
  split
  · exact preflight_ok.join vkLoad_ok
  · exact vkLoad_ok

theorem lag_stage (m : Edition) : Segment (lagStage m) (lagWords m) := by
  unfold lagStage lagWords
  split
  · exact oldLag_ok
  · exact newLag_ok.join gates_ok

noncomputable def assemble (cs num : Chars) (m : Edition) : Chars :=
  let start := join (join lead.val cs) smokeText
  let main := join (join start constructorText) noticeText
  let routines := join (join (join main helpersText) accumulatorText) localsText
  let read := join (join routines (vkStage m)) transcriptText
  let numerator := join (join read (lagStage m)) num
  join (join numerator openingText) tailText

def numWords (z : Specific) : Source.Toks := body z.numerator ++ body pieces.linear

theorem body_append (a b : Source.Body) : body (a ++ b) = body a ++ body b := by
  induction a with
  | nil => simp [body]
  | cons x xs ih => simp only [List.cons_append,body,ih,List.append_assoc]

theorem assembled_words (z : Specific) (m : Edition) :
    verifier (z.verifier m) = header z.head ++ smokeWords ++ constructorWords ++ noticeWords ++
      helpersWords ++ accumulatorWords ++ localsWords ++ vkWords m ++ transcriptWords ++
      lagWords m ++ numWords z ++ openingWords ++ tailWords := by
  simp only [verifier,Specific.verifier,Specific.second,smokeWords,constructorWords,noticeWords,
    helpersWords,accumulatorWords,localsWords,vkWords,preflightWords,vkLoadWords,transcriptWords,
    lagWords,oldLagWords,newLagWords,gatesWords,numWords,openingWords,tailWords,braces,body_append,
    List.append_assoc,List.cons_append,List.nil_append]
  cases m <;> simp only [reduceCtorEq,ite_false,ite_true,body_append,List.append_assoc,
    body.eq_1,List.nil_append]

theorem certified {z : Specific} {cs num : Chars}
    (start : Entry z.head cs) (numerator : Segment num (numWords z)) (m : Edition) :
    Front z.head (assemble cs num m) (verifier (z.verifier m)) := by
  rw [assembled_words]
  have h := ((withSmoke start).join constructor_ok).join notice_ok
  have a := ((h.join helpers_ok).join accumulator_ok).join locals_ok
  have b := (a.join (vk_stage m)).join transcript_ok
  have c := (b.join (lag_stage m)).join numerator
  exact (c.join Example.opening_ok).join tail_ok

#assert_axioms certified [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
