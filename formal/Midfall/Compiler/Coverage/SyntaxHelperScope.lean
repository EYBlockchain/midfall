import Midfall.Compiler.Coverage.SyntaxSmokeScope

/-! Permanent helper declarations and the optional accumulator validator in the complete hoisted scope. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000


open GenAst

def accPart (c : Bool) : Prototypes := if c then acc else acc.dropLast

def sig (c : Bool) := base ++ accPart c

def optional : Names := ["q_program_fail","q_pow5","q_limb7","q_limb7_wide"]

def start (c : Bool) : Ctx := ⟨[],sig c,["vk"],"quotientEvaluator"::optional,false,false,false⟩

def carried : Names := "ACC_RHS_MSM_GAS" :: common

theorem helper_template (c : Bool) : seq 63 common (start c) (Helpers.code 0) = true := by
  cases c <;> decide +kernel

theorem helper_shape {n : Nat} (h : n < 2^256) :
    shape 64 (Helpers.code n) = shape 64 (Helpers.code 0) := by
  simp only [Helpers.code,shape_append]
  suffices e : shape 64 (emitScalarInv n templateConstantsDefault) =
      shape 64 (emitScalarInv 0 templateConstantsDefault) by rw [e]
  simp only [emitScalarInv,List.cons_append,List.nil_append,yfun,ylet,ylit,
    shape_cons,shape_append,shape_nil,shapeStmt,Option.map_some,reduced,lit_num h]
  all_goals rfl

theorem helpers {n : Nat} (c : Bool) (h : n < 2^256) :
    seq 63 common (start c) (Helpers.code n) = true :=
  seq_of_shape (d := 63) (helper_shape h) (helper_template c)

theorem permanent : seq 63 common (start false) emitAccumulatorHelpers = true :=
  by decide +kernel

theorem carried_template : seq 63 carried (start true) (Carry.code 0 0) = true :=
  by decide +kernel

theorem carried_shape {n p : Nat} (hn : n*32 < 2^256) (hp : p < 2^256) :
    shape 64 (Carry.code n p) = shape 64 (Carry.code 0 0) := by
  simp only [Carry.code,shape_append]
  apply congrArg
  simp only [Accumulator.validator,Accumulator.validation,Accumulator.lead,Accumulator.left,
    yfun,ylet,ylit,yop,shape_cons,shape_append,shape_nil,shapeStmt,Option.map_some,
    reduced,List.map_cons,List.map_nil,lit_num hn,lit_num hp]
  all_goals rfl

theorem validator {n p : Nat} (hn : n*32 < 2^256) (hp : p < 2^256) :
    seq 63 carried (start true) (Carry.code n p) = true :=
  seq_of_shape (d := 63) (carried_shape hn hp) carried_template

#assert_axioms helpers [propext, Classical.choice, Quot.sound] native []
#assert_axioms permanent [propext, Classical.choice, Quot.sound] native []
#assert_axioms validator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
