import Midfall.Compiler.Coverage.Vm.RuntimeSwitch

/-! A first-match dispatcher for concrete arithmetic opcodes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering Midfall.Lowering.GenAst Midfall.Lowering.Inline
open Midfall.Generator.PlanNew (pn)
open Midfall.Generator (templateConstantsDefault QuotientVmTemplateConstants)
open Midfall.LoweringV2 (Model constTableOf)
open YulSemantics (Literal)
open YulSemantics.EVM (evm)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {sh : List String} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies} {block : Source.Body}

open Midfall.Generator Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator
open Syntax.Qvm (arms native respond)

abbrev tc := templateConstantsDefault.quotientVm

set_option maxRecDepth 16384
set_option maxHeartbeats 1300000

def optional (i j : Nat) (ok : Bool) (b : Source.Body) : Option (Literal × Source.Body) :=
  if word i = word j then (if ok then some (.number j,b) else none) else none

theorem found_optional (i j : Nat) (b : Source.Body) (ok : Bool) :
    found i (if ok then [(.number j,b)] else []) = optional i j ok b :=
  find_optional ..

theorem joinFound {i : Nat} {xs ys : Cases} {u v : Option (Literal × Source.Body)}
    (h : found i xs = u) (k : found i ys = v) :
    found i (xs ++ ys) = u.or v := by rw [find_append,h,k]

theorem found_all (i : Nat) (ctx : PartialCtx) (prog : QuotientProgram) (replies : Replies) :
    found i (arms ctx prog replies) =
     ((((((((((((((((((((((((((((optional i tc.op.pushConst prog.opUsage.pushConst
      (qArmBodyPushConst ctx prog tc)).or
    (optional i tc.op.pushMemLiteral prog.opUsage.pushMemLiteral
      (qArmBodyPushMemLiteral ctx prog tc))).or
    (optional i tc.op.pushMemToken prog.opUsage.pushMemToken
      (qArmBodyPushMemToken ctx prog tc))).or
    (optional i tc.op.pushMemTokenOffset prog.opUsage.pushMemTokenOffset
      (qArmBodyPushMemTokenOffset ctx prog tc))).or
    (optional i tc.op.pushMemU16 prog.opUsage.pushMemU16
      (qArmBodyPushMemU16 ctx prog tc))).or
    (optional i tc.op.add prog.opUsage.add
      (qArmBodyAdd ctx prog tc))).or
    (optional i tc.op.mul prog.opUsage.mul
      (qArmBodyMul ctx prog tc))).or
    (optional i tc.op.neg prog.opUsage.neg
      (qArmBodyNeg ctx prog tc))).or
    (optional i tc.op.pow5 prog.opUsage.pow5
      (qArmBodyPow5 ctx prog tc))).or
    (optional i tc.op.pushConstU8 prog.opUsage.pushConstU8
      (qArmBodyPushConstU8 ctx prog tc))).or
    (optional i tc.op.addConstU8 prog.opUsage.addConstU8
      (qArmBodyAddConstU8 ctx prog tc))).or
    (optional i tc.op.mulConstU8 prog.opUsage.mulConstU8
      (qArmBodyMulConstU8 ctx prog tc))).or
    (optional i tc.op.addConst prog.opUsage.addConst
      (qArmBodyAddConst ctx prog tc))).or
    (optional i tc.op.mulConst prog.opUsage.mulConst
      (qArmBodyMulConst ctx prog tc))).or
    (optional i tc.op.addMemU16 prog.opUsage.addMemU16
      (qArmBodyAddMemU16 ctx prog tc))).or
    (optional i tc.op.mulMemU16 prog.opUsage.mulMemU16
      (qArmBodyMulMemU16 ctx prog tc))).or
    (optional i tc.op.addMulMemMemConstU8 prog.opUsage.addMulMemMemConstU8
      (qArmBodyAddMulMemMemConstU8 ctx prog tc))).or
    (optional i tc.op.addMulConstU8MemU16 prog.opUsage.addMulConstU8MemU16
      (qArmBodyAddMulConstU8MemU16 ctx prog tc))).or
    (optional i tc.op.addMulMemMem prog.opUsage.addMulMemMem
      (qArmBodyAddMulMemMem ctx prog tc))).or
    (optional i tc.op.runAddMulMemMemConstU8 prog.opUsage.runAddMulMemMemConstU8
      (qArmBodyRunAddMulMemMemConstU8 ctx prog tc))).or
    (optional i tc.op.runAddMulConstU8MemU16 prog.opUsage.runAddMulConstU8MemU16
      (qArmBodyRunAddMulConstU8MemU16 ctx prog tc))).or
    (optional i tc.op.affineSum prog.opUsage.affineSum
      (qArmBodyAffineSum ctx prog tc))).or
    (optional i tc.op.lin7 prog.opUsage.lin7
      (qArmBodyLin7 ctx prog tc))).or
    (optional i tc.op.bilin7Row prog.opUsage.bilin7Row
      (qArmBodyBilin7Row ctx prog tc))).or
    (optional i tc.op.bilin7Pairwise prog.opUsage.bilin7Pairwise
      (qArmBodyBilin7Pairwise ctx prog tc))).or
    (optional i tc.op.modarith7 prog.opUsage.modarith7
      (qArmBodyModarith7 ctx prog tc)))).or
    ((optional i tc.op.nativePermutation (prog.opUsage.nativePermutation && replies.permutation.length > 0)
      (respond prog replies.permutation)).or
    (optional i tc.op.nativeLookup (prog.opUsage.nativeLookup && replies.lookup.length > 0)
      (respond prog replies.lookup)))).or
    ((optional i tc.op.foldMain prog.opUsage.foldMain
      (qArmBodyFoldMain ctx prog tc)).or
    (optional i tc.op.foldSelector prog.opUsage.foldSelector
      (qArmBodyFoldSelector ctx prog tc))) := by
  exact joinFound (joinFound
      (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (joinFound (found_optional i tc.op.pushConst (qArmBodyPushConst ctx prog tc) prog.opUsage.pushConst)
      (found_optional i tc.op.pushMemLiteral (qArmBodyPushMemLiteral ctx prog tc) prog.opUsage.pushMemLiteral))
      (found_optional i tc.op.pushMemToken (qArmBodyPushMemToken ctx prog tc) prog.opUsage.pushMemToken))
      (found_optional i tc.op.pushMemTokenOffset (qArmBodyPushMemTokenOffset ctx prog tc) prog.opUsage.pushMemTokenOffset))
      (found_optional i tc.op.pushMemU16 (qArmBodyPushMemU16 ctx prog tc) prog.opUsage.pushMemU16))
      (found_optional i tc.op.add (qArmBodyAdd ctx prog tc) prog.opUsage.add))
      (found_optional i tc.op.mul (qArmBodyMul ctx prog tc) prog.opUsage.mul))
      (found_optional i tc.op.neg (qArmBodyNeg ctx prog tc) prog.opUsage.neg))
      (found_optional i tc.op.pow5 (qArmBodyPow5 ctx prog tc) prog.opUsage.pow5))
      (found_optional i tc.op.pushConstU8 (qArmBodyPushConstU8 ctx prog tc) prog.opUsage.pushConstU8))
      (found_optional i tc.op.addConstU8 (qArmBodyAddConstU8 ctx prog tc) prog.opUsage.addConstU8))
      (found_optional i tc.op.mulConstU8 (qArmBodyMulConstU8 ctx prog tc) prog.opUsage.mulConstU8))
      (found_optional i tc.op.addConst (qArmBodyAddConst ctx prog tc) prog.opUsage.addConst))
      (found_optional i tc.op.mulConst (qArmBodyMulConst ctx prog tc) prog.opUsage.mulConst))
      (found_optional i tc.op.addMemU16 (qArmBodyAddMemU16 ctx prog tc) prog.opUsage.addMemU16))
      (found_optional i tc.op.mulMemU16 (qArmBodyMulMemU16 ctx prog tc) prog.opUsage.mulMemU16))
      (found_optional i tc.op.addMulMemMemConstU8 (qArmBodyAddMulMemMemConstU8 ctx prog tc) prog.opUsage.addMulMemMemConstU8))
      (found_optional i tc.op.addMulConstU8MemU16 (qArmBodyAddMulConstU8MemU16 ctx prog tc) prog.opUsage.addMulConstU8MemU16))
      (found_optional i tc.op.addMulMemMem (qArmBodyAddMulMemMem ctx prog tc) prog.opUsage.addMulMemMem))
      (found_optional i tc.op.runAddMulMemMemConstU8 (qArmBodyRunAddMulMemMemConstU8 ctx prog tc) prog.opUsage.runAddMulMemMemConstU8))
      (found_optional i tc.op.runAddMulConstU8MemU16 (qArmBodyRunAddMulConstU8MemU16 ctx prog tc) prog.opUsage.runAddMulConstU8MemU16))
      (found_optional i tc.op.affineSum (qArmBodyAffineSum ctx prog tc) prog.opUsage.affineSum))
      (found_optional i tc.op.lin7 (qArmBodyLin7 ctx prog tc) prog.opUsage.lin7))
      (found_optional i tc.op.bilin7Row (qArmBodyBilin7Row ctx prog tc) prog.opUsage.bilin7Row))
      (found_optional i tc.op.bilin7Pairwise (qArmBodyBilin7Pairwise ctx prog tc) prog.opUsage.bilin7Pairwise))
      (found_optional i tc.op.modarith7 (qArmBodyModarith7 ctx prog tc) prog.opUsage.modarith7))
      (joinFound (found_optional i tc.op.nativePermutation (respond prog replies.permutation) (prog.opUsage.nativePermutation && replies.permutation.length > 0))
      (found_optional i tc.op.nativeLookup (respond prog replies.lookup) (prog.opUsage.nativeLookup && replies.lookup.length > 0))))
      (joinFound (found_optional i tc.op.foldMain (qArmBodyFoldMain ctx prog tc) prog.opUsage.foldMain)
      (found_optional i tc.op.foldSelector (qArmBodyFoldSelector ctx prog tc) prog.opUsage.foldSelector))

#assert_axioms found_optional [propext, Classical.choice, Quot.sound] native []
#assert_axioms joinFound [propext, Classical.choice, Quot.sound] native []
#assert_axioms found_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

