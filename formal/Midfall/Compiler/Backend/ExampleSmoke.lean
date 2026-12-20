import Midfall.Compiler.Backend.Outputs
import Midfall.Compiler.Backend.Cuts
import Midfall.Compiler.Backend.Smoke

/-!
Smoke-check text is shared by both quotient modes and all later
insertion passes. Its first function closes the numeric header.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance smokeModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance smokeModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000

def light : Chars := ['\n',' ',' ',' ',' ']

def qCtx := partialCtxOfVerifier qOutput.out.model
def dCtx := partialCtxOfVerifier dOutput.result.out.model

def smokeText : Chars := light ++ (Text.smokeChars qCtx).val

def smokeWords : Source.Toks :=
  Source.probeOpen ++ braces (body pieces.probe) ++ ["}"]

theorem q_smoke :
    light ++ (partsOf qOutput.out.model).precompileSmoke.toList = smokeText :=
  congrArg (light ++ ·) (Text.smokeChars qCtx).property

open Lean Meta Elab Tactic in
private theorem smoke_equal : (Text.smokeChars dCtx).val = (Text.smokeChars qCtx).val := by
  run_tac do
    let g ← getMainGoal
    let some (_,_,rhs) := (← g.getType).eq? | throwError "equality expected"
    g.assign (← mkEqRefl rhs)

theorem d_smoke :
    light ++ (partsOf dOutput.result.out.model).precompileSmoke.toList = smokeText :=
  congrArg (light ++ ·) ((Text.smokeChars dCtx).property.trans smoke_equal)


private theorem first_fn :
    Lex.test First (smokeText.take 5036) (smokeWords.take 372) = true := by
  decide +kernel

private theorem center_fn : Local.verified ((smokeText.drop 5037).take 5034)
    ((smokeWords.drop 372).take 442) = true := by decide +kernel

private theorem last_fn : Local.verified ((smokeText.drop 5037).drop 5035)
    ((smokeWords.drop 372).drop 442) = true := by decide +kernel

theorem withSmoke {hd : Source.Header} {cs : Chars} (h : Entry hd cs) :
    Front hd (join (join lead.val cs) smokeText) (header hd ++ smokeWords) := by
  refine h.smoke 5036 372 (by decide +kernel) (rich first_fn) ?_
  exact cut 5034 442 (by decide +kernel) (Local.verified_ok center_fn) (Local.verified_ok last_fn)

#assert_axioms d_smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms withSmoke [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
