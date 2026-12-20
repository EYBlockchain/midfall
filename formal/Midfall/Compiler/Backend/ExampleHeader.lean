import Midfall.Compiler.Backend.Outputs
import Midfall.Compiler.Backend.Cuts

/-!
The lexical header includes all declarations and the exact BUILD_ID.
It is unchanged by insertion of the proof-domain and G1 checks.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance hdrModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance hdrModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex

set_option maxRecDepth 32768
set_option maxHeartbeats 1300000

def declared (o : CertOut) : Chars := Text.constants (exactCtx o.out.model)

def decls (o : CertOut) : Chars := (declared o).drop 1

private theorem constants_text {o : CertOut} (h : Seals o)
    (he : (exactCtx o.out.model).quotientExternal = none)
    (ha : (exactCtx o.out.model).expectedHasAccumulator = false)
    (hl : (declared o).head? = some '\n') :
    (partsOf o.out.model).constants.toList = '\n' :: decls o := by
  have hk : (exactCtx o.out.model).expectedVkCodehash.isSome = true := rfl
  have ctx : exactCtx o.out.model = partialCtxOfVerifier o.out.model := by
    have hk : (partialCtxOfVerifier o.out.model).expectedVkCodehash = some keyHash := h.key
    have hi : (partialCtxOfVerifier o.out.model).buildId = buildId := h.id
    rw [exactCtx, ← hk, ← hi]
  change (renderConstants (partialCtxOfVerifier o.out.model)).toList = _
  rw [←ctx,Text.constants_eq _ hk he ha]
  change declared o = '\n' :: (declared o).drop 1
  cases he : declared o with
  | nil => rw [he] at hl; contradiction
  | cons c cs =>
    rw [he,List.head?_cons] at hl
    cases hl
    rfl

theorem q_constants :
    (partsOf qOutput.out.model).constants.toList = '\n' :: decls qOutput := by
  apply constants_text (qSeals qOutput_gen)
  · exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · decide +kernel
  · decide +kernel

private theorem q_before1 : Lex.test Before (((decls qOutput).take 9606).take 4794)
    (((constantWords vm.head).take 512).take 344) = true := by decide +kernel

private theorem q_before2 : Lex.test Before (((decls qOutput).take 9606).drop 4795)
    (((constantWords vm.head).take 512).drop 344) = true := by decide +kernel

private theorem q_last : Lex.test (Last vm.head) ((decls qOutput).drop 9607)
    ((constantWords vm.head).drop 512) = true := by decide +kernel

theorem q_entry : Entry vm.head (decls qOutput) := by
  refine entry 9606 512 (by decide +kernel) ?_ (rich q_last)
  exact earlyCut 4794 344 (by decide +kernel) (rich q_before1) (rich q_before2)

#assert_axioms q_entry [propext, Classical.choice, Quot.sound] native []


theorem d_constants :
    (partsOf dOutput.result.out.model).constants.toList = '\n' :: decls dOutput.result := by
  apply constants_text (dSeals dOutput_gen)
  · exact Option.isNone_iff_eq_none.mp (by decide +kernel)
  · decide +kernel
  · decide +kernel

private theorem d_before1 : Lex.test Before (((decls dOutput.result).take 9606).take 4794)
    (((constantWords direct.head).take 512).take 344) = true := by decide +kernel

private theorem d_before2 : Lex.test Before (((decls dOutput.result).take 9606).drop 4795)
    (((constantWords direct.head).take 512).drop 344) = true := by decide +kernel

private theorem d_last : Lex.test (Last direct.head) ((decls dOutput.result).drop 9607)
    ((constantWords direct.head).drop 512) = true := by decide +kernel

theorem d_entry : Entry direct.head (decls dOutput.result) := by
  refine entry 9606 512 (by decide +kernel) ?_ (rich d_last)
  exact earlyCut 4794 344 (by decide +kernel) (rich d_before1) (rich d_before2)

#assert_axioms d_entry [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
