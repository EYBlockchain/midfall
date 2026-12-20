import Midfall.Compiler.Backend.Constants
import Midfall.Compiler.Backend.Replace

/-!
Evaluation equations for the verifier's release profile.
The pairing, accumulator and transcript templates retain their
configuration-dependent numeric offsets.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator


open Midfall.LoweringV2

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def releaseCtx (ctx : PartialCtx) : PartialCtx :=
  { ctx with
    expectedVkCodehash := some (ctx.expectedVkCodehash.getD 0)
    trace := false
    gasCheckpoints := false
    expectedHasAccumulator := false
    quotientExternal := none
    embeddedVk := none
    quotientProbe := false }

structure Simple (ctx : PartialCtx) : Prop where
  key : ctx.expectedVkCodehash.isSome = true
  trace : ctx.trace = false
  gas : ctx.gasCheckpoints = false
  acc : ctx.expectedHasAccumulator = false
  ext : ctx.quotientExternal = none
  embedded : ctx.embeddedVk = none
  probe : ctx.quotientProbe = false

instance (ctx : PartialCtx) : Decidable (Simple ctx) :=
  decidable_of_iff
    (ctx.expectedVkCodehash.isSome = true ∧ ctx.trace = false ∧ ctx.gasCheckpoints = false ∧
      ctx.expectedHasAccumulator = false ∧ ctx.quotientExternal.isNone = true ∧
      ctx.embeddedVk.isNone = true ∧ ctx.quotientProbe = false) (by
        simp only [Option.isNone_iff_eq_none]
        exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,
          h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩,
          fun h => ⟨h.key,h.trace,h.gas,h.acc,h.ext,h.embedded,h.probe⟩⟩)

theorem Simple.reduced {ctx : PartialCtx} (h : Simple ctx) : releaseCtx ctx = ctx := by
  have hk : some (ctx.expectedVkCodehash.getD 0) = ctx.expectedVkCodehash := by
    obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp h.key
    rw [hk]
    rfl
  cases ctx
  unfold releaseCtx
  congr 1
  all_goals first
    | exact h.trace.symm
    | exact h.gas.symm
    | exact h.acc.symm
    | exact h.ext.symm
    | exact h.embedded.symm
    | exact h.probe.symm


def helperChars (ctx : PartialCtx) : {cs : Chars //
    (renderAssemblyHelpers (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderAssemblyHelpers releaseCtx
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,hex_eq,literalChars]
    rfl⟩

#assert_axioms helperChars [propext, Classical.choice, Quot.sound] native []


def accChars (ctx : PartialCtx) : {cs : Chars //
    (renderAccumulatorHelpers (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderAccumulatorHelpers releaseCtx
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,decimal_chars,literalChars]
    rfl⟩

#assert_axioms accChars [propext, Classical.choice, Quot.sound] native []


def loadChars (ctx : PartialCtx) : {cs : Chars //
    (renderVkLoading (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderVkLoading releaseCtx
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,decimal_chars,hex_eq,literalChars]
    rfl⟩

#assert_axioms loadChars [propext, Classical.choice, Quot.sound] native []


def lagChars (ctx : PartialCtx) : {cs : Chars //
    (renderLagrange (releaseCtx ctx)).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderLagrange releaseCtx
    simp only [Bool.false_eq_true,ite_false,extend_append]
    simp only [extend,decimal_chars,hex_eq,toList_ite,literalChars]
    rfl⟩

#assert_axioms lagChars [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
