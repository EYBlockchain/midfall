import Midfall.Compiler.Backend.ExamplePins

/-!
Lifting the component equalities through the three generator stages.
The key bytes, exact parsed program, declaration pins and both assembly
blocks all participate in the original checks.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance alignedModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance alignedModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 125000


structure Aligned (a : Artifact) (z : Specific) : Prop where
  key : Source.Key.check (sources a.output).2 a.output.out.plan.vk = true
  emitted : Emitted a.output
  parsed : ∀ m, Source.verifier (sourceFile a.output m) = some (z.verifier m) ∧
    Scope.verifierCheck (sourceFile a.output m) = true
  pins : ∀ m, Source.pins a.output (z.verifier m)
  numerator : z.numerator = Solidity.numerator a

variable {z : Specific} {a : Artifact} {b : Bundle}

theorem Aligned.original (h : Aligned a z) :
    z.second .base = Solidity.target input a := by
  rewrite [target_eq input a]
  have e := h.emitted
  simp only [Specific.second,Direct.before,viewOf,remainder,e.helpers,e.load,e.transcript,e.old,
    e.linear,e.pcs,e.pairing,e.trace,h.numerator,reduceCtorEq,ite_false,ite_true,List.append_assoc,
    List.nil_append]

theorem Aligned.guarded (h : Aligned b.base z) (hg : b.pieces.guards = []) :
    z.second .guarded = b.main input := by
  have e := h.emitted
  simp only [Specific.second,Bundle.main,Weights.before,viewOf,remainder,e.helpers,e.load,e.transcript,
    e.repaired,e.linear,e.pcs,e.pairing,e.trace,h.numerator,guard_empty,Direct.Structured.guardBody,
    hg,List.map_nil,reduceCtorEq,ite_false,List.append_assoc,List.nil_append]

theorem Aligned.stamped (h : Aligned b.base z) (hg : b.pieces.guards = []) :
    z.second .stamped = b.stampedMain input := by
  have e := h.emitted
  simp only [Specific.second,Bundle.stampedMain,routines,viewOf,remainder,e.helpers,e.load,e.transcript,
    e.repaired,e.linear,e.pcs,e.pairing,e.trace,e.point,h.numerator,guard_empty,Direct.Structured.guardBody,
    hg,List.map_nil,reduceCtorEq,ite_false,ite_true,List.append_assoc]

private theorem compare_generated {o : CertOut} {v : Source.Verifier} {t : Source.Body}
    (hp : Source.pins o v) (hf : v.first = abiGuardBlock o.out.model) (hs : v.second = t) :
    Source.compare o t v = true := by
  rw [Source.compare,decide_eq_true hp,hf,hs,Lex.eq_body,Lex.eq_body]
  rfl

theorem Aligned.compare {m : Edition} {t : Source.Body} (h : Aligned a z) (ht : z.second m = t) :
    Source.compare a.output t (z.verifier m) = true :=
  compare_generated (h.pins m) h.emitted.first ht

theorem Aligned.check (h : Aligned a z) :
    Source.check a.output (Solidity.target input a) = true := by
  have hp := (h.parsed .base).1
  rw [source_base] at hp
  simp only [Source.check,h.key,hp,Bool.true_and]
  exact h.compare h.original

private theorem agree_of {src : Bytes} {v : Source.Verifier}
    (hp : Source.verifier src = some v)
    (hc : Source.compare b.base.output (b.main input) v = true) :
    b.agrees input src = true := by
  simp only [Bundle.agrees,hp,hc]

theorem Aligned.agrees (h : Aligned b.base z) (hg : b.pieces.guards = []) :
    b.agrees input b.files.1 = true :=
  agree_of ((congrArg Source.verifier (source_guarded (b := b) hg)).trans (h.parsed .guarded).1)
    (h.compare (h.guarded (b := b) hg))

#assert_axioms Aligned.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Aligned.agrees [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
