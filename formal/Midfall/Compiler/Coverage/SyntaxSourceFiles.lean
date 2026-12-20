import Midfall.Compiler.Coverage.SyntaxSourceBody
import Midfall.Compiler.Coverage.SyntaxKey

/-! Check the generated file bytes, including the unstamped Solidity.compile input. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Envelope
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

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

open Direct.Structured (Output guardBody guardText)
open Typing (preflight protect lag helpersAt startup verifierTail)
variable {pv : PlanView} {q : Body} {o : Output} {repaired : Bool} {qs : String}

open Typing (Supply common carried Numerator)
open Solidity (viewOf)
open YulSemantics (Stmt)
variable {cs : Table}

open Solidity (Bundle)
variable {B : Bundle} {v : Variant} {d : Direct.Build} {b : Body}

def standardOf (ar : Artifact) := standard (partialCtxOfVerifier ar.output.out.model)

def quotientFile (ar : Artifact) : Variant → String
  | .optimized d b => standard (replaceDirect (partialCtxOfVerifier ar.output.out.model) d b)
  | _ => standardOf ar

def loaded (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) (v : Variant) : Verifier :=
  result gi B.base B.pieces true (v.raw B)

def CheckedText (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) (v : Variant) :=
  FieldsOK gi B.base B.pieces true (quotientFile B.base v) (v.raw B)


omit [DecidableEq G₂] in
theorem plain_file (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) (o : Output) :
    (sources ar.output).1 = bytes gi ar o false (standardOf ar) := rfl

omit [DecidableEq G₂] in
theorem variant_file (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) (v : Variant) :
    (v.files gi B).verifier = bytes gi B.base B.pieces true (quotientFile B.base v) := by
  cases v <;> rfl

omit [DecidableEq G₂] in
theorem variant_key (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) (v : Variant) :
    (v.files gi B).key = (sources B.base.output).2 := by cases v <;> rfl

omit [DecidableEq G₂] in
theorem current (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) :
    Solidity.target gi ar =
      Direct.before (viewOf gi ar) ++ Solidity.numerator ar ++ Direct.after (viewOf gi ar) := by
  cases ar <;> rfl

variable (h : FilePlan gi ar z cfg)
include h

omit [DecidableEq G₂] in
theorem FilePlan.fields (hp : Printed (partialCtxOfVerifier ar.output.out.model)
      (header gi ar).constants gi.flags.expectedQuotient q)
    (hv : repaired = true → PointCheck.Shape (viewOf gi ar))
    (hg : repaired = true → Print.Guards o) :
    FieldsOK gi ar o repaired (standardOf ar) q :=
  ⟨hp.privateFields,hv,hg,hp.text.image h.values.base rfl h.windows.kBound,hp.scope⟩

omit [DecidableEq G₂] in
theorem FilePlan.direct_opt
    (he : ar.output.out.model.quotientExternal = none)
    (hd : ar.output.out.model.quotientDirect = some d.render)
    (hs : Typing.OptimizedScope d b)
    (hv : PointCheck.Shape (viewOf gi ar)) (hg : Print.Guards o) :
    FieldsOK gi ar o true (quotientFile ar (.optimized d b)) (Optimized.program d b) := by
  let c := partialCtxOfVerifier ar.output.out.model
  have ht := optimized_stage (ctx := c) he hs
  refine ⟨private_rendered (ctx := c) hd,fun _ => hv,fun _ => hg,?_,?_⟩
  · exact ht.image (replace_release h.values.base d b) rfl h.windows.kBound
  · exact Numerator.optimized hs h.support _

omit [DecidableEq G₂] in
theorem FilePlan.initial_ok (ha : gi.cfg.accumulator = none)
    (he : gi.flags.expectedQuotient = none)
    (f : FieldsOK gi ar o false (standardOf ar) (Solidity.numerator ar))
    (hk : Key.Parsed ar.output.out.plan.vk (sources ar.output).2) :
    Source.check ar.output (Solidity.target gi ar) = true := by
  rw [Source.check,hk.program,plain_file gi ar o,(FieldsOK.base h f he).1,
    Bool.true_and,current,← h.initial ha o]
  exact FieldsOK.compare h f he

theorem FilePlan.compiled {fuel : Nat} {mode : Solidity.Mode} {rel : Bool}
    (ha : gi.cfg.accumulator = none) (he : gi.flags.expectedQuotient = none)
    (f : FieldsOK gi ar o false (standardOf ar) (Solidity.numerator ar))
    (hk : Key.Parsed ar.output.out.plan.vk (sources ar.output).2)
    (hs : NativeSchedule.check gi.vk ar.output.out.plan.proofLayout = true)
    (hb : Solidity.build fuel gi mode rel = some ar) :
    Solidity.compile fuel gi mode rel = some ar := by
  simp only [Solidity.compile,hb,Option.bind_eq_bind,Option.bind_some,h.initial_ok ha he f hk,
    decide_eq_true (h.published.consistent hs),Bool.and_true,ite_true]

omit h [DecidableEq G₂] in
theorem CheckedText.shell (h' : FilePlan gi B.base z cfg) (f : CheckedText gi B v) :
    Shell.verifier gi.flags.expectedQuotient (v.files gi B).verifier = some (loaded gi B v) ∧
    Shell.check gi.flags.expectedQuotient (v.files gi B).verifier = true := by
  rw [variant_file]
  exact FieldsOK.decider h' f

#assert_axioms plain_file [propext, Classical.choice, Quot.sound] native []
#assert_axioms variant_file [propext, Classical.choice, Quot.sound] native []
#assert_axioms variant_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms current [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.direct_opt [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.initial_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.compiled [propext, Classical.choice, Quot.sound] native []
#assert_axioms CheckedText.shell [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
