import Midfall.Compiler.Coverage.SyntaxEvalInline
import Midfall.Compiler.Coverage.SyntaxCompactConstants
import Midfall.Compiler.Coverage.Flow.Table
import Midfall.Compiler.Evaluator.Generate

/-! For every published QVM instance, parse and close the emitted evaluator as the checked program. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Eval

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (cAddr)
open Evaluator
open Scope.Grammar (body statement declaration braces)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {l : Vm.Plan} {ext : QuotientExternal} {o : CertOut} {q : PlannedQuotient}
  {a : Window} {d : Ports} {c : PartialCtx}

open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider
open Midfall.Generator.Certified

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {gi : GenInput r G₁ G₂ Gₜ}

open Typing
variable {replies : Qvm.Replies}

theorem readable (h : Published gi (.qvm o)) (hs : gi.flags.separate = true)
    (hl : Layout o.out.plan ext) (q : PlannedQuotient) :
    Agree Qvm.names (constants o.out.plan ext) (constTableOf (compactModel o q).out.model) := by
  refine ⟨hl.supply,?_,?_⟩
  · rw [(h.compact_readable q).inlining]
    exact (public_names (h.compact_readable q) (Or.inl rfl)).sub Qvm.names_common
  · intro x hx
    have hk := h.compact hs q
    simp only [Qvm.names,List.mem_cons,List.not_mem_nil,or_false] at hx
    symm
    rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      exact Flow.get_shared hk (by decide +kernel) (by kernel_rfl)

theorem check (h : Published gi (.qvm o)) (hs : gi.flags.separate = true)
    (hd : (ports o.out.plan ext).Fits) (hw : ext.frameLen < 2^128)
    (ha : (ports o.out.plan ext).Contains (stream o.out.plan q))
    (hc : Qvm.Certificate (partialCtxOfVerifier (compactModel o q).out.model)
      q.program replies) :
    checkSource (renderWith o ext q) (Evaluator.generated o ext q) = true := by
  have hl : Layout o.out.plan ext := layout h.printable.toFits h.model.memory hd hw
  obtain ⟨_,ht,hf⟩ := spelled hc hl hd ha
  refine compare_source ht (hl.clean hd ha hc hd.count) ?_ (distinct hd ha hc hd.count) hf ?_
  · change contractName ∉ (constants o.out.plan ext).map Prod.fst
    rw [map_labels]
    decide +kernel
  · rw [close hl hd ha hc,(readable h hs hl q).inline_seq (γ := Qvm.root) rfl
      (Qvm.program_ok hc.active hc.bounds hc.valid hc.pow)]
    rfl

#assert_axioms readable [propext, Classical.choice, Quot.sound] native []
#assert_axioms check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
