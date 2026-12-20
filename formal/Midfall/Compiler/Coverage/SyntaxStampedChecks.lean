import Midfall.Compiler.Coverage.SyntaxStampedBody

/-! Unpinned single-proof builds pass verifyStamp and the legacy release checks. -/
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
set_option maxHeartbeats 350000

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

open Inline (inlineContractConstants)
open Solidity (DisjointNames disjoint_append)
open Midfall.LoweringV3 (pfxTail)
variable {R : Render r G₁ G₂ Gₜ} {w : Verifier} {xs : Table}
omit [DecidableEq G₂]

variable (h : FilePlan gi B.base z cfg) (f : CheckedText gi B .literal)
  (ha : gi.cfg.accumulator = none) (he : gi.flags.expectedQuotient = none)

include h f ha he in
theorem verified_stamp (hs : Solidity.Slots B.base.output) :
    Solidity.verifyStamp gi B = true := by
  obtain ⟨hp,_,hl⟩ := FieldsOK.base h f he
  have hc := FieldsOK.compare h f he
  have ht := stamp_raw h ha
  have hu : (loaded gi B .literal).second = B.stampedMain gi := ht
  have hx : (loaded gi B .literal).body 0 = B.stampedProgram gi 0 :=
    stamp_body_eq (B := B) (gi := gi) hl (abi_eq h.published.params).symm hu
  have hw : Source.verifier (B.stamped gi).1 = some (loaded gi B .literal) := hp
  have hcmp : Source.compare B.base.output (B.stampedMain gi) (loaded gi B .literal) = true := by
    rw [← ht]
    exact hc
  rw [Solidity.verifyStamp,decide_eq_true hs,Bool.true_and,Solidity.Bundle.matchesStamp,hw]
  exact Bool.and_eq_true_iff.mpr ⟨hcmp,(Parity.body_iff _ _).mpr hx⟩

include h f he in
theorem constructor_ok_file (hc : Constructor.Aligned gi) :
    Constructor.validate gi (B.stamped gi).1 = true := by
  have hp := (FieldsOK.base h f he).1
  have hw : Source.verifier (B.stamped gi).1 = some (loaded gi B .literal) := hp
  rw [Constructor.validate,hw]
  exact (Smoke.checked hc (v := loaded gi B .literal) h.published h.origin h.small h.reserve rfl rfl).1

include h f ha he in
theorem validated_release {fuel : Nat} (hc : Constructor.Aligned gi)
    (st : Decider.stageCheck fuel gi B = true) :
    Solidity.validateRelease fuel gi B = true := by
  simp only [Decider.stageCheck,Bool.and_eq_true] at st
  simp only [Solidity.validateRelease,Bool.and_eq_true]
  have hw := st.2
  rw [lastCheck,ha] at hw
  exact ⟨⟨st.1,hw⟩,constructor_ok_file h f he hc⟩

#assert_axioms verified_stamp [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructor_ok_file [propext, Classical.choice, Quot.sound] native []
#assert_axioms validated_release [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
