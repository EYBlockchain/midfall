import Midfall.Compiler.Coverage.SyntaxRoutinesWhole
import Midfall.Compiler.Coverage.SyntaxStampedChecks

/-! Combine file reconstruction and independently derived linkage, routine, power and permission checks. -/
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

open Inline (inlineContractConstants)
open Solidity (DisjointNames disjoint_append)
open Midfall.LoweringV3 (pfxTail)
variable {R : Render r G₁ G₂ Gₜ} {w : Verifier} {xs : Table}
omit [DecidableEq G₂]

variable {fuel : Nat}

theorem inspect (h : FilePlan gi B.base z cfg) (f : CheckedText gi B v)
    (hk : Key.Parsed B.base.output.out.plan.vk (sources B.base.output).2)
    (pin : v.pin = gi.flags.expectedQuotient) (hc : Code gi B v)
    (ha : Constructor.Aligned gi) (st : Stages fuel gi B)
    (hp : PowerCheck B.base v)
    (hm : memoryCheck fuel B.base.output.out.plan.vk.runtimeBytes v.pin (loaded gi B v) = true) :
    Decider.inspect fuel gi B v (v.files gi B) = true := by
  obtain ⟨hv,hs⟩ := CheckedText.shell h f
  rw [← pin] at hv hs
  rw [Decider.inspect,variant_key,hk.program,hk.spelling,hs,hv]
  exact Bool.and_eq_true_iff.mpr ⟨rfl,Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨CheckedText.link h f ha st.last hc,hm⟩,
      CheckedText.routines h f st hc⟩,by have hu := hp (Solidity.mainBlock (loaded gi B v)); cases v <;> exact hu⟩⟩

#assert_axioms inspect [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
