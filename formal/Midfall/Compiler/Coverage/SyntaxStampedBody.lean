import Midfall.Compiler.Coverage.SyntaxInlinedMain
import Midfall.Compiler.Release

/-! Identify the stamped verifier's fused executable body at the address used by the checker. -/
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

open Solidity (routines initial)
open Source (bindVk)

theorem whole_stamp (gi : GenInput r G₁ G₂ Gₜ) (B : Bundle) :
    let pv := viewOf gi B.base
    abiGuardBlock B.base.output.out.model ++ bindVk 0 ++ B.stampedMain gi =
      initial B.base.output 0 ++ (routines pv ++ (mainLocals ++ (PointCheck.body pv ++
        (emitVkLoading pv ++ (emitTranscriptParser pv ++ (Weights.emit pv ++
          (guardBody B.pieces ++ (Solidity.numerator B.base ++
            (emitQuotientLin pv ++ Solidity.remainder pv))))))))) := by
  simp only [Solidity.Bundle.stampedMain,initial,List.append_assoc]

theorem stamp_body_eq (h : Source.pins B.base.output w)
    (hf : w.first = abiGuardBlock B.base.output.out.model)
    (hs : w.second = B.stampedMain gi) :
    w.body 0 = B.stampedProgram gi 0 := by
  obtain ⟨_,_,_,_,ht,hv,hq,hc,_⟩ := h
  simp only [Source.wellScoped,Bool.and_eq_true] at hc
  have hd : DisjointNames w.head.constants (w.first ++ bindVk 0 ++ w.second) := by
    have hu := hc.1.1.1.1
    simp only [Source.cutSafe,List.all_eq_true,Bool.not_eq_true'] at hu
    exact fun x hx hm =>
      Bool.false_ne_true ((hu x hx).symm.trans (List.contains_iff_mem.mpr hm))
  rw [ht,hf,hs,whole_stamp] at hd
  simp only [disjoint_append] at hd
  obtain ⟨hi,hr,hl,hp,hk,htx,hw,hg,hn,he,_⟩ := hd
  rw [Source.Verifier.body,ht,hf,hs,whole_stamp,
    Solidity.cut hi,Solidity.cut hr,Solidity.cut hl,Solidity.cut hp,Solidity.cut hk,
    Solidity.cut htx,Solidity.cut hw,Solidity.cut hg,Solidity.cut hn,Solidity.cut he,
    PointCheck.closed,Direct.Structured.guard_closed]
  have hi : initial B.base.output 0 = abiGuardBlock B.base.output.out.model ++
      wrapperLocals B.base.output.out.model 0 0 ++ mainGuardBlock := by
    rw [initial,wrapperLocals,hv,Option.isNone_iff_eq_none.mp hq]
    rfl
  rw [hi]
  simp only [Solidity.Bundle.stampedProgram,Render.preBlock,Solidity.Bundle.next,
    Solidity.arithmetic,List.append_assoc]
  rfl

theorem stamp_raw (h : FilePlan gi B.base z cfg) (ha : gi.cfg.accumulator = none) :
    mainGuardBlock ++ restOf gi B.base B.pieces true (Solidity.numerator B.base) =
      B.stampedMain gi := by
  rw [restOf,release_body,h.plain_helpers ha,Load.to_plan h.published.model]
  rfl

#assert_axioms whole_stamp [propext, Classical.choice, Quot.sound] native []
#assert_axioms stamp_body_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms stamp_raw [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
