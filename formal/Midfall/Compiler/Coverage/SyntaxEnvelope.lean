import Midfall.Compiler.Coverage.SyntaxNotice
import Midfall.Compiler.Coverage.Flow.Closing

/-! Compositional shell projections for all generated verifier variants. -/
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
set_option maxHeartbeats 3500000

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


open Backend.Lex (join)
open Source (Header)
open Scope.Grammar (statement)

variable {rctx : RootCtx} {parts : VerifierParts} {rest : Body}

theorem body_append (a b : Body) : body (a ++ b) = body a ++ body b := by
  induction a with
  | nil => simp [body]
  | cons x xs ih => simp only [List.cons_append,body,ih,List.append_assoc]

def locals (r : RootCtx) (u : VerifierParts) :=
  light ++ u.traceAndGasHelpers.toList ++ (verifierDirectSection r).toList ++ vhAfterTraceAndGas.toList

def ending (u : VerifierParts) :=
  light ++ u.finalPairing.toList ++ ('\n' :: light) ++ u.traceReturn.toList ++ vhFooter.toList

def core (r : RootCtx) (u : VerifierParts) :=
  let helpers := join (light ++ u.assemblyHelpers.toList) (light ++ u.accumulatorHelpers.toList)
  let parser := join ((join helpers (locals r u)) ++ u.vkLoading.toList)
    (light ++ u.transcriptProofParser.toList)
  let quotient := join (join parser (light ++ u.lagrange.toList))
    (light ++ u.quotientAndLinearization.toList)
  join (join quotient (light ++ u.pcs.toList)) (ending u)

def preface (ctx : PartialCtx) (q : Smoke.ModelSize) :=
  join ((vhPrologue ++ renderConstants ctx).toList) (Smoke.text q)

def spelling (r : RootCtx) (u : VerifierParts) (q : Smoke.ModelSize) (p : Shell.Pin) :=
  join (join (join (preface r.base q) (ctor p).val) (chars p)) (core r u)

structure Fields (ctx : PartialCtx) (u : VerifierParts) : Prop where
  constants : u.constants = renderConstants ctx
  smoke : u.precompileSmoke = renderPrecompileSmoke ctx
  deploy : u.constructors = renderConstructors ctx

theorem fields (m : Model) : Fields (partialCtxOfVerifier m) (partsOf m) :=
  ⟨rfl,rfl,rfl⟩

private theorem diagram_aux (pre banner blank : String) (r : RootCtx) (u : VerifierParts)
    (xs ds cs : Chars) (hs : blank.toList = '\n' :: light)
    (hc : (pre ++ u.constants).toList = cs)
    (hq : light ++ u.precompileSmoke.toList = xs)
    (hd : light ++ u.constructors.toList = ds)
    (hn : banner.toList = '\n' :: chars p ++ ('\n' :: light)) :
    (pre ++ u.constants ++ blank ++ u.precompileSmoke ++ blank ++ u.constructors ++
      banner ++ u.assemblyHelpers ++ blank ++ u.accumulatorHelpers ++ blank ++
      u.traceAndGasHelpers ++ verifierDirectSection r ++ vhAfterTraceAndGas ++ u.vkLoading ++
      blank ++ u.transcriptProofParser ++ blank ++ u.lagrange ++ blank ++ u.quotientAndLinearization ++
      blank ++ u.pcs ++ blank ++ u.finalPairing ++ blank ++ u.traceReturn ++ vhFooter).toList =
      join (join (join (join cs xs) ds) (chars p)) (core r u) := by
  rw [←hc,←hq,←hd]
  simp only [String.toList_append,hs,hn,core,join,locals,ending,List.append_assoc,List.cons_append]

theorem diagram {hash : Word256} {xs : Table} {q : Smoke.ModelSize}
    (a : Constants.Readable rctx.base hash p xs) (s : Smoke.Printed rctx.base q)
    (h : Fields rctx.base parts) (e : verifierNoticeSection rctx = notice p.isSome) :
    (renderHalo2Verifier rctx parts).toList = spelling rctx parts q p := by
  exact diagram_aux vhPrologue _ includeGlue rctx parts _ _ _ glue
    (by rw [h.constants])
    (by rw [h.smoke]; exact Smoke.correct s)
    (by rw [h.deploy]; exact constructor_text a)
    ((congrArg String.toList e).trans (cut p))

def shell (hd : Header) (q : Smoke.ModelSize) (rest : Body) : Verifier :=
  ⟨hd,Smoke.raw q,abi,mainGuardBlock ++ rest⟩

def tailTokens (rest : Body) : Toks := body rest ++ ["}","}","}"]

theorem spell (hd : Header) (q : Smoke.ModelSize) (rest : Body) (p : Shell.Pin) :
    Shell.spell p (shell hd q rest) =
      Shell.header p hd ++ Smoke.words q ++ Shell.deploy p ++ tokens p ++ tailTokens rest := by
  simp only [Shell.spell,shell,Smoke.words,tokens,tailTokens,braces,body_append,
    List.append_assoc,List.cons_append,List.nil_append]


def Ready (m : Model) (parts : VerifierParts) (rest : Body) : Prop :=
  Fields (partialCtxOfVerifier m) parts ∧
    Lex.Segment (core (rootCtxOfVerifier m) parts) (tailTokens rest)

def parsed (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) (rest : Body) :=
  shell (header gi ar) (Smoke.size ar.output.out.model) rest

def file (m : Model) (parts : VerifierParts) :=
  renderHalo2Verifier (rootCtxOfVerifier m) parts

omit [DecidableEq G₂] in
theorem projected (a : Accepted gi) (h : Published gi ar)
    (g : Origin z ar.output.out.plan cfg) (s : Small z) (c : Reserve cfg)
    (f : Fields (partialCtxOfVerifier ar.output.out.model) parts) :
    let m := ar.output.out.model
    let q := Smoke.size m
    let pin := gi.flags.expectedQuotient
    (file m parts).toList = spelling (rootCtxOfVerifier m) parts q pin ∧
    Lex.Front (header gi ar) (preface (partialCtxOfVerifier m) q)
      (Shell.header pin (header gi ar) ++ Smoke.words q) := by
  have hp := (Smoke.profile h g s c).1
  dsimp only
  have e := notice_eq (r := rootCtxOfVerifier ar.output.out.model)
    (release a h.model) h.printable.link h.params.2.1 h.params.2.2.1 h.params.2.2.2.1
  exact ⟨diagram h.printable hp f e,Smoke.published h.printable hp⟩

omit [DecidableEq G₂] in
theorem pinned (a : Accepted gi) (h : Published gi ar)
    (g : Origin z ar.output.out.plan cfg) (s : Small z) (c : Reserve cfg)
    (f : Ready ar.output.out.model parts rest) :
    Front gi.flags.expectedQuotient (parsed gi ar rest) (file ar.output.out.model parts).toList := by
  obtain ⟨hs,hp⟩ := projected a h g s c f.1
  rw [hs]
  apply Pinned.Start.front
  rw [parsed,spell]
  exact (((Pinned.start hp).join (constructor_ok _)).join (Pinned.same (notice_ok _))).join
    (Pinned.same f.2)

omit [DecidableEq G₂] in
theorem local_only (a : Accepted gi) (h : Published gi ar)
    (g : Origin z ar.output.out.plan cfg) (s : Small z) (c : Reserve cfg)
    (f : Ready ar.output.out.model parts rest) (he : gi.flags.expectedQuotient = none) :
    Lex.Front (header gi ar) (file ar.output.out.model parts).toList
      (Scope.Grammar.verifier (parsed gi ar rest)) := by
  obtain ⟨hs,hp⟩ := projected a h g s c f.1
  rw [he] at hs hp
  rw [hs,←Shell.unpinned,parsed,spell]
  exact ((hp.join local_ctor).join (notice_ok _)).join f.2


omit [DecidableEq G₂] in
theorem recover_ext (a : Accepted gi) (h : Published gi ar)
    (g : Origin z ar.output.out.plan cfg) (s : Small z) (c : Reserve cfg)
    (f : Ready ar.output.out.model parts rest)
    (valid : Shell.wellScoped gi.flags.expectedQuotient (parsed gi ar rest) = true) :
    let src := (file ar.output.out.model parts).toUTF8
    Shell.verifier gi.flags.expectedQuotient src = some (parsed gi ar rest) ∧
      Shell.check gi.flags.expectedQuotient src = true :=
  verifier (show PinFields gi.flags.expectedQuotient (parsed gi ar rest).head from
    Constants.pin_fields) valid (pinned a h g s c f)

omit [DecidableEq G₂] in
theorem recover_base (a : Accepted gi) (h : Published gi ar)
    (g : Origin z ar.output.out.plan cfg) (s : Small z) (c : Reserve cfg)
    (f : Ready ar.output.out.model parts rest) (he : gi.flags.expectedQuotient = none)
    (valid : Source.wellScoped (parsed gi ar rest) = true) :
    let src := (file ar.output.out.model parts).toUTF8
    Source.verifier src = some (parsed gi ar rest) ∧
      Scope.verifierCheck src = true ∧ Source.pins ar.output (parsed gi ar rest) := by
  obtain ⟨x,y⟩ := Lex.verifier_scoped valid (local_only a h g s c f he)
  have linked := h.printable.link
  rw [he,Constants.Linked] at linked
  exact ⟨x,y,h.anchors.pins rfl linked valid⟩

#assert_axioms body_append [propext] native []
#assert_axioms diagram [propext, Classical.choice, Quot.sound] native []
#assert_axioms projected [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms local_only [propext, Classical.choice, Quot.sound] native []
#assert_axioms recover_ext [propext, Classical.choice, Quot.sound] native []
#assert_axioms recover_base [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
