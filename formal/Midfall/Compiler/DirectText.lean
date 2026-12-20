import Midfall.Compiler.DirectCompile

/-! Bind the typed stores to the printed assembly and to the exact
surrounding Solidity source. This establishes textual identity, leaving
the source parser and shell semantics as independent obligations. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew
open Midfall.LoweringV2 Midfall.Generator.Certified

open YulSemantics (ppExpr ppExprs ppLiteral ppStmt)
open YulSemantics.EVM (printExpr printStmt opName)

theorem Tree.printed (e : Tree) : printExpr e.emit = e.text := by
  unfold printExpr
  induction e <;> simp only [Tree.emit, num, ppExpr, ppExprs, ppLiteral, Tree.text, *,
    ← String.append_assoc] <;> try rfl
  have join (s : String) : s ++ ")" ++ ", " = s ++ "), " := String.append_assoc
  rw [join]
  rfl

theorem Write.printed (w : Write) : printStmt w.emit = w.text := by
  unfold printStmt Write.emit
  have h := w.rhs.printed
  unfold printExpr at h
  simp only [ppStmt, ppExpr, ppExprs, ppLiteral, num, h]
  rfl

def indent (lines : List String) : String :=
  jinjaFor lines (fun s _ => "\n            " ++ s)

def blockText (b : Build) : String :=
  indent (["{"] ++ ((gatePrefix b.layout b.gs b.yp).map Write.emit).map printStmt ++
    b.families.lines ++ [printStmt (finalWrite b.layout b.dest).emit, "}"])

theorem blockText_eq (b : Build) : blockText b = indent b.render.block := by
  simp only [blockText, Build.render, renderBlocks, List.map_map, Function.comp_def, Write.printed]

def Starts (s start : String) : Prop := ∃ t, s = start ++ t

theorem Starts.refl (s : String) : Starts s s := ⟨"", by simp⟩

theorem Starts.append {s start : String} (t : String) (h : Starts s start) :
    Starts (s ++ t) start := by
  obtain ⟨u, hu⟩ := h
  exact ⟨u ++ t, by rw [hu, String.append_assoc]⟩

theorem starts_here (ctx : PartialCtx) (q : DirectQuotientRendering)
    (hd : ctx.quotientDirect = some q) (hx : ctx.quotientExternal = none) (a b : String) :
    Starts (renderQuotientAndLinearization ctx a b) (indent q.block) := by
  unfold renderQuotientAndLinearization
  simp only [hx, hd]
  repeat' apply Starts.append
  exact Starts.refl _

def Contains (source text : String) : Prop := ∃ pre post, source = pre ++ text ++ post

theorem Contains.left {s a : String} (b : String) (h : Contains s a) : Contains (b ++ s) a := by
  obtain ⟨l, r, e⟩ := h
  exact ⟨b ++ l, r, by simp only [e, String.append_assoc]⟩

theorem Contains.right {s a : String} (b : String) (h : Contains s a) : Contains (s ++ b) a := by
  obtain ⟨l, r, e⟩ := h
  exact ⟨l, r ++ b, by simp only [e, String.append_assoc]⟩

theorem rendered (ctx : RootCtx) (parts : VerifierParts) {text : String}
    (h : Starts parts.quotientAndLinearization text) :
    Contains (renderHalo2Verifier ctx parts) text := by
  have hit : Contains parts.quotientAndLinearization text := by
    obtain ⟨t, ht⟩ := h
    exact ⟨"", t, by simpa using ht⟩
  unfold renderHalo2Verifier
  iterate 7 apply Contains.right
  exact Contains.left _ hit

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]

theorem Certificate.source {gi : GenInput r G₁ G₂ Gₜ} {o : Product}
    (h : Certificate gi o) :
    ∃ pre post, (sources o.result).1 = ((pre : String) ++ blockText o.build ++ (post : String)).toUTF8 := by
  obtain ⟨_, _, _, _, hd, _, he, _⟩ := h.mode
  have start : Starts (normalizedParts o.result.out.model).quotientAndLinearization
      (blockText o.build) := by
    rw [blockText_eq]
    exact starts_here (partialCtxOfVerifier o.result.out.model) _ hd
      (Option.isNone_iff_eq_none.mp he) _ _
  obtain ⟨l, u, eq⟩ := rendered (rootCtxOfVerifier o.result.out.model) _ start
  exact ⟨l, u, congrArg String.toUTF8 eq⟩

#assert_axioms Write.printed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.source [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
