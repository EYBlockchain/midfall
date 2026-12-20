import Midfall.Compiler.Coverage.SyntaxSmokeFront
import Midfall.Compiler.Coverage.SyntaxStart
import Midfall.Compiler.Coverage.Flow.Closing

/-! The one- and two-address constructors preserve every quote and error literal. -/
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


def light : Chars := ['\n',' ',' ',' ',' ']

theorem glue : includeGlue.toList = '\n' :: light := String.toList_ofList

def ctor (p : Shell.Pin) : {cs : Chars // ∀ {ctx : PartialCtx},
    ctx.expectedVkCodehash.isSome = true → Constants.Linked ctx p →
    light ++ (renderConstructors ctx).toList = cs} := by
  cases p with
  | none =>
    exact ⟨_,by
      intro ctx h e
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
      rw [Constants.Linked] at e
      rw [renderConstructors,hx,e]
      simp only [Text.literalChars]
      rfl⟩
  | some pin =>
    exact ⟨_,by
      intro ctx h e
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨hx',hc,_⟩ := e
      obtain ⟨_,hk⟩ := Option.isSome_iff_exists.mp hx'
      rw [renderConstructors,hx,hk]
      simp only [hc,String.toList_append,Text.literalChars]
      rfl⟩

theorem local_ctor : Lex.Segment (ctor none).val Source.deploy :=
  Lex.Local.verified_ok (by decide +kernel)

namespace Deployment
open Backend.Lex.Local

def plain (t : Parity.Token) :=
  (Lex.legal t ||
    (t.kind == .annotation &&
      Lex.leading t.spelling.toList "/// @param authorizedQuotient ".toList &&
      (Text.splitChars t.spelling.toList ['@']).length == 2 &&
      !(Lex.contains t.spelling.toList ['S','P','D','X']))) &&
    (t.spelling != Scope.Grammar.license && t.kind != .version)

theorem plain_ok {ts : List Parity.Token} (h : ts.all plain = true) :
    Pinned.Plain ts := by
  intro t hm
  have hp := List.all_eq_true.mp h t hm
  simp only [plain,Bool.and_eq_true,Bool.or_eq_true,Lex.legal_iff,bne_iff_ne,
    beq_iff_eq,Bool.not_eq_true'] at hp
  refine ⟨?_,hp.2⟩
  rcases hp.1 with hg | ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩
  · exact .inl hg
  · refine .inr (.inr ⟨ha,?_,?_,?_⟩)
    · rw [Lex.leading_eq]; exact hb
    · simp only [Text.split,List.length_map,Text.literalChars]; exact hc
    · simp only [Lex.contains_eq,Text.literalChars]; exact hd

/-- The preserved prefix includes one extra parameter documentation line. -/
def test (cs : Chars) (ws : Toks) :=
  match scan cs false [] [] with
  | none => false
  | some gs => (gs.map Glyph.token).all plain && words gs == ws

theorem exact_scan {cs : Chars} {ws : Toks} (h : test cs ws = true) :
    Pinned.Segment cs ws := by
  unfold test at h
  split at h
  · contradiction
  · rename_i gs hg
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    exact ⟨_,Pinned.common _ _ _ _ (simulate hg).1,plain_ok h.1,(words_eq _).trans h.2⟩

private theorem spaces (n : Nat) (xs : Chars) :
    Shell.readTokens (List.replicate n ' ' ++ xs) false [] [] =
      Shell.readTokens xs false [] [] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,Shell.readTokens.eq_10 _ _ _ _
      (by intros; contradiction) (by intros; contradiction) (by intros; contradiction)
      (by intros; contradiction) (by intros; contradiction) (by decide)]
    exact ih

private def quote := List.replicate 12 ' ' ++ "\"invalid quotient\"".toList

private theorem quote_ok : Pinned.Segment quote ["\"invalid quotient\""] := by
  refine ⟨[Parity.quoted "\"invalid quotient\""],?_,by decide +kernel,rfl⟩
  rw [quote,spaces]
  change Shell.readTokens ('"' :: "invalid quotient\"".toList) false [] [] = _
  rw [Shell.readTokens.eq_9]
  change Shell.readTokens [] false [] [Parity.quoted "\"invalid quotient\""] = _
  rw [Shell.readTokens.eq_2]
  rfl

private def pinned := (ctor (some (0,0))).val
private def deps := Shell.deploy (some (0,0))

private theorem before_ok : Pinned.Segment (pinned.take 1297) (deps.take 48) :=
  exact_scan (by decide +kernel)

private theorem after_ok : Pinned.Segment (pinned.drop 1329) (deps.drop 49) :=
  Pinned.same (Lex.Local.verified_ok (by decide +kernel))

theorem combined : Pinned.Segment pinned deps := by
  have h := before_ok.join (quote_ok.join after_ok)
  exact h

end Deployment

theorem pinned_ctor (p : Evaluator.Pin) :
    Pinned.Segment (ctor (some p)).val (Shell.deploy (some p)) := by
  exact Deployment.combined

theorem constructor_ok (p : Shell.Pin) :
    Pinned.Segment (ctor p).val (Shell.deploy p) := by
  cases p with
  | none => exact Pinned.same local_ctor
  | some p => exact pinned_ctor p

theorem constructor_text {hash : Word256} {xs : Table}
    (a : Constants.Readable ctx hash p xs) :
    light ++ (renderConstructors ctx).toList = (ctor p).val :=
  (ctor p).property (Option.isSome_iff_exists.mpr ⟨_,a.authorized⟩) a.link

#assert_axioms ctor [propext, Classical.choice, Quot.sound] native []
#assert_axioms local_ctor [propext, Classical.choice, Quot.sound] native []
#assert_axioms pinned_ctor [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructor_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructor_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
