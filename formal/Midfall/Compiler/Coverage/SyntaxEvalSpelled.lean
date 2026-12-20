import Midfall.Compiler.Coverage.SyntaxEvalText
import Midfall.Compiler.Evaluator.Generate

/-! Recover the two lexical views of the complete source and the exact fallback parser input. -/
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

open Scope.Grammar (code Unambiguous Stream Spelled)
open Parity (Token)

def BeforeFallback (ts : List Token) :=
  ∀ t ∈ (code ts).takeWhile (fun t => t.spelling != "fallback"), Unambiguous t

private theorem first_fallback {ts : List Token}
    (h : ∃ t ∈ ts, t.spelling = "fallback") (us : List Token) :
    (ts ++ us).takeWhile (fun t => t.spelling != "fallback") =
      ts.takeWhile (fun t => t.spelling != "fallback") := by
  induction ts with
  | nil => simp at h
  | cons t ts ih =>
    rw [List.cons_append,List.takeWhile_cons,List.takeWhile_cons]
    split
    · rename_i hp
      obtain ⟨x,hx,he⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · simp [he] at hp
      · rw [ih ⟨_,hx,he⟩]
    · rfl

private theorem fallback_prefix {ts us : List Token}
    (hp : Lex.Clear ts) (ha : MarksFallback us) (rest : List Token) :
    BeforeFallback (ts ++ us ++ rest) := by
  have ex : ∃ t ∈ code (ts ++ us), t.spelling = "fallback" := by
    obtain ⟨t,ht,he⟩ := ha.2
    exact ⟨t,by rw [code,List.filter_append]; exact List.mem_append_right _ ht,he⟩
  intro t ht
  rw [show code (ts ++ us ++ rest) = code (ts ++ us) ++ code rest from List.filter_append _ _,
    first_fallback ex] at ht
  exact Lex.clear_append hp ha.1 t ((List.takeWhile_prefix _).subset ht)

private theorem words (xs : Table) (b : Body) :
    initial ++ xs.flatMap declaration ++ (introTokens ++ ["{"]) ++
        (body b ++ ["}","}","}"]) =
      Parsed.tokens ⟨("FR_MODULUS",Midfall.Assumptions.r)::xs,b⟩ := by
  simp only [Parsed.tokens,Parsed.members,initial,List.flatMap_cons,braces,List.append_assoc,
    List.cons_append,List.nil_append]

private theorem assoc (x y z : Chars) : Lex.join x (Lex.join y z) = Lex.join (Lex.join x y) z := by
  simp only [Lex.join,List.append_assoc,List.cons_append]

theorem spelled {p : QuotientProgram} {replies : Qvm.Replies}
    (h : Qvm.Certificate c p replies) (hw : Layout l ext)
    (hd : (ports l ext).Fits) (ha : (ports l ext).Contains a) :
    ∃ ts, Spelled (file l ext a c).toUTF8 (console l ext a c).tokens ts ∧ BeforeFallback ts := by
  obtain ⟨ts,h0,s0,c0⟩ := first
  obtain ⟨us,h1,s1,c1⟩ := (rows_ok hw).tokens
  obtain ⟨vs,h2,s2,c2⟩ := entry_point
  obtain ⟨ws,h3,s3⟩ := (text_ok h hd ha).segment.join conclusion
  have k := (((h0.join h1).join h2).join h3)
  rw [assoc] at k
  refine ⟨_,?_,fallback_prefix (Lex.clear_append c0 c1.1) c2 ws⟩
  have st := Lex.stream_append (Lex.stream_append (Lex.stream_append s0 s1) s2) s3
  rw [← cut,words] at k
  exact k.spelled st

#assert_axioms spelled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
