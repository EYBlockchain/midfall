import Midfall.Compiler.Backend.Normal
import Midfall.Compiler.Backend.Exact
import Midfall.Compiler.Backend.ParseShell
import Midfall.Compiler.Scope.Check

/-!
Certificates for independently checked portions of the Solidity source.
They compose at line breaks and carry both lexical projections.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope.Grammar
open Parity (Token)

def join (xs ys : Chars) := xs ++ '\n' :: ys

theorem Normal.line (xs : Chars) (out : List String) :
    Source.scan (xs ++ ['\n']) false [] out = Source.scan xs false [] out := by
  have h := Normal.append xs false [] out [] [] (by simp)
  rw [List.append_nil] at h
  rw [h]
  cases Source.scan xs false [] out with
  | none => rfl
  | some ts =>
    rw [Option.bind_some,List.append_nil,Source.scan.eq_1]
    change some ts.reverse.reverse = _
    rw [List.reverse_reverse]

theorem Normal.out (xs : Chars) (out : List String) :
    Source.scan xs false [] out =
      (Source.scan xs false [] []).map (out.reverse ++ ·) := by
  have h := Normal.append xs false [] [] out [] (by simp)
  rw [List.nil_append,Normal.line] at h
  rw [h]
  cases Source.scan xs false [] [] with
  | none => rfl
  | some ts =>
    rw [Option.bind_some,Source.scan.eq_1]
    change some (ts.reverse ++ out).reverse = _
    rw [List.reverse_append,List.reverse_reverse]
    rfl

theorem Normal.join {xs ys : Chars} {as bs : List String}
    (h : Source.scan xs false [] [] = some as) (g : Source.scan ys false [] [] = some bs) :
    Source.scan (Lex.join xs ys) false [] [] = some (as ++ bs) := by
  have eq := Normal.append xs false [] [] [] ys (by simp)
  rw [List.nil_append,h,Option.bind_some,List.append_nil,Normal.out ys,g,List.reverse_reverse] at eq
  exact eq


theorem Exact.line (xs : Chars) (out : List Token) :
    Parity.scan (xs ++ ['\n']) false [] out = Parity.scan xs false [] out := by
  have h := Exact.append xs false [] out [] []
  rw [List.append_nil] at h
  rw [h]
  cases Parity.scan xs false [] out with
  | none => rfl
  | some ts =>
    rw [Option.bind_some,List.append_nil,Parity.scan.eq_2]
    change some ts.reverse.reverse = _
    rw [List.reverse_reverse]

theorem Exact.out (xs : Chars) (out : List Token) :
    Parity.scan xs false [] out =
      (Parity.scan xs false [] []).map (out.reverse ++ ·) := by
  have h := Exact.append xs false [] [] out []
  rw [List.nil_append,Exact.line] at h
  rw [h]
  cases Parity.scan xs false [] [] with
  | none => rfl
  | some ts =>
    rw [Option.bind_some,Parity.scan.eq_2]
    change some (ts.reverse ++ out).reverse = _
    rw [List.reverse_append,List.reverse_reverse]
    rfl

theorem Exact.join {xs ys : Chars} {as bs : List Token}
    (h : Parity.scan xs false [] [] = some as) (g : Parity.scan ys false [] [] = some bs) :
    Parity.scan (Lex.join xs ys) false [] [] = some (as ++ bs) := by
  have eq := Exact.append xs false [] [] [] ys
  rw [List.nil_append,h,Option.bind_some,List.append_nil,Exact.out ys,g,List.reverse_reverse] at eq
  exact eq


structure Both (cs : Chars) (ws : Source.Toks) (ts : List Token) : Prop where
  source : Source.scan cs false [] [] = some ws
  exact : Parity.scan cs false [] [] = some ts
  agreement : Parity.project ts = ws

variable {xs ys : Chars} {as bs : Source.Toks} {ts us : List Token}

theorem Both.join (h : Both xs as ts) (k : Both ys bs us) :
    Both (Lex.join xs ys) (as ++ bs) (ts ++ us) := by
  refine ⟨Normal.join h.source k.source, Exact.join h.exact k.exact,?_⟩
  rw [←h.agreement,←k.agreement,Parity.project,List.flatMap_append]
  rfl

def Plain (ts : List Token) : Prop :=
  ∀ t ∈ ts, TokenOK t ∧ t.spelling ≠ license ∧ t.kind ≠ .version

def Segment (cs : Chars) (ws : Source.Toks) : Prop :=
  ∃ ts, Both cs ws ts ∧ Plain ts

def Prefix (cs : Chars) (ws : Source.Toks) : Prop :=
  ∃ ts, Both cs ws ts ∧ Stream ts

def Front (hd : Source.Header) (cs : Chars) (ws : Source.Toks) : Prop :=
  ∃ ts, Both cs ws ts ∧ Stream ts ∧ HeaderOK hd ts ∧
    ∃ t ∈ code ts, t.spelling = "function"

theorem Segment.join (h : Segment xs as) (k : Segment ys bs) :
    Segment (Lex.join xs ys) (as ++ bs) := by
  obtain ⟨_,hx,hp⟩ := h
  obtain ⟨_,hy,hq⟩ := k
  refine ⟨_,hx.join hy,fun t ht => ?_⟩
  exact (List.mem_append.mp ht).elim (hp _) (hq _)


theorem stream_append (h : Stream ts) (k : Plain us) : Stream (ts ++ us) := by
  obtain ⟨ht,hl,hf,hv,hg⟩ := h
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  have he : (us.filter (fun t => t.spelling == license)) = [] :=
    List.filter_eq_nil_iff.mpr (fun t h e => (k t h).2.1 (eq_of_beq e))
  have hk : ((code us).filter (fun t => t.kind == .version)) = [] :=
    List.filter_eq_nil_iff.mpr (fun t h e => (k t (List.mem_filter.mp h).1).2.2 (eq_of_beq e))
  have hh : 4 ≤ (code ts).length := by
    have eq := congrArg List.length hv
    rw [List.length_take] at eq
    change min 4 (code ts).length = 4 at eq
    omega
  refine ⟨fun t hm => ?_,?_,?_,?_,?_⟩
  · exact (List.mem_append.mp hm).elim (ht _) (fun hp => (k _ hp).1)
  · rw [List.head?_append,hl]
    rfl
  · rw [List.filter_append,he,List.append_nil,hf]
  · rw [hc,List.take_append_of_le_length hh,hv]
  · rw [hc,List.filter_append,hk,List.append_nil,hg]

theorem Prefix.join (h : Prefix xs as) (k : Segment ys bs) :
    Prefix (Lex.join xs ys) (as ++ bs) := by
  obtain ⟨_,hx,hp⟩ := h
  obtain ⟨_,hy,hq⟩ := k
  exact ⟨_,hx.join hy,stream_append hp hq⟩

private theorem leading (h : ∃ t ∈ ts, t.spelling = "function") (us : List Token) :
    (ts ++ us).takeWhile (fun t => t.spelling != "function") =
      ts.takeWhile (fun t => t.spelling != "function") := by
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

variable {hd : Source.Header}

theorem header_append (h : HeaderOK hd ts) (k : ∃ t ∈ code ts, t.spelling = "function")
    (us : List Token) : HeaderOK hd (ts ++ us) := by
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  refine ⟨h.1,?_,?_⟩
  · have b := h.2.1
    unfold Build at b ⊢
    rw [hc,List.dropWhile_append]
    split at b
    · rename_i he
      rw [he]
      exact b
    · contradiction
  · rw [hc,leading k]
    exact h.2.2

theorem Front.join (h : Front hd xs as) (k : Segment ys bs) :
    Front hd (Lex.join xs ys) (as ++ bs) := by
  obtain ⟨_,hx,hp,hh,he⟩ := h
  obtain ⟨_,hy,hq⟩ := k
  refine ⟨_,hx.join hy,stream_append hp hq,header_append hh he _,?_⟩
  obtain ⟨t,ht,hf⟩ := he
  unfold code
  rw [List.filter_append]
  exact ⟨t,List.mem_append_left _ ht,hf⟩


theorem Both.spelled {s : String} (h : Both s.toList as ts) (hs : Stream ts) :
    Spelled s.toUTF8 as ts := by
  refine ⟨⟨⟨s,?_,h.exact⟩,beq_iff_eq.mpr hs.2.2.2.1,?_⟩,hs,h.agreement⟩
  · unfold String.fromUTF8?
    rw [dite_eq_left (show s.toUTF8.IsValidUTF8 from s.isValidUTF8)]
    rfl
  · rw [h.agreement,Source.lex_utf8]
    exact h.source

#assert_axioms Prefix.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Front.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Both.spelled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
