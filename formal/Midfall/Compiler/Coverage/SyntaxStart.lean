import Midfall.Compiler.Coverage.SyntaxPinned

/-! Typed scanner projections for the two-address constructor and unchanged regions. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Pinned

open Backend
open Backend.Lex (Chars)
open Decider.Shell (readTokens Stream lexical)
open Scope.Grammar (HeaderOK code license TokenOK)
open Parity (Token project)

variable {xs ys : Chars} {ts us : List Token}
    {as bs : Source.Toks} {hd : Source.Header}

def Plain (ts : List Token) : Prop :=
  ∀ t ∈ ts, lexical t ∧ t.spelling ≠ license ∧ t.kind ≠ .version

instance (ts : List Token) : Decidable (Plain ts) := by unfold Plain; infer_instance

def Segment (cs : Chars) (ws : Source.Toks) : Prop :=
  ∃ ts, readTokens cs false [] [] = some ts ∧ Plain ts ∧ project ts = ws

def Start (hd : Source.Header) (cs : Chars) (ws : Source.Toks) : Prop :=
  ∃ ts, readTokens cs false [] [] = some ts ∧ Stream ts ∧ HeaderOK hd ts ∧
    (∃ t ∈ code ts, t.spelling = "function") ∧ project ts = ws

def test (xs : Chars) (as : Source.Toks) : Bool :=
  match readTokens xs false [] [] with
  | none => false
  | some ts => decide (Plain ts) && project ts == as

theorem fixed (h : test xs as = true) : Segment xs as := by
  unfold test at h
  split at h
  · contradiction
  · rename_i ts he
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
    exact ⟨_,he,h⟩

theorem same (h : Lex.Segment xs as) : Segment xs as := by
  obtain ⟨ts,hs,hg⟩ := h
  refine ⟨ts,common _ _ _ _ hs.exact,?_,hs.agreement⟩
  exact fun t ht => ⟨.inl (hg _ ht).1,(hg _ ht).2⟩

theorem start (h : Lex.Front hd xs as) : Start hd xs as := by
  obtain ⟨ts,hs,⟨ha,hb,hc,hd,he⟩,hh,hf⟩ := h
  exact ⟨ts,common _ _ _ _ hs.exact,
    ⟨fun t ht => .inl (ha _ ht),hb,hc,beq_iff_eq.mpr hd,he⟩,hh,hf,hs.agreement⟩

theorem stream_append (h : Stream ts) (k : Plain us) : Stream (ts ++ us) := by
  obtain ⟨ht,hl,hf,hv,hg⟩ := h
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  have he : (us.filter (fun t => t.spelling == license)) = [] :=
    List.filter_eq_nil_iff.mpr (fun t h e => (k t h).2.1 (eq_of_beq e))
  have hk : ((code us).filter (fun t => t.kind == .version)) = [] :=
    List.filter_eq_nil_iff.mpr (fun t h e => (k t (List.mem_filter.mp h).1).2.2 (eq_of_beq e))
  have eq : (code ts).take 4 = [Parity.name "pragma",Parity.name "solidity",
      Parity.version,Parity.symbol ";"] := eq_of_beq hv
  have hh : 4 ≤ (code ts).length := by
    have q := congrArg List.length eq
    rw [List.length_take] at q
    change min 4 (code ts).length = 4 at q
    omega
  refine ⟨fun t hm => ?_,?_,?_,?_,?_⟩
  · exact (List.mem_append.mp hm).elim (ht _) (fun hp => (k _ hp).1)
  · rw [List.head?_append,hl]
    rfl
  · rw [List.filter_append,he,List.append_nil,hf]
  · apply beq_iff_eq.mpr
    change (code (ts ++ us)).take 4 = _
    rw [hc,List.take_append_of_le_length hh,eq]
  · rw [hc,List.filter_append,hk,List.append_nil,hg]

theorem Segment.join (h : Segment xs as) (k : Segment ys bs) :
    Segment (Lex.join xs ys) (as ++ bs) := by
  obtain ⟨_,hx,hp,rfl⟩ := h
  obtain ⟨_,hy,hq,rfl⟩ := k
  refine ⟨_,Pinned.join hx hy,fun t hm => ?_,List.flatMap_append⟩
  exact (List.mem_append.mp hm).elim (hp _) (hq _)

theorem Start.join (h : Start hd xs as) (k : Segment ys bs) :
    Start hd (Lex.join xs ys) (as ++ bs) := by
  obtain ⟨_,hx,hp,hh,he,rfl⟩ := h
  obtain ⟨_,hy,hq,rfl⟩ := k
  refine ⟨_,Pinned.join hx hy,stream_append hp hq,Lex.header_append hh he _,?_,List.flatMap_append⟩
  obtain ⟨t,ht,hf⟩ := he
  unfold code
  rw [List.filter_append]
  exact ⟨t,List.mem_append_left _ ht,hf⟩

theorem Start.front {p : Decider.Shell.Pin} {v : Source.Verifier}
    (h : Start v.head xs (Decider.Shell.spell p v)) : Front p v xs := by
  obtain ⟨_,ha,hb,hc,_,hd⟩ := h
  exact ⟨_,ha,hb,hc,hd⟩

#assert_axioms start [propext, Classical.choice, Quot.sound] native []
#assert_axioms same [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Segment.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Start.join [propext, Classical.choice, Quot.sound] native []
#assert_axioms Start.front [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Pinned
