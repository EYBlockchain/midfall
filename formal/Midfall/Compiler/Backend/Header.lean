import Midfall.Compiler.Backend.Prologue
import Midfall.Compiler.Backend.Simulate

/-!
Lexical checks for the constants before BUILD_ID, for its declaration,
and for the first function. Later sections compose using Front.join.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope Scope.Grammar
open Parity (Token)

def Clear (ts : List Token) := ∀ t ∈ code ts, Unambiguous t
def Before (ts : List Token) := Clear ts ∧ ∀ t ∈ code ts, t.spelling ≠ "BUILD_ID"
def Last (hd : Source.Header) (ts : List Token) := Clear ts ∧ hd.buildId < 2^256 ∧ Build hd ts
def First (ts : List Token) := Clear ts ∧ ∃ t ∈ code ts, t.spelling = "function"

instance (ts : List Token) : Decidable (Clear ts) := by unfold Clear; infer_instance
instance (ts : List Token) : Decidable (Before ts) := by unfold Before; infer_instance
instance (hd : Source.Header) (ts : List Token) : Decidable (Last hd ts) :=
  by unfold Last; infer_instance
instance (ts : List Token) : Decidable (First ts) := by unfold First; infer_instance

def Rich (p : List Token → Prop) (cs : Chars) (ws : Source.Toks) :=
  ∃ ts, Both cs ws ts ∧ Plain ts ∧ p ts

def test (p : List Token → Prop) [DecidablePred p] (cs : Chars) (ws : Source.Toks) :=
  match Local.scan cs false [] [] with
  | some gs => Local.verified cs ws && decide (p (gs.map Local.Glyph.token))
  | none => false

variable {xs ys : Chars} {a b : Source.Toks} {ts us : List Token} {hd : Source.Header}

theorem rich {p : List Token → Prop} [DecidablePred p] (h : test p xs a = true) : Rich p xs a := by
  unfold test at h
  split at h
  · rename_i gs he
    rw [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨ts,hx,hp⟩ := Local.verified_ok h.1
    have et := hx.exact.symm.trans (Local.simulate he).1
    rw [←Option.some.inj et] at h
    exact ⟨ts,hx,hp,h.2⟩
  · contradiction

theorem clear_append (h : Clear ts) (k : Clear us) : Clear (ts ++ us) := by
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  intro t ht
  rw [hc] at ht
  exact (List.mem_append.mp ht).elim (h _) (k _)

theorem before_append (h : Before ts) (k : Before us) : Before (ts ++ us) := by
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  refine ⟨clear_append h.1 k.1, fun t ht => ?_⟩
  rw [hc] at ht
  exact (List.mem_append.mp ht).elim (h.2 _) (k.2 _)

theorem Rich.before (h : Rich Before xs a) (k : Rich Before ys b) :
    Rich Before (join xs ys) (a ++ b) := by
  obtain ⟨_,hx,hp,he⟩ := h
  obtain ⟨_,hy,hq,hf⟩ := k
  refine ⟨_,hx.join hy,fun t ht => ?_,before_append he hf⟩
  exact (List.mem_append.mp ht).elim (hp _) (hq _)


theorem last_append (h : Before ts) (k : Last hd us) : Last hd (ts ++ us) := by
  refine ⟨clear_append h.1 k.1,k.2.1,?_⟩
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  unfold Build
  rw [hc,List.dropWhile_append_of_pos (fun t ht => bne_iff_ne.mpr (h.2 _ ht))]
  exact k.2.2

theorem last_more (h : Last hd ts) (k : Clear us) : HeaderOK hd (ts ++ us) := by
  have hc : code (ts ++ us) = code ts ++ code us := List.filter_append _ _
  refine ⟨h.2.1,?_,fun t ht => clear_append h.1 k t (List.takeWhile_subset _ ht)⟩
  have b := h.2.2
  unfold Build at b ⊢
  rw [hc,List.dropWhile_append]
  split at b
  · rename_i he
    rw [he]
    exact b
  · contradiction

theorem early_lead : ∃ ts, Both lead.val openingWords ts ∧ Stream ts ∧ Before ts := by
  have g : check (fun ts => start ts && decide (Before ts)) lead.val openingWords = true :=
    by decide +kernel
  obtain ⟨ts,hb,he⟩ := (check_iff _ _ _ start_source).mp g
  rw [Bool.and_eq_true,start_iff,decide_eq_true_eq] at he
  exact ⟨_,hb,he⟩

theorem finish_header {zs : Chars} {c : Source.Toks}
    (early : Rich Before xs a) (late : Rich (Last hd) ys b) (fn : Rich First zs c) :
    Front hd (join (join (join lead.val xs) ys) zs) (((openingWords ++ a) ++ b) ++ c) := by
  obtain ⟨_,ho,so,bo⟩ := early_lead
  obtain ⟨_,hx,px,bx⟩ := early
  obtain ⟨_,hy,py,by'⟩ := late
  obtain ⟨_,hz,pz,bz⟩ := fn
  refine ⟨_,((ho.join hx).join hy).join hz,
    stream_append (stream_append (stream_append so px) py) pz,
    last_more (last_append (before_append bo bx) by') bz.1,?_⟩
  obtain ⟨t,ht,he⟩ := bz.2
  unfold code
  rw [List.filter_append]
  exact ⟨t,List.mem_append_right _ ht,he⟩

#assert_axioms rich [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_header [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
