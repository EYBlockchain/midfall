import Midfall.Compiler.Backend.Region

/-!
Split scope validation at top-level statement boundaries. Both of the
existing environments are carried forward. One retains the active
variable names and one records shadowed constants.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope Midfall.Lowering Midfall.Lowering.Inline
open Source (Table Body Verifier)


structure Frame where
  context : Ctx
  hidden : Names

def initialFrame (v : Verifier) : Frame :=
  ⟨(Ctx.root v.head.constants ["vk"]).enter v.second,[]⟩

def Frame.after (g : Frame) (b : Body) : Frame :=
  ⟨g.context.afterAll b,g.hidden ++ b.flatMap boundOf⟩

theorem Frame.after_append (g : Frame) (a b : Body) :
    g.after (a ++ b) = (g.after a).after b := by
  simp only [after,Ctx.afterAll,List.foldl_append,List.flatMap_append,List.append_assoc]

theorem const_after (g : Ctx) (a : Body) : (g.afterAll a).constants = g.constants := by
  induction a generalizing g with
  | nil => rfl
  | cons x xs ih =>
    change ((g.after x).afterAll xs).constants = _
    rw [ih]
    cases x <;> rfl

theorem spine_append (rec : Ctx → Body → Body → Bool) (g : Ctx)
    (a a' b b' : Body) (len : a.length = a'.length) :
    spineCheck rec g (a ++ b) (a' ++ b') =
      (spineCheck rec g a a' && spineCheck rec (g.afterAll a) b b') := by
  induction a generalizing a' g with
  | nil =>
    have e : a' = [] := List.eq_nil_of_length_eq_zero len.symm
    subst a'
    rw [List.nil_append,List.nil_append,spineCheck.eq_1,Bool.true_and]
    rfl
  | cons x xs ih =>
    cases a' with
    | nil => contradiction
    | cons y ys =>
      rw [List.length_cons,List.length_cons] at len
      rw [List.cons_append,List.cons_append,spineCheck,spineCheck,
        ih _ _ (Nat.succ.inj len),Bool.and_assoc]
      rfl

theorem inline_length (fuel : Nat) (cs : Table) (sh : Names) (a : Body) :
    (inlineScan (fuel+1) cs sh a).blks.length = a.length := by
  induction a generalizing sh with
  | nil => rfl
  | cons x xs ih =>
    rw [show x::xs = [x] ++ xs from rfl,inlineScan_append,List.length_append,ih]
    rw [List.length_append]
    rfl

def chunk (g : Frame) (a : Body) :=
  spineCheck (regionCheck 63) g.context a (inlineScan 64 g.context.constants g.hidden a).blks

theorem chunk_append (g : Frame) (a b : Body) :
    chunk g (a ++ b) = (chunk g a && chunk (g.after a) b) := by
  unfold chunk
  rw [show 64 = 63 + 1 from rfl,inlineScan_append,spine_append]
  · simp only [Frame.after,const_after]
  · exact (inline_length _ _ _ _).symm

noncomputable def quickChunk : {f // chunk = f} :=
  ⟨_,by
    delta chunk regionCheck regionCheck._f spineCheck spineCheck._f lineCheck exprCheck
      Ctx.instDecidableFresh
    rw [fastRead.property,safe_eq]⟩


def prepStage (v : Source.Verifier) :=
  let cs := v.head.constants
  let b := v.first ++ Source.bindVk 0 ++ v.second
  Source.cutSafe cs b && !Inline.inlineExhaustedAt Inline.inlineFuel cs b &&
    !Inline.inlineExhaustedAt Inline.inlineFuel cs v.second &&
    decide ((Scope.Ctx.root cs ["vk"]).Fresh ((Scope.prototypes v.second).map Prod.fst))


noncomputable def quickPrep : {f // prepStage = f} :=
  ⟨_,by
    delta prepStage Scope.Ctx.instDecidableFresh
    rw [Lex.safe_eq]⟩


noncomputable def quickClean : {f // Scope.clean = f} :=
  ⟨_,by
    delta Scope.clean checkedInline
    rw [region.property]⟩

theorem staged (v : Verifier) (h : quickPrep.val v = true)
    (hp : quickClean.val v.head.constants v.probe = true)
    (hf : quickClean.val v.head.constants v.first = true)
    (hc : chunk (initialFrame v) v.second = true) : Source.wellScoped v = true := by
  rw [← quickPrep.property] at h
  rw [← quickClean.property] at hp hf
  simp only [prepStage,Bool.and_eq_true, Bool.not_eq_true'] at h
  have hcs : Constants v.head.constants := (Scope.clean_sound hp).table
  simp only [Source.wellScoped,Source.clean,Bool.and_eq_true,Bool.not_eq_true']
  refine ⟨⟨⟨⟨h.1.1.1,hp⟩,hf⟩,?_⟩,h.1.1.2⟩
  unfold Scope.main checkedInline
  simp only [checkRegion,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  refine ⟨h.1.2,⟨hcs,Or.inr (Or.inl True.intro)⟩,?_⟩
  rw [show inlineFuel = 63 + 1 from rfl,regionCheck.eq_2,Bool.and_eq_true]
  exact ⟨h.2,hc⟩

#assert_axioms quickChunk [propext, Classical.choice, Quot.sound] native []
#assert_axioms staged [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
