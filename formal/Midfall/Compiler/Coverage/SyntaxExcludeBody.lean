import Midfall.Compiler.Coverage.SyntaxExcluded

/-! Fresh binders and checked uses prevent a reserved name in any nested statement. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d n : Nat}

open Scope.Grammar (body statement expression arguments names assign braces)
variable {e : E} {f : String} {k : Nat}

def Excludes (x : String) (d : Nat) (a : Names) :=
  ∀ {γ : Ctx} {b : Body}, Kept x γ → region d a γ b = true →
    x ∉ body b ∧ x ∉ b.flatMap boundOf

theorem Kept.afterAll (hg : Kept x γ) (hs : x ∉ b.flatMap boundOf) :
    Kept x (γ.afterAll b) := by
  induction b generalizing γ with
  | nil => exact hg
  | cons s b ih =>
    rw [List.flatMap_cons,List.mem_append,not_or] at hs
    exact ih (hg.after hs.1) hs.2

theorem Reserved.cases (h : Reserved x) {bs : Cases}
    (valid : ∀ p ∈ bs, LiteralOK p.1) (hb : ∀ p ∈ bs, x ∉ body p.2) :
    x ∉ Scope.Grammar.cases bs := by
  induction bs with
  | nil => exact List.not_mem_nil
  | cons p bs ih =>
    obtain ⟨l,b⟩ := p
    have hl := h.literal (valid _ List.mem_cons_self)
    have hbr := h.braces (hb _ List.mem_cons_self)
    have ht := ih (fun p hp => valid p (List.mem_cons_of_mem _ hp))
      (fun p hp => hb p (List.mem_cons_of_mem _ hp))
    change x ≠ Scope.Grammar.literal l at hl
    change x ∉ Scope.Grammar.braces (body b) at hbr
    rcases h with rfl | rfl <;> simp [Scope.Grammar.cases,hl,hbr,ht]

theorem Reserved.assign (h : Reserved x) (hx : x ∉ xs) (he : x ∉ expression e) :
    x ∉ assign xs e := by
  have hs := h.names hx
  rcases h with rfl | rfl <;> simp [assign,hs,he]

theorem Reserved.line (h : Reserved x) (ha : x ∉ a) (ih : Excludes x d a)
    (hg : Kept x γ) (hs : line (region d a) a γ s = true) :
    x ∉ statement s ∧ x ∉ boundOf s := by
  cases s with
  | block b => exact ⟨h.braces (ih hg (b := b) hs).1,List.not_mem_nil⟩
  | funDef f ps rs b =>
    rw [Typing.line,Bool.and_eq_true,decide_eq_true_eq] at hs
    have hf := hg.call hs.1.2.1
    have hb := h.braces (ih (hg.fn hs.1.2.2) hs.2).1
    have hu := hg.free hs.1.2.2
    refine ⟨?_,hu⟩
    rw [List.mem_append,not_or] at hu
    have hp := h.names hu.1
    have hr := h.names hu.2
    rw [statement]
    split <;> rcases h with rfl | rfl <;> simp_all
  | letDecl xs v =>
    cases v with
    | none =>
      rw [Typing.line,decide_eq_true_eq] at hs
      have hu := hg.free hs.2
      have hn := h.names hu
      exact ⟨by rcases h with rfl | rfl <;> simp [statement,hn],hu⟩
    | some e =>
      rw [Typing.line,Bool.and_eq_true,decide_eq_true_eq] at hs
      have hu := hg.free hs.1.2
      have hn := h.assign hu (h.expr ha hg hs.2)
      exact ⟨by rcases h with rfl | rfl <;> simp [statement,hn],hu⟩
  | assign xs e =>
    rw [Typing.line,Bool.and_eq_true,decide_eq_true_eq] at hs
    have ht := hg.targets hs.1
    exact ⟨h.assign ht (h.expr ha hg hs.2),ht⟩
  | exprStmt e => exact ⟨h.expr ha hg (e := e) (k := 0) hs,List.not_mem_nil⟩
  | «cond» e b =>
    rw [Typing.line,Bool.and_eq_true] at hs
    have he := h.expr ha hg hs.1
    have hb := h.braces (ih hg hs.2).1
    exact ⟨by rcases h with rfl | rfl <;> simp [statement,he,hb],List.not_mem_nil⟩
  | «switch» e bs v =>
    simp only [Typing.line,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    obtain ⟨⟨⟨he,hf⟩,hw⟩,hv⟩ := hs
    have ht := h.expr ha hg he
    have hc := h.cases hf.2.2 (fun p hp => (ih hg (hw p hp)).1)
    have ho : x ∉ Scope.Grammar.otherwise v := by
      cases v with
      | none => exact List.not_mem_nil
      | some b =>
        rw [Option.getD_some] at hv
        have hb := h.braces (ih hg hv).1
        rcases h with rfl | rfl <;> simp [Scope.Grammar.otherwise,hb]
    exact ⟨by rcases h with rfl | rfl <;> simp [statement,ht,hc,ho],List.not_mem_nil⟩
  | «forLoop» i e p b =>
    simp only [Typing.line,Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨_,hi⟩,he⟩,hp⟩,hb⟩ := hs
    have wi := ih (hg.loop false true) hi
    have hg' := hg.afterAll wi.2
    have ti := h.braces wi.1
    have te := h.expr ha hg' he
    have tp := h.braces (ih (hg'.loop false false) hp).1
    have tb := h.braces (ih (hg'.loop true false) hb).1
    exact ⟨by rcases h with rfl | rfl <;> simp [statement,ti,te,tp,tb],List.not_mem_nil⟩
  | «break» | «continue» | «leave» => rcases h with rfl | rfl <;> simp [statement,boundOf]

theorem Reserved.seq (h : Reserved x) (ha : x ∉ a) (ih : Excludes x d a)
    (hg : Kept x γ) (hs : seq d a γ b = true) :
    x ∉ body b ∧ x ∉ b.flatMap boundOf := by
  unfold Typing.seq at hs
  induction b generalizing γ with
  | nil => exact ⟨List.not_mem_nil,List.not_mem_nil⟩
  | cons s b ind =>
    rw [spine,Bool.and_eq_true] at hs
    obtain ⟨u,v⟩ := h.line ha ih hg hs.1
    obtain ⟨w,z⟩ := ind (hg.after v) hs.2
    simp [body,u,v,w,z]

theorem Reserved.excludes (h : Reserved x) (ha : x ∉ a) (d : Nat) : Excludes x d a := by
  induction d with
  | zero => intro _ _ _ hs; cases hs
  | succ d ih =>
    intro γ b hg hs
    rw [region_eq] at hs
    exact h.seq ha ih (hg.enter hs.1) hs.2

#assert_axioms Kept.afterAll [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reserved.cases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reserved.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reserved.line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reserved.seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Reserved.excludes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
