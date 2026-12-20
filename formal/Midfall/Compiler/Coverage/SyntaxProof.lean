import Midfall.Compiler.Coverage.SyntaxLine

/-! Derive constant substitution, scope validity and fuel sufficiency for an arbitrary typed region. -/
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

variable {d : Nat}

theorem lift_seq (ih : Nested d a) (h : Bridge a γ δ) (hl : Local sh)
    (hs : seq d a γ b = true) : SeqCheck d δ sh b := by
  unfold seq at hs
  induction b generalizing γ δ sh with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons s b ind =>
    rw [spine,Bool.and_eq_true] at hs
    have hline := lift_line ih h hl hs.1
    have hnext := ind (h.after hline.safe) (hl.append hline.safe) hs.2
    have hc : (δ.after s).constants = δ.constants := by cases s <;> rfl
    have hdone := hnext.done
    have hok := hnext.ok
    rw [hc] at hdone hok
    refine ⟨?_,?_,?_⟩
    · rw [List.flatMap_cons]
      exact hline.safe.append hnext.safe
    · rw [scan_cons]
      exact Bool.or_eq_false_iff.mpr ⟨hline.done,hdone⟩
    · rw [scan_cons]
      simp only [spineCheck,Bool.and_eq_true]
      exact ⟨hline.ok,hok⟩

theorem nested (d : Nat) (a : Names) : Nested d a := by
  induction d with
  | zero =>
    intro _ _ _ _ _ _ hr
    cases hr
  | succ d ih =>
    intro γ δ sh b h hl hr
    rw [region_eq] at hr
    have hb := lift_seq ih (h.enter b) hl hr.2
    refine ⟨hb.safe,hb.done,?_⟩
    rw [regionCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨h.fresh hr.1,hb.ok⟩

theorem check (h : Bridge a γ δ) (hl : Local sh)
    (hr : region d a γ b = true) : Check d δ sh b :=
  nested d a h hl hr

theorem bridge_root (h : Supply a cs) (hl : Local xs) :
    Bridge a (.root [] xs) (.root cs xs) := by
  refine ⟨h,hl,fun _ hx => hx,?_,fun _ _ hx => hx,rfl,rfl,rfl⟩
  intro x hx
  simp [Ctx.root,Ctx.used,h.disjoint x hx]

theorem checked (h : Bridge a γ (.root cs xs)) (hc : Scope.Constants cs)
    (hx : xs = [] ∨ xs = ["vk"] ∨ xs = ["quotientEvaluator","vk"])
    (hr : region 64 a γ b = true) : checkedInline cs xs b = true := by
  have hb := check h (sh := []) rfl hr
  simp only [checkedInline,checkRegion,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨hb.done,⟨hc,hx⟩,hb.ok⟩

theorem clean (h : Supply a cs) (hc : Scope.Constants cs)
    (hr : region 64 a (.root [] []) b = true) : Scope.clean cs b = true :=
  checked (bridge_root h rfl) hc (.inl rfl) hr

theorem cut (h : Supply a cs) (hl : Local (b.flatMap boundOf)) : Source.cutSafe cs b = true := by
  rw [Source.cutSafe,List.all_eq_true]
  intro x hx
  simpa using h.disjoint x (hl.mem hx)

#assert_axioms lift_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms nested [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms clean [propext, Classical.choice, Quot.sound] native []
#assert_axioms cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
