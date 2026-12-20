import Midfall.Compiler.Scope.Clean

/-! Positive executable results give derivations in the independent
lexical relation, including every unexecuted branch. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

variable {γ : Ctx} {k fuel : Nat} {e t : E} {s u : S} {a b : Body}

variable {rec : Ctx → Body → Body → Bool}
  {cs : Table} {vars : Names}

theorem line_sound (ih : ∀ {δ a b}, rec δ a b = true → Region δ a b)
    (ok : lineCheck rec γ s u = true) : Line γ s u := by
  unfold lineCheck at ok
  split at ok <;> (try simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    beq_iff_eq] at ok)
  · exact .block (ih ok)
  · obtain ⟨⟨rfl,rfl,rfl,ha,hf,hx⟩,hb⟩ := ok
    exact .function ha hf hx (ih hb)
  · obtain ⟨rfl,hn,hx⟩ := ok
    exact .zero hn hx
  · obtain ⟨⟨rfl,hn,hx⟩,hr⟩ := ok
    exact .init hn hx (read_sound hr)
  · obtain ⟨⟨rfl,hw⟩,hr⟩ := ok
    exact .assign hw (read_sound hr)
  · exact .cond (read_sound ok.1) (ih ok.2)
  · obtain ⟨⟨⟨hr,hl,hs,hp⟩,hc⟩,hd⟩ := ok
    exact .switch (read_sound hr) hl hs (fun p h => (hc p h).1)
      (fun p h => ih (hc p h).2) hp (ih hd)
  · obtain ⟨⟨⟨⟨hf,hi⟩,hr⟩,hp⟩,hb⟩ := ok
    exact .loop hf (ih hi) (read_sound hr) (ih hp) (ih hb)
  · exact .effect (read_sound ok)
  · exact .exit ok
  · exact .next ok
  · exact .leave ok
  · contradiction

theorem spine_sound (ih : ∀ {δ a b}, rec δ a b = true → Region δ a b)
    (ok : spineCheck rec γ a b = true) : Spine γ a b := by
  induction a generalizing b γ with
  | nil => cases b <;> first | exact .nil | contradiction
  | cons s a rest =>
    cases b
    · contradiction
    rw [spineCheck,Bool.and_eq_true] at ok
    exact .cons (line_sound ih ok.1) (rest ok.2)

theorem region_sound (ok : regionCheck fuel γ a b = true) : Region γ a b := by
  induction fuel generalizing γ a b with
  | zero => contradiction
  | succ n ih =>
    rw [regionCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    exact .block ok.1 (spine_sound (fun {_ _ _} => ih) ok.2)

structure Resolved (cs : Table) (vars : Names) (a b : Body) : Prop where
  table : Constants cs
  locals : vars = [] ∨ vars = ["vk"] ∨ vars = ["quotientEvaluator","vk"]
  derivation : Region (.root cs vars) a b

theorem checkRegion_sound (ok : checkRegion cs vars a b = true) : Resolved cs vars a b := by
  rw [checkRegion,Bool.and_eq_true,decide_eq_true_eq] at ok
  exact ⟨ok.1.1,ok.1.2,region_sound ok.2⟩

structure Inlined (cs : Table) (vars : Names) (b : Body) : Prop
    extends Resolved cs vars b (Inline.inlineContractConstants cs b) where
  complete : Inline.inlineExhaustedAt Inline.inlineFuel cs b = false

theorem checkedInline_sound (ok : checkedInline cs vars b = true) : Inlined cs vars b := by
  simp only [checkedInline,Bool.and_eq_true,Bool.not_eq_true'] at ok
  exact ⟨checkRegion_sound ok.2,ok.1⟩

theorem clean_sound (ok : clean cs b = true) : Inlined cs [] b := checkedInline_sound ok
theorem main_sound (ok : main cs b = true) : Inlined cs ["vk"] b := checkedInline_sound ok

#assert_axioms line_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms spine_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms region_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkRegion_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms clean_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms main_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

