import Midfall.Compiler.Coverage.SyntaxScan

/-! Switch cases keep their labels, and the default block shares the same lexical environment. -/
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

variable {d : Nat} {e : E} {bs : Inline.Cases} {opt : Option Body}

def branches (d : Nat) (cs : Table) (sh : Names) (bs : Inline.Cases) :=
  bs.map fun p => (p.1,(inlineScan d cs sh p.2).blks)

theorem rezip (d : Nat) (cs : Table) (sh : Names) (bs : Inline.Cases) :
    ((bs.map Prod.fst).zip
      ((bs.map fun p => inlineScan d cs sh p.2).map Inline.SRes.blks)) =
    branches d cs sh bs := by
  unfold branches
  induction bs with
  | nil => rfl
  | cons p bs ih => simp only [List.map_cons,List.zip_cons_cons,ih]

theorem switches (ih : Nested d a) (h : Bridge a γ δ) (hl : Local sh)
    (hs : line (region d a) a γ (.switch e bs opt) = true) :
    LineCheck d δ sh (.switch e bs opt) := by
  simp only [line,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
  obtain ⟨⟨⟨he,hp⟩,hc⟩,ho⟩ := hs
  have ha (p) (hy : p ∈ bs) := ih h hl (hc p hy)
  have hd := ih h hl ho
  have hz : Inline.anyEx (bs.map (fun p => inlineScan d δ.constants sh p.2)) = false := by
    simp only [Inline.anyEx,List.any_map,List.any_eq_false,Function.comp_apply]
    exact fun p hy => Bool.eq_false_iff.mp (ha p hy).done
  have hb : (bs.zip (branches d δ.constants sh bs)).all
      (fun p => p.1.1 == p.2.1 && regionCheck d δ p.1.2 p.2.2) = true := by
    refine zipped bs ?_
    intro p hy
    simp only [beq_self_eq_true,Bool.true_and]
    exact (ha p hy).ok
  have hn : bs.length = (branches d δ.constants sh bs).length := by simp [branches]
  refine ⟨rfl,?_,?_⟩
  · cases opt with
    | none => exact Bool.or_eq_false_iff.mpr ⟨hz,rfl⟩
    | some b => exact Bool.or_eq_false_iff.mpr ⟨hz,hd.done⟩
  · cases opt with
    | none =>
      have hd' := hd.ok
      have hn' : (inlineScan d δ.constants sh []).blks = [] := by cases d <;> rfl
      simp only [Option.getD_none,hn'] at hd'
      simp only [step,Inline.inlineStmtStep,lineCheck,rezip,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨use h hl he,⟨hp,hn,True.intro⟩⟩,hb⟩,hd'⟩
    | some b =>
      simp only [step,Inline.inlineStmtStep,lineCheck,rezip,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨⟨use h hl he,⟨hp,hn,rfl⟩⟩,hb⟩,hd.ok⟩

#assert_axioms switches [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
