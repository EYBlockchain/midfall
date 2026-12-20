import Midfall.Compiler.Coverage.SyntaxHelperScope

/-! Composable scope obligations for each top-level section. Bindings and inline depth follow the actual scan. -/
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

open Inline (inlineStmtStep stepAcc initAcc resetAcc)
variable {c : Body} {d : Nat}

theorem exhausted_append (d : Nat) (cs : Table) (sh : Names) (b c : Body) :
    (inlineScan (d+1) cs sh (b ++ c)).exhausted =
      ((inlineScan (d+1) cs sh b).exhausted ||
        (inlineScan (d+1) cs (sh ++ b.flatMap boundOf) c).exhausted) := by
  rw [inlineScan,inlineScan,inlineScan,Inline.inlineStep_eq_foldl,
    Inline.inlineStep_eq_foldl,Inline.inlineStep_eq_foldl,List.foldl_append]
  rw [exhausted _ _ c,Inline.resetAcc_eq,Inline.foldl_stepAcc_sh]
  rfl

def Chunk (δ : Ctx) (b : Body) := ∀ sh, Local sh → SeqCheck 63 δ sh b

theorem Chunk.of_seq (h : Bridge a γ δ) (hs : seq 63 a γ b = true) : Chunk δ b :=
  fun _ hl => lift_seq (nested 63 a) h hl hs

theorem Chunk.append (h : Chunk δ b) (h' : Chunk (δ.afterAll b) c) : Chunk δ (b ++ c) := by
  intro sh hl
  have hb := h sh hl
  have hc := h' _ (hl.append hb.safe)
  have he := hc.done
  have hn := hc.ok
  rw [Lex.const_after] at he hn
  refine ⟨?_,?_,?_⟩
  · rw [List.flatMap_append]
    exact hb.safe.append hc.safe
  · rw [exhausted_append,hb.done,he]; rfl
  · rw [Inline.inlineScan_append,Lex.spine_append _ _ _ _ _ _
      (Lex.inline_length ..).symm,Bool.and_eq_true]
    exact ⟨hb.ok,hn⟩

theorem Chunk.nil (δ : Ctx) : Chunk δ [] := fun _ _ => ⟨rfl,rfl,rfl⟩

theorem Chunk.safe (h : Chunk δ b) : Local (b.flatMap boundOf) := (h [] rfl).safe

theorem Chunk.exhaustion (h : Chunk δ b) (hl : Local sh) :
    (inlineScan 64 δ.constants sh b).exhausted = false := (h sh hl).done

theorem Chunk.region (hf : γ.Fresh ((prototypes b).map Prod.fst))
    (h : Chunk (γ.enter b) b) : Check 64 γ [] b := by
  have hh := h [] rfl
  refine ⟨hh.safe,hh.done,?_⟩
  rw [show 64 = 63+1 by rfl,regionCheck,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hf,hh.ok⟩

theorem Chunk.checked (hc : Scope.Constants cs)
    (hx : xs = [] ∨ xs = ["vk"] ∨ xs = ["quotientEvaluator","vk"])
    (hf : (Ctx.root cs xs).Fresh ((prototypes b).map Prod.fst))
    (h : Chunk ((Ctx.root cs xs).enter b) b) : checkedInline cs xs b = true := by
  have hh := Chunk.region hf h
  simp only [checkedInline,checkRegion,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  exact ⟨hh.done,⟨hc,hx⟩,hh.ok⟩

theorem afterAll_append (δ : Ctx) (b c : Body) :
    δ.afterAll (b ++ c) = (δ.afterAll b).afterAll c := by
  simp only [Ctx.afterAll,List.foldl_append]

def decl : S → Names
  | .letDecl xs _ => xs
  | _ => []

def declared : Body → Names
  | [] => []
  | t :: b => declared b ++ decl t

theorem declared_append (b c : Body) :
    declared (b ++ c) = declared c ++ declared b := by
  induction b with
  | nil => simp [declared]
  | cons t b ih => rw [List.cons_append,declared,ih,List.append_assoc,declared]

theorem declared_after (δ : Ctx) (b : Body) :
    δ.afterAll b = {δ with vars := declared b ++ δ.vars} := by
  induction b generalizing δ with
  | nil => rfl
  | cons t b ih =>
    change (δ.after t).afterAll b = _
    rw [ih,declared,List.append_assoc]
    cases t <;> simp [Ctx.after,decl]

theorem after_none (δ : Ctx) (h : declared b = []) : δ.afterAll b = δ := by
  rw [declared_after,h,List.nil_append]

theorem prototypes_append (b c : Body) :
    prototypes (b ++ c) = prototypes b ++ prototypes c := List.filterMap_append

#assert_axioms Chunk.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Chunk.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms declared_after [propext] native []
#assert_axioms prototypes_append [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
