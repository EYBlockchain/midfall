import Midfall.Compiler.Coverage.SyntaxPatchRemove
import Midfall.Compiler.Backend.Replace

/-! The zero-instance renderer changes exactly the upper bound in the first denominator sweep. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Patch
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Backend.Text (Prefix matchHead replaceLoop replaceChars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {ds new xs ys rest tail : Chars} {n k m : Nat}


variable {ctx : PartialCtx}

def key : Chars := "let mptr_end := add(mptr, ".toList
def tag (m : Nat) : Chars := key ++ (Text.hex (m*32) ++ [')'])

theorem line (m : Nat) : (Weights.endLine m).toList = tag m := by
  rw [Weights.endLine,String.toList_append,String.toList_append,Text.hex_eq,List.append_assoc]
  rfl

theorem line_positive (m : Nat) : Weights.endLine m ≠ "" := by
  intro h
  have hh := line m
  rw [h] at hh
  have he := congrArg List.head? hh
  contradiction

def before := (patched false).b.take ((patched false).b.length-key.length)
def after := (patched false).c.tail

theorem precut : (patched false).b = before ++ key := by kernel_rfl
theorem postcut : (patched false).c = ')' :: after := by kernel_rfl

theorem before_clean :
    Clear key (patched false).a = true ∧ Clear key before = true ∧ Clear key after = true :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem after_clean :
    Clear key (patched false).d = true ∧ Clear key (patched false).e = true ∧
    Clear key (patched false).f = true :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem window (k n m a b : Nat) :
    Swap (tag a) (tag b) ((patched false).render k n m a) ((patched false).render k n m b) := by
  have skip {xs} (hc : Clear key xs = true) : Swap (tag a) (tag b) xs xs :=
    Swap.clear hc _
  have number {xs} (hf : Far xs) : Swap (tag a) (tag b) xs xs := by
    change Swap ('l' :: _) _ _ _
    exact Swap.ignore hf (Or.inr (Or.inr (Or.inl rfl)))
  have tag_ok : Swap (tag a) (tag b) (tag a) (tag b) :=
    Swap.hit (by intro h;have he := congrArg List.head? h;contradiction)
  obtain ⟨ha,hb,hc⟩ := before_clean
  obtain ⟨hd,he,hf⟩ := after_clean
  have middle := number (Far.digits (by decide : 1 < 10) (by decide) k)
  have hexAt (x : Nat) := number (Far.hex (x*32))
  have h := (skip ha).compose (middle.compose ((skip hb).compose (tag_ok.compose
    ((skip hc).compose ((hexAt m).compose ((skip hd).compose ((hexAt n).compose
    ((skip he).compose ((hexAt m).compose (skip hf))))))))))
  simp only [Form.render,precut,postcut,tag,List.append_assoc,List.cons_append,List.nil_append] at h ⊢
  exact h

theorem repairFor (h : Envelope.Release ctx) :
    (Weights.repairFor ctx.numInstances ctx.numNegLagranges (renderLagrange ctx)).toList =
      (patched false).render ctx.k ctx.numInstances ctx.numNegLagranges
        (Weights.nodeCount ctx.numInstances ctx.numNegLagranges) := by
  rw [Weights.repairFor]
  split
  · rw [Text.replace _ _ _ (line_positive _),line,line,repaired h]
    exact (window _ _ _ _ _).apply
  · rename_i hn
    have hp := Nat.pos_of_ne_zero hn
    rw [← unbumped_pos hp (renderLagrange ctx),repaired h,Weights.nodeCount,max_eq_left hp]

#assert_axioms window [propext, Classical.choice, Quot.sound] native []
#assert_axioms repairFor [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Patch
