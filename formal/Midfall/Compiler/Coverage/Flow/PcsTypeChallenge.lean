import Midfall.Compiler.Coverage.Flow.PcsTypeInterpolation

/-! Final MSM scope for the two challenge-truncation branches. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

open PcsCode (Cursor addr)
variable {m : ConstraintSystemMeta} {dat : Data} {w : VerifierMemoryLayout}
    {tr : Bool} {q cur : String} {acc : Cursor} {es : List CommitmentEntry} {cmt : CommitmentEntry}

def headNames : Names := ["Q_EVAL_CPTR","lin_one_minus_x_n","lin_x_split","x4"]
def headEnv : Env := ⟨headNames,empty⟩

theorem head : Step d Env.start PcsCode.head headEnv :=
  Step.cons (Step.bind (by decide +kernel) (op11 (by decide) rfl
    (constant (by decide) (by decide +kernel))))
  (Step.cons (Step.bind (by decide +kernel) (op11 (by decide) rfl
    (constant (by decide) (by decide +kernel))))
  (Step.cons (Step.bind (by decide +kernel) (op11 (by decide) rfl
    (op21 (by decide) rfl (constant (by decide) (by decide +kernel))
      (number (by decide) (by decide)))))
    (Step.bind (by decide +kernel) (op11 (by decide) rfl
      (constant (by decide) (by decide +kernel))))))

def xEnv (tr : Bool) (i : Nat) : Env :=
  ⟨if tr then "x4_pow_full" :: headNames else headNames,
   fun t j => t = "x4_pow_" ∧ j ≤ i ∧ (tr = false ∨ 0 < j)⟩

theorem xNext (tr : Bool) (i : Nat) :
    xEnv tr (i+1) = (xEnv tr i).put "x4_pow_" (i+1) := by
  unfold xEnv Env.put mark
  congr 1
  funext t j
  apply propext
  grind

theorem xStart (tr : Bool) :
    Step d headEnv
      (if tr then [ylet "x4_pow_full" (ylit 1)] else [ylet "x4_pow_0" (ylit 1)]) (xEnv tr 0) := by
  cases tr
  · have he : xEnv false 0 = headEnv.put "x4_pow_" 0 := by
      simp only [xEnv,Bool.false_eq_true,ite_false,headEnv,Env.put]
      congr 1
      funext t j
      simp [mark,empty]
    rw [he]
    exact Step.put (s := "x4_pow_") (i := 0) (by decide) id (number (by decide) (by decide))
  · have he : xEnv true 0 = headEnv.add "x4_pow_full" := by
      simp only [xEnv,ite_true,headEnv,Env.add]
      congr 1
      funext t j
      simp [empty]
    rw [he]
    exact Step.bind (by decide +kernel) (number (by decide) (by decide))

theorem xPowers (n : Nat) (tr : Bool) :
    Step d headEnv (pcsX4PowersAst n tr) (xEnv tr n) := by
  apply Step.append (xStart tr)
  apply Step.range (xEnv tr)
  intro i _
  have hf : ¬(xEnv tr i).tags "x4_pow_" (i+1) := by simp [xEnv]
  have hx : "x4" ∈ (xEnv tr i).fixed := by
    cases tr
    · change _ ∈ headNames; decide
    · change _ ∈ "x4_pow_full" :: headNames; decide
  rw [xNext]
  cases tr
  · exact Step.put (by decide) hf
      (op31 (by decide) rfl (named (by decide) (by decide) ⟨rfl,by omega,Or.inl rfl⟩)
        (fixed (by decide) hx) (outer (by decide) (by decide)))
  · exact Step.cons
      (Step.assign (.fix List.mem_cons_self) (by decide)
        (op31 (by decide) rfl (fixed (by decide) List.mem_cons_self)
          (fixed (by decide) hx) (outer (by decide) (by decide))))
      (Step.put (by decide) hf (op21 (by decide) rfl (fixed (by decide) List.mem_cons_self)
        (mask (by decide))))

#assert_axioms xPowers [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
