import Midfall.Compiler.Coverage.Flow.PcsTypeEvaluation

/-! Scope of the double-indirect table loop and all evaluation blocks. -/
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

variable {a a' : CommitmentEntry} {es : List CommitmentEntry} {o : Nat}
open PcsCode (Shape)

theorem staged (hn : n ≤ 2000) :
    Step 60 (rollInner n) ((List.range n).map PcsCode.staged) (rollInner n) := by
  have he : (rollInner n).fixed = ["pow","i","eval_p","pow_p"] := rfl
  have hv : "eval_p" ∈ (rollInner n).fixed := he.symm ▸ (by decide : "eval_p" ∈ ["pow","i","eval_p","pow_p"])
  apply Step.map
  intro i hi
  have hi' := List.mem_range.mp hi
  have h : (rollInner n).tags "q_eval_set_" i := evalLive hi'
  refine foldAt h (op11 (by decide) rfl (op11 (by decide) rfl ?_))
    (fixed (by decide) List.mem_cons_self)
  unfold PcsCode.cursor
  split
  · exact fixed (by decide) hv
  · exact op21 (by decide) rfl (fixed (by decide) hv)
      (number (by decide) (offset (by omega)))

theorem rollBody (hn : n ≤ 2000) :
    Step 60 (rollCounter n) (PcsCode.rollBody n) (rollInner n) := by
  have h0 : Static (rollCounter n).fixed "pow" := by
    change Static ["i","eval_p","pow_p"] "pow"; decide +kernel
  have h1 : "pow_p" ∈ (rollCounter n).fixed := by change _ ∈ ["i","eval_p","pow_p"]; decide
  have h2 : "pow_p" ∈ (rollInner n).fixed := List.mem_cons_of_mem _ h1
  have h3 : "eval_p" ∈ (rollInner n).fixed := by change _ ∈ ["pow","i","eval_p","pow_p"]; decide
  exact ((Step.bind h0 (op11 (by decide) rfl (fixed (by decide) h1))).append (staged hn)).append
    ((increment h2 (by decide) (by decide)).cons (increment h3 (by decide) (offset (by omega))))

theorem rolled (hp : p ≤ 2^240) (hn : n ≤ 2000) (hk : k ≤ 2000) :
    Step 61 (evalEnv n) (PcsCode.rolled p n k) (rollEnv n) := by
  have h0 : Static (evalEnv n).fixed "pow_p" := by change Static [] _; decide +kernel
  have h1 : Static ((evalEnv n).add "pow_p").fixed "eval_p" := by
    change Static ["pow_p"] _; decide +kernel
  have h2 : Static (rollEnv n).fixed "i" := by change Static ["eval_p","pow_p"] _; decide +kernel
  refine Step.cons (Step.bind h0 ?_)
    (Step.cons (Step.bind h1 ?_) (loop h2 (by decide) (by omega) (rollBody hn)))
  · exact op21 (by decide) rfl (constant (by decide) (by decide +kernel))
      (number (by decide) (by decide))
  · exact op21 (by decide) rfl (number (by decide) (by omega)) (number (by decide) (offset (by omega)))

theorem block3 (h : PcsCode.Shape p o a es) :
    region 62 table main (PcsCode.block3 p o a es) = true := by
  have hs := seed (d := 61) a.evals (h.words _ List.mem_cons_self)
  simp only [PcsCode.block3]
  split
  · exact ((((stage h).append hs).append (rolled h.source h.size h.count)).append
      (stores h.offset h.size (fun _ hi => evalLive hi))).main
  · exact ((hs.append (straight h)).append (stores h.offset h.size (fun _ hi => evalLive hi))).main

theorem evaluations {m : ConstraintSystemMeta} {dat : Data} {w : VerifierMemoryLayout}
    (h : PcsText.Ready m dat w sets bs)
    (hb : b ∈ PcsText.slots sets w.pcsQEvalSourceTableMptr bs) :
    region 62 table main b = true := by
  obtain ⟨⟨i,es⟩,hi,rfl⟩ := List.mem_map.mp hb
  obtain ⟨a,as,rfl,hg⟩ := PcsCode.shape h hi
  dsimp only
  rw [PcsCode.block3_eq]
  exact block3 hg

#assert_axioms evaluations [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
