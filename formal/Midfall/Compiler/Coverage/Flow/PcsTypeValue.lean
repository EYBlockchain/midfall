import Midfall.Compiler.Coverage.Flow.PcsTypeChallenge

/-! The evaluation aggregate uses positive x₄ powers and valid calldata byte offsets. -/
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

def vEnv (tr : Bool) (n : Nat) := (xEnv tr n).add "v"

theorem vRead (tr : Bool) (hi : 0 < i) (hj : i ≤ n) : (vEnv tr n).tags "x4_pow_" i :=
  ⟨rfl,hj,.inr hi⟩

theorem vStep (hv : "v" ∈ e.fixed) (hx : Check e 2 1 x) (hy : Check e 2 1 y) :
    Step d e [yset "v" (yop Op.addmod [yvar "v",yop Op.mulmod [x,y,yvar "r"],yvar "r"])] e :=
  Step.assign (.fix hv) (by decide) (op31 (by decide) rfl (fixed (by decide) hv)
    (op31 (by decide) rfl hx hy (outer (by decide) (by decide))) (outer (by decide) (by decide)))

theorem vStart (tr : Bool) (n : Nat) :
    Step d (xEnv tr n) [ylet "v" (yop Op.calldataload [yvar "Q_EVAL_CPTR"])] (vEnv tr n) := by
  have hf : Static (xEnv tr n).fixed "v" := by
    cases tr
    · change Static headNames _; decide +kernel
    · change Static ("x4_pow_full" :: headNames) _; decide +kernel
  have hp : "Q_EVAL_CPTR" ∈ (xEnv tr n).fixed := by
    cases tr
    · change _ ∈ headNames; decide
    · change _ ∈ "x4_pow_full" :: headNames; decide
  exact Step.bind hf (op11 (by decide) rfl (fixed (by decide) hp))

theorem pos_of_mem (hi : i ∈ (List.range n).drop 1) : 0 < i := by
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hi
  rw [List.getElem_drop,List.getElem_range]
  omega

theorem vLines (hn : 0 < n) (hk : n ≤ 2000) :
    Step d (xEnv tr n) (pcsVLinesAst n) (vEnv tr n) := by
  have hp : "Q_EVAL_CPTR" ∈ (vEnv tr n).fixed := by
    cases tr
    · change _ ∈ "v" :: headNames; decide
    · change _ ∈ "v" :: "x4_pow_full" :: headNames; decide
  refine Step.append (Step.append (vStart tr n) ?_) (vStep List.mem_cons_self
    (op11 (by decide) rfl (constant (by decide) (by decide +kernel)))
    (named (by decide) (by decide) (vRead tr hn (Nat.le_refl n))))
  apply Step.map
  intro i hi
  have hi' := List.mem_range.mp (List.mem_of_mem_drop hi)
  exact vStep List.mem_cons_self (proofEval (by decide) (hi'.trans_le hk) hp)
    (named (by decide) (by decide) (vRead tr (pos_of_mem hi) hi'.le))

structure FinalEnv (e : Env) (n k : Nat) : Prop where
  value : "v" ∈ e.fixed
  split : "lin_x_split" ∈ e.fixed
  scale : "lin_one_minus_x_n" ∈ e.fixed
  power : ∀ i, 0 < i → i ≤ n → e.tags "x4_pow_" i
  fresh : ∀ j, k ≤ j → ¬e.tags "lin_query_scalar_" j ∧ ¬e.tags "lin_cur_scalar_" j

theorem vReady (tr : Bool) (n : Nat) : FinalEnv (vEnv tr n) n 0 := by
  refine ⟨List.mem_cons_self,?_,?_,fun _ => vRead tr,?_⟩
  · cases tr
    · change _ ∈ "v" :: headNames; decide
    · change _ ∈ "v" :: "x4_pow_full" :: headNames; decide
  · cases tr
    · change _ ∈ "v" :: headNames; decide
    · change _ ∈ "v" :: "x4_pow_full" :: headNames; decide
  · intro j _; simp [vEnv,xEnv,Env.add]

#assert_axioms vLines [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
