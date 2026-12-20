import Midfall.Compiler.Coverage.Flow.PcsTypeFinal

/-! Pairing preparation and the complete PCS block list are well-scoped. -/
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

theorem mul (hp : p < 2^256) :
    Step 61 Env.start [PcsCode.invoke (yvar "G1MSM_GAS_1PAIR") 0x0c p g1MsmPairBytes (ylit p)]
      Env.start :=
  invoke (d := 60) (constant (by decide) (by decide +kernel)) (by decide) hp (by decide)
    (number (by decide) hp)

theorem add (hp : p < 2^256) :
    Step 61 Env.start [PcsCode.invoke (yvar "G1ADD_GAS") 0x0b p g1AddInputBytes (ylit p)]
      Env.start :=
  invoke (d := 60) (constant (by decide) (by decide +kernel)) (by decide) hp (by decide)
    (number (by decide) hp)

theorem copy (hx : Check Env.start 1 1 x) (hy : Check Env.start 1 1 y) :
    Step 61 Env.start [yexpr (yop Op.mcopy [x,y,ylit g1Bytes])] Env.start :=
  Step.run (op30 (by decide) rfl hx hy (number (by decide) (by decide)))

theorem pairing (hp : p ≤ 2^240) : region 62 table main (pcsBlock6Ast p) = true := by
  have hp' : p < 2^256 := by omega
  have hb : p + g1Bytes < 2^256 := by change p + 128 < _; omega
  have hs : p + g1AddInputBytes < 2^256 := by change p + 256 < _; omega
  apply Step.main (e := Env.start)
  refine Step.cons (copy ?_ ?_) (Step.cons (copy (number (by decide) hp') ?_)
    (Step.cons (Step.run (op20 (by decide) rfl (number (by decide) hb)
      (subtract (by decide) (number (by decide) (by decide)) (op11 (by decide) rfl ?_))))
    (Step.cons (mul hp') (Step.cons (copy (number (by decide) hb) ?_)
    (Step.cons (add hp') (Step.cons (copy (number (by decide) hb) ?_)
    (Step.cons (Step.run (op20 (by decide) rfl (number (by decide) hs)
      (op11 (by decide) rfl ?_))) (Step.cons (mul hb) (Step.cons (add hp')
    (copy ?_ (number (by decide) hp')))))))))))
  all_goals exact constant (by decide) (by decide +kernel)

theorem checked (h : PcsText.Ready m dat w sets bs) (hl : 0 < linearizationTermCount m)
    (tr : Bool) : ∀ b ∈ PcsCode.blocks m dat w sets bs tr, region 62 table main b = true := by
  intro block hb
  simp only [PcsCode.blocks,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with ((rfl|rfl)|hb)|rfl|rfl|rfl
  · exact walk h.planned.indexed
  · exact powers h.planned.memory.2.powers tr
  · exact evaluations h hb
  · exact interpolation h.planned.indexed
  · exact final h hl tr
  · exact pairing h.scratch

#assert_axioms checked [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
