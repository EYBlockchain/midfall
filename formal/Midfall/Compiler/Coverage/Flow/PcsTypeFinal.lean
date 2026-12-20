import Midfall.Compiler.Coverage.Flow.PcsTypeGroups

/-! Closed final MSM and guarded precompile calls. -/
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

theorem checkSize : Step d e [PcsCode.checkSize] e :=
  Step.assign (.outer (by decide)) (by decide)
    (op21 (by decide) rfl (outer (by decide) (by decide))
      (op21 (by decide) rfl (op01 (by decide) rfl) (number (by decide) (by decide))))

theorem invoke (hx : Check e 1 1 x) (hi : i < 2^256) (hp : p < 2^256)
    (hk : k < 2^256) (hy : Check e 1 1 y) :
    Step (d+1) e [PcsCode.invoke x i p k y] e :=
  Step.cond (outer (by decide) (by decide))
    (Step.cons (Step.assign (.outer (by decide)) (by decide)
      (op61 (by decide) rfl hx (number (by decide) hi) (number (by decide) hp)
        (number (by decide) hk) hy (number (by decide) (by decide)))) checkSize)

theorem finalCall (hn : n ≤ 2^64) (hp : p ≤ 2^240) (hk : k ≤ 2^64) (hv : "v" ∈ e.fixed) :
    Step (d+1) e [PcsCode.invoke (ylit (Midfall.Yul.g1MsmGasPairs n)) 0x0c p k
      (yvar "FINAL_COM_MPTR"),PcsCode.storeV] e :=
  Step.cons (invoke (number (by decide) (Syntax.Limits.gas (n := n) (by omega)))
    (by decide) (by omega) (by omega) (constant (by decide) (by decide +kernel)))
    (Step.run (op20 (by decide) rfl (constant (by decide) (by decide +kernel)) (fixed (by decide) hv)))

theorem final (h : PcsText.Ready m dat w sets bs) (hl : 0 < linearizationTermCount m) (tr : Bool) :
    region 62 table main (PcsCode.final m dat w bs tr) = true := by
  obtain ⟨f,hf,hg⟩ := materialize (d := 61) h hl tr
  have hn : 0 < bs.length := h.planned.groups.size ▸ h.planned.positive
  have hh : bs.length ≤ 2000 := h.planned.groups.size ▸ h.planned.indexed.width
  obtain ⟨ha,hb⟩ := PcsText.smallFinal h.planned
  exact (((((head.append (xPowers _ tr)).append (vLines hn hh)).append hf).append
    (pair (PcsText.addrFits h.inputs.base (ready_size h))
      (constant (by decide) (by decide +kernel))
      (named (by decide) (by decide) (hg.power _ hn (Nat.le_refl _))))).append
      (finalCall (d := 60) ha h.inputs.base hb hg.value)).main

#assert_axioms final [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
