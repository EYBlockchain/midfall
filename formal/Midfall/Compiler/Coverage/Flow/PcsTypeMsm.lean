import Midfall.Compiler.Coverage.Flow.PcsTypeValue

/-! Final scalar selection and memory-copy operations preserve the scope. -/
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

open PcsCode (finalPass)

theorem FinalEnv.weaken (h : FinalEnv e n i) (hh : i ≤ j) : FinalEnv e n j :=
  ⟨h.value,h.split,h.scale,h.power,fun _ hj => h.fresh _ (hh.trans hj)⟩

theorem x1 (hd : d+2 < 64) (hi : i < 2000) :
    Check e d 1 (if i == 0 then ylit 1 else x1Pow i) := by
  split
  · exact number (by omega) (by decide)
  · exact op11 (by omega) rfl (op21 (by omega) rfl (constant (by omega) (by decide +kernel))
      (number (by omega) (offset (by omega))))

theorem scalar (h : FinalEnv e n k) (hi : i < 2000) (hj : j < n) (hd : d+3 < 64) :
    Check e d 1 (pcsFinalMsmScalar j i) := by
  unfold pcsFinalMsmScalar
  dsimp only
  split
  · exact x1 (by omega) hi
  next h' =>
    have hj' : j ≠ 0 := by simpa using h'
    have ht := h.power j (by omega) hj.le
    split
    · exact named (by omega) (by decide) ht
    next he =>
      refine op31 (by omega) rfl ?_ (named (by omega) (by decide) ht) (outer (by omega) (by decide))
      simpa only [ite_eq_right he] using (x1 (e := e) (d := d+1) (by omega) hi)

theorem pair (hp : p + g1Bytes < 2^256) (hx : Check e 1 1 x) (hy : Check e 1 1 y) :
    Step d e (pcsMsmPair p x y) e :=
  Step.cons (Step.run (op30 (by decide) rfl (number (by decide) (by omega))
    hx (number (by decide) (by decide))))
    (Step.run (op20 (by decide) rfl (number (by decide) hp) hy))

theorem track {α : Type} {f : Cursor → α → Cursor} {P : Cursor → Prop} {xs : List α}
    (hg : ∀ b x, b.1 ≤ (f b x).1) (hs : P acc) (hw : (xs.foldl f acc).1 ≤ 2^64)
    (h : ∀ b, P b → ∀ x ∈ xs, (f b x).1 ≤ 2^64 → P (f b x)) : P (xs.foldl f acc) := by
  induction xs generalizing acc with
  | nil => exact hs
  | cons x xs ih =>
    exact ih (h _ hs x List.mem_cons_self ((PcsText.growth hg xs _).trans hw)) hw
      (fun b e y hy => h b e y (List.mem_cons_of_mem _ hy))

theorem limb (hw : w.pcsFinalMsmScratchMptr ≤ 2^240) (hk : acc.1 ≤ 2^64) (hi : i < 136)
    (hc : e.tags "lin_cur_scalar_" k) (hx : "lin_x_split" ∈ e.fixed)
    (hs : Step d e acc.2 e) :
    Step d e (PcsCode.limb m (finalPass w) (numbered "lin_cur_scalar_" k) acc i).2 e := by
  have he : Step d e (pcsMsmPair (addr w.pcsFinalMsmScratchMptr acc.1)
      (yop Op.add [yvar "QUOTIENT_LIMB_COMMS_MPTR_BASE",ylit (i * g1Bytes)])
      (yvar (numbered "lin_cur_scalar_" k))) e :=
    pair (PcsText.addrFits hw hk)
      (op21 (by decide) rfl (constant (by decide) (by decide +kernel))
        (number (by decide) (by change i * 128 < _; omega)))
      (named (by decide) (by decide) hc)
  simp only [PcsCode.limb]
  split
  · exact (hs.append he).append (Step.setId (by decide) hc
      (op31 (by decide) rfl (named (by decide) (by decide) hc) (fixed (by decide) hx)
        (outer (by decide) (by decide))))
  · exact hs.append he

#assert_axioms limb [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
