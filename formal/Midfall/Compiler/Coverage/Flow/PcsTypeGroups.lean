import Midfall.Compiler.Coverage.Flow.PcsTypeFold

/-! The entire final MSM construction preserves the Horner accumulator and positive x₄ powers. -/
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

theorem group (h : PcsText.Inputs m dat w) (hl : 0 < linearizationTermCount m)
    (hs : Tracked d e n acc) (he : es.length ≤ 2000) (hj : j < n)
    (hr : PcsText.Bases es) (hk : (PcsCode.group m dat (finalPass w) acc (j,es)).1 ≤ 2^64) :
    Tracked d e n (PcsCode.group m dat (finalPass w) acc (j,es)) := by
  refine track (P := Tracked d e n) ?_ hs hk ?_
  · intro b c
    rw [PcsCode.step_cursor]
    exact Nat.le_add_right _ _
  · rintro b hab ⟨i,c⟩ hi hk'
    have hu : i < es.length := List.mem_range.mp (List.of_mem_zip hi).1
    exact step h hl hab (hu.trans_le he) hj (hr _ (List.of_mem_zip hi).2) hk'

theorem ready_size (h : PcsText.Ready m dat w sets bs) :
    (PcsCode.materialize m dat w bs).1 ≤ 2^64 := by
  have := (PcsText.smallFinal h.planned).1
  have := PcsCode.total m dat w bs
  omega

theorem materialize (h : PcsText.Ready m dat w sets bs) (hl : 0 < linearizationTermCount m)
    (tr : Bool) : Tracked d (vEnv tr bs.length) bs.length (PcsCode.materialize m dat w bs) := by
  refine track (P := Tracked d (vEnv tr bs.length) bs.length) ?_
    ⟨_,.nil,vReady tr _⟩ (ready_size h) ?_
  · intro b row
    refine PcsText.growth ?_ _ _
    intro a t
    rw [PcsCode.step_cursor]
    exact Nat.le_add_right _ _
  · rintro b hab ⟨j,es⟩ hj hk'
    have he : es ∈ bs := (List.of_mem_zip hj).2
    exact group h.inputs hl hab (h.planned.groups.limits h.planned.indexed he).2
      (List.mem_range.mp (List.of_mem_zip hj).1) (h.points es he) hk'

#assert_axioms materialize [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
