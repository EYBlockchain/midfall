import Midfall.Compiler.Coverage.Flow.PcsTypeMsm

/-! The linearized MSM expansion leaves all surrounding names intact. -/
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

theorem selected (hw : w.pcsFinalMsmScratchMptr ≤ 2^240) (hk : acc.1 ≤ 2^64) (hi : i < 136)
    (hr : Readable (dat.fixedComms.getD j g1Identity).base.value)
    (hq : e.tags "lin_query_scalar_" k) (hs : Step d e acc.2 e) :
    Step d e (PcsCode.selected dat (finalPass w) (numbered "lin_query_scalar_" k) acc (i,j)).2 e :=
  hs.append (pair (PcsText.addrFits hw hk) (pointer (by decide) hr)
    (op31 (by decide) rfl (named (by decide) (by decide) hq)
      (op11 (by decide) rfl (op21 (by decide) rfl (constant (by decide) (by decide +kernel))
        (number (by decide) (offset (by omega))))) (outer (by decide) (by decide))))

def query (k : Nat) := numbered "lin_query_scalar_" k
def current (k : Nat) := numbered "lin_cur_scalar_" k

theorem expansion (h : PcsText.Inputs m dat w) (he : k + linearizationTermCount m ≤ 2^64)
    (hq : e.tags "lin_query_scalar_" k) (hc : e.tags "lin_cur_scalar_" k)
    (hx : "lin_x_split" ∈ e.fixed) :
    Step d e (PcsCode.expansion m dat (finalPass w) k (query k) (current k)).2 e := by
  let bl := PcsCode.limb m (finalPass w) (current k)
  let lb := (List.range m.numQuotients).foldl bl (k,[])
  have count : lb.1 = k + m.numQuotients := by
    unfold lb bl
    rw [PcsCode.counted (PcsText.limb_cursor m w (current k)),List.length_range]
  unfold linearizationTermCount at he
  obtain ⟨hq',hc'⟩ := h.limbs
  have hs : Step d e lb.2 e := by
    refine track (P := fun st => Step d e st.2 e) (f := bl) (xs := List.range m.numQuotients)
      (acc := (k,[])) (fun b _ => by unfold bl; rw [PcsText.limb_cursor]; exact Nat.le_succ _)
      .nil (show lb.1 ≤ _ by omega) ?_
    intro b hab i hi hb
    have := List.mem_range.mp hi
    unfold bl at hb
    rw [PcsText.limb_cursor] at hb
    exact limb h.base (by omega) (by omega) hc hx hab
  let bc := PcsCode.selected dat (finalPass w) (query k)
  have ht : Step d e ((enumIdx m.simpleSelectorCols).foldl bc (lb.1,[])).2 e := by
    refine track (P := fun st => Step d e st.2 e) (f := bc) (xs := enumIdx m.simpleSelectorCols)
      (acc := (lb.1,[])) (fun b _ => Nat.le_succ b.1) .nil ?_ ?_
    · rw [PcsCode.counted (f := bc) (fun _ _ => rfl)]
      simpa [enumIdx,count,Nat.add_assoc] using he
    · rintro b hab ⟨i,j⟩ hij hb
      have hi : i < m.simpleSelectorCols.length := List.mem_range.mp (List.of_mem_zip hij).1
      have hj := h.cols j (List.of_mem_zip hij).2
      exact selected h.base ((Nat.le_succ _).trans hb) (by omega)
        (h.fixed _ (PcsText.getD_mem _ hj)) hq hab
  exact hs.append ht

#assert_axioms expansion [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
