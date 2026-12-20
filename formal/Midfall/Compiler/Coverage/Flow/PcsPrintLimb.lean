import Midfall.Compiler.Coverage.Flow.PcsPrintWrite

/-! Aggregate all selector and quotient-limb pair writes under one count bound. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 240000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
   {q cur : String} {tr : Bool} {x y : E} {es : List CommitmentEntry}
   {c : CommitmentEntry}

open Pcs.Render (finalPass)
open PcsCode (addr)
variable {a : Pcs.Render.Cursor} {b' : PcsCode.Cursor}
theorem expansion (h : Inputs m d w) (hq : Span q [q]) (hc : Span cur [cur])
    (he : k + linearizationTermCount m ≤ 2^64) :
    let x := (List.range m.numQuotients).foldl (Pcs.Render.limb m (finalPass w) cur) (k,[])
    let y := (enumIdx m.simpleSelectorCols).foldl (Pcs.Render.selected d (finalPass w) q) (x.1,[])
    Sync (y.1,x.2 ++ y.2) (PcsCode.expansion m d (PcsCode.finalPass w) k q cur) := by
  let al := Pcs.Render.limb m (finalPass w) cur
  let bl := PcsCode.limb m (PcsCode.finalPass w) cur
  let la := (List.range m.numQuotients).foldl al (k,[])
  let lb := (List.range m.numQuotients).foldl bl (k,[])
  have count : lb.1 = k + m.numQuotients := by
    unfold lb bl
    rw [PcsCode.counted (limb_cursor m w cur),List.length_range]
  unfold linearizationTermCount at he
  obtain ⟨hq',hc'⟩ := h.limbs
  have hs : Sync la lb := by
    refine sync (g := bl) (f := al) (fun b i => by unfold bl; rw [limb_cursor]; exact Nat.le_succ _) (Sync.nil k)
      (show lb.1 ≤ _ by omega) ?_
    intro a b hab i hi hb
    have := List.mem_range.mp hi
    unfold bl at hb
    rw [limb_cursor] at hb
    exact limb h.base hc hab (by change i * 128 < _; omega) (by omega)
  let ac := Pcs.Render.selected d (finalPass w) q
  let bc := PcsCode.selected d (PcsCode.finalPass w) q
  have ht : Sync ((enumIdx m.simpleSelectorCols).foldl ac (la.1,[]))
      ((enumIdx m.simpleSelectorCols).foldl bc (lb.1,[])) := by
    rw [hs.count]
    refine sync (g := bc) (f := ac) (fun b _ => Nat.le_succ b.1) (Sync.nil lb.1) ?_ ?_
    · rw [PcsCode.counted (f := bc) (fun _ _ => rfl)]
      simpa [enumIdx,count,Nat.add_assoc] using he
    · rintro a b hab ⟨i,j⟩ hij hb
      have hi : i < m.simpleSelectorCols.length := List.mem_range.mp (List.of_mem_zip hij).1
      have hj := h.cols j (List.of_mem_zip hij).2
      exact selected h.base hq hab (by change i * 32 < _; omega)
        ((Nat.le_succ _).trans hb) (h.fixed _ (getD_mem _ hj))
  exact ⟨ht.count,hs.rows.append ht.rows⟩

#assert_axioms expansion [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
