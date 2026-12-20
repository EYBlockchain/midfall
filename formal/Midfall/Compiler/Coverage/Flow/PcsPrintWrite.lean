import Midfall.Compiler.Coverage.Flow.PcsPrintMsm

/-! Cursor synchronization through all quotient limbs and selector rows. -/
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
set_option maxHeartbeats 180000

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

structure Sync (a : Pcs.Render.Cursor) (b : PcsCode.Cursor) : Prop where
  count : a.1 = b.1
  rows : Printed a.2 b.2

theorem Sync.nil (n : Nat) : Sync (n,[]) (n,[]) := ⟨rfl,Printed.nil⟩

theorem growth {α : Type} {g : PcsCode.Cursor → α → PcsCode.Cursor}
    (hg : ∀ b x, b.1 ≤ (g b x).1) (xs : List α) (b : PcsCode.Cursor) :
    b.1 ≤ (xs.foldl g b).1 := by
  induction xs generalizing b with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact (hg _ _).trans (ih _)

theorem sync {α : Type} {f : Pcs.Render.Cursor → α → Pcs.Render.Cursor}
    {g : PcsCode.Cursor → α → PcsCode.Cursor} (hg : ∀ b x, b.1 ≤ (g b x).1)
    {xs : List α} (hs : Sync a b') (hw : (xs.foldl g b').1 ≤ 2^64)
    (h : ∀ a b, Sync a b → ∀ x ∈ xs, (g b x).1 ≤ 2^64 → Sync (f a x) (g b x)) :
    Sync (xs.foldl f a) (xs.foldl g b') := by
  induction xs generalizing a b' with
  | nil => exact hs
  | cons x xs ih =>
    exact ih (h _ _ hs x List.mem_cons_self ((growth hg xs _).trans hw)) hw
      (fun a b e y hy => h a b e y (List.mem_cons_of_mem _ hy))

theorem limb_cursor (m : ConstraintSystemMeta) (w : VerifierMemoryLayout)
    (cur : String) (b : PcsCode.Cursor) (i : Nat) :
    (PcsCode.limb m (PcsCode.finalPass w) cur b i).1 = b.1 + 1 := by
  unfold PcsCode.limb
  dsimp only
  split <;> rfl

theorem same {a b c d : String} {block : Body} (h : Printed [a,b] block)
    (ha : a.toList = c.toList) (hb : b.toList = d.toList) : Printed [c,d] block := by
  rw [← String.toList_inj.mp ha,← String.toList_inj.mp hb]; exact h

theorem limb (hw : w.pcsFinalMsmScratchMptr ≤ 2^240) (hc : Span cur [cur]) (hs : Sync a b')
    (hi : i * g1Bytes < 2^256) (hk : b'.1 ≤ 2^64) :
    Sync (Pcs.Render.limb m (finalPass w) cur a i)
      (PcsCode.limb m (PcsCode.finalPass w) cur b' i) := by
  have hpair := msmPair (y := yvar cur) (addrFits hw hk) (limbSource hi) hc
  have hadv : Printed [(finalPass w).advance cur]
      [yset cur (yop Op.mulmod [yvar cur,yvar "lin_x_split",yvar "r"])] := by
    exact (((hc).join " := mulmod("
    (by decide +kernel) (hc)).post ", lin_x_split, r)" (by decide +kernel)).line rfl (by kernel_rfl)
  simp only [Pcs.Render.limb,PcsCode.limb,hs.count]
  split
  · refine ⟨rfl,(hs.rows.append (same hpair ?_ rfl)).append hadv⟩
    simp only [String.toList_append,List.append_assoc]; kernel_rfl
  · refine ⟨rfl,hs.rows.append (same hpair ?_ rfl)⟩
    simp only [String.toList_append,List.append_assoc]; kernel_rfl

theorem selected (hw : w.pcsFinalMsmScratchMptr ≤ 2^240) (hq : Span q [q]) (hs : Sync a b')
    (hi : i * wordBytes < 2^256) (hk : b'.1 ≤ 2^64)
    (hr : Readable (d.fixedComms.getD j g1Identity).base.value) :
    Sync (Pcs.Render.selected d (finalPass w) q a (i,j))
      (PcsCode.selected d (PcsCode.finalPass w) q b' (i,j)) := by
  have hpair := msmPair (x := ptrExpr (d.fixedComms.getD j g1Identity).base)
    (addrFits hw hk) hr.print (selectorScalar hq hi)
  simp only [Pcs.Render.selected,Pcs.Render.selector,PcsCode.selected,PcsCode.selector,hs.count]
  refine ⟨rfl,hs.rows.append (same hpair rfl ?_)⟩
  simp only [String.toList_append,List.append_assoc]; kernel_rfl

structure Inputs (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) : Prop where
  small : linearizationTermCount m ≤ 136
  cols : Pcs.Render.Columns m d
  fixed : ∀ x ∈ d.fixedComms, Readable x.base.value
  base : w.pcsFinalMsmScratchMptr ≤ 2^240

theorem Inputs.limbs (h : Inputs m d w) :
    m.numQuotients ≤ 136 ∧ m.simpleSelectorCols.length ≤ 136 := by
  have h' := h.small
  unfold linearizationTermCount at h'
  omega


end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
