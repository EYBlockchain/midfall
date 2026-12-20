import Midfall.Compiler.Coverage.Flow.PcsPrintLimb

/-! Linear and ordinary commitment rows preserve the renderer cursor and spelling. -/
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
set_option maxHeartbeats 280000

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

theorem bindings (w : VerifierMemoryLayout) (j : Nat) (hi : i * wordBytes < 2^256)
    (hq : Span q [q]) (hc : Span cur [cur]) :
    Printed ["let " ++ q ++ " := " ++ (finalPass w).scalar j i,
      (finalPass w).scale cur q]
      (PcsCode.bindings (PcsCode.finalPass w) q cur (pcsFinalMsmScalar j i)) := by
  refine cons (binder hq (scalar w j hi)) ?_
  exact ((((hc).pre "let " (by decide +kernel)).join " := mulmod("
    (by decide +kernel) (hq)).post ", lin_one_minus_x_n, r)" (by decide +kernel)).line rfl (by kernel_rfl)

theorem step (h : Inputs m d w) (hs : Sync a b') (hi : i * wordBytes < 2^256)
    (hc : Readable c.comm.base.value)
    (hk : (PcsCode.step m d (PcsCode.finalPass w) j b' (i,c)).1 ≤ 2^64) :
    Sync (Pcs.Render.step m d (finalPass w) j a (i,c))
      (PcsCode.step m d (PcsCode.finalPass w) j b' (i,c)) := by
  rw [PcsCode.step_cursor] at hk
  have hb : b'.1 ≤ 2^64 := (Nat.le_add_right _ _).trans hk
  simp only [Pcs.Render.step,PcsCode.step,hs.count,Pcs.Render.cost] at hk ⊢
  split
  · exact hs
  · rename_i e
    rw [ite_eq_right e] at hk
    split
    · rename_i f
      rw [ite_eq_left f] at hk
      have hq := suffix "lin_query_scalar_" (by decide +kernel) b'.1
      have hu := suffix "lin_cur_scalar_" (by decide +kernel) b'.1
      have he := expansion h hq hu hk
      have hx := (hs.rows.append (bindings w j hi hq hu)).append he.rows
      refine ⟨he.count,?_⟩
      dsimp only
      rw [List.append_assoc (a.2 ++ _)]
      exact hx
    · have hp := msmPair (x := commExpr c.comm) (addrFits h.base hb) hc.print (scalar w j hi)
      exact ⟨rfl,hs.rows.append hp⟩

def Bases (es : List CommitmentEntry) :=
  ∀ c ∈ es, Readable c.comm.base.value

theorem group (h : Inputs m d w) (hs : Sync a b') (he : es.length ≤ 2000) (hr : Bases es)
    (hk : (PcsCode.group m d (PcsCode.finalPass w) b' (j,es)).1 ≤ 2^64) :
    Sync (Pcs.Render.group m d (finalPass w) a (j,es))
      (PcsCode.group m d (PcsCode.finalPass w) b' (j,es)) := by
  refine sync ?_ hs hk ?_
  · intro b c
    rw [PcsCode.step_cursor]
    exact Nat.le_add_right _ _
  · rintro a b hab ⟨i,c⟩ hi hk'
    have hu : i < es.length := List.mem_range.mp (List.of_mem_zip hi).1
    exact step h hab (by change i * 32 < _; omega) (hr _ (List.of_mem_zip hi).2) hk'

theorem smallFinal (h : Pcs.Planned m d z bs) :
    (finalMsmShape m d bs).terms ≤ 2^64 ∧ (finalMsmShape m d bs).inputBytes ≤ 2^64 := by
  have hh := h.memory.2
  have hw : (finalMsmShape m d bs).inputBytes = (finalMsmShape m d bs).terms*160 := rfl
  have hb : (finalMsmShape m d bs).inputBytes ≤ 87040000160 := hh.final
  omega

theorem materialize (h : Pcs.Planned m d z bs) (hw : Inputs m d w)
    (hr : ∀ es ∈ bs, Bases es) :
    Sync (Pcs.Render.materialize m d w bs) (PcsCode.materialize m d w bs) := by
  have hk : (PcsCode.materialize m d w bs).1 ≤ 2^64 := by
    have := (smallFinal h).1
    have := PcsCode.total m d w bs
    omega
  refine sync ?_ (.nil _) hk ?_
  · intro b row
    refine growth ?_ _ _
    intro a t
    rw [PcsCode.step_cursor]
    exact Nat.le_add_right _ _
  · rintro a b hab ⟨j,es⟩ hj hk'
    have he : es ∈ bs := (List.of_mem_zip hj).2
    exact group hw hab (h.groups.limits h.indexed he).2 (hr es he) hk'

#assert_axioms materialize [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
