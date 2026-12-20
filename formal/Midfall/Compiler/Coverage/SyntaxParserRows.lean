import Midfall.Compiler.Coverage.SyntaxParserRow

/-! The generated lookup loop handles both an empty range and arbitrary indexed lookup rows. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

open WirePlan (Row)

def RowBounds (rs : List Row) : Prop := ∀ row ∈ rs, row.helpers.byteLen < 2^256

theorem traverse (rs : List Row) (hr : RowBounds rs) :
    Span (jinjaFor rs entries.val.2) (body ((rs.map rowRaw).flatten)) := by
  let f := fun w : Row × Nat =>
    entries.val.2 w.1 ⟨w.2,w.2+1,w.2 == 0,w.2+1 == rs.length⟩
  have aux (ws : List (Row × Nat)) (hw : RowBounds (ws.map Prod.fst)) :
      Span (String.join (ws.map f)) (body (((ws.map Prod.fst).map rowRaw).flatten)) := by
    induction ws with
    | nil => exact Span.empty
    | cons w ws ih =>
      have h := (row_shifted w.1 ⟨w.2,w.2+1,w.2 == 0,w.2+1 == rs.length⟩
        (hw _ List.mem_cons_self)).span
      have ht := ih (fun row hm => hw row (List.mem_cons_of_mem _ hm))
      have hc := h.append ht
      simp only [Span,String.toList_append,String.toList_join] at hc
      simp only [Span,List.map_cons,List.flatten_cons,Envelope.body_append,
        String.toList_join,List.flatMap_cons]
      exact hc
  have ep : rs.zipIdx.map Prod.fst = rs := List.zipIdx_map_fst 0 _
  have hw := aux rs.zipIdx (by rw [ep]; exact hr)
  rw [ep] at hw
  exact hw

theorem grouped (a : Nat) (hr : RowBounds ctx.proofLayout.lookups) :
    Span (lookups ctx a) (body (lookRaw ctx.proofLayout.lookups ctx.lookupHPlusAcc)) := by
  rw [entries.property,lookRaw]
  split
  · rw [Envelope.body_append]
    exact introduction.append (traverse _ hr)
  · exact .empty

theorem grouped_read (a : Nat) (hr : RowBounds ctx.proofLayout.lookups) :
    Piece ((lookups ctx a).toList ++ (trashValue ctx a).toList)
      (body (lookRaw ctx.proofLayout.lookups ctx.lookupHPlusAcc) ++
        body [squeezeRaw "TRASH_CHALLENGE_MPTR"]) := by
  have hv : Shifted (trashValue ctx a).toList (body [squeezeRaw "TRASH_CHALLENGE_MPTR"]) := by
    simp only [Shifted,trashValue,Text.literalChars]
    refine ⟨_,rfl,literal ?_⟩
    decide +kernel
  exact ((grouped a hr).take hv).full

#assert_axioms traverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms grouped [propext, Classical.choice, Quot.sound] native []
#assert_axioms grouped_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
