import Midfall.Compiler.Coverage.Flow.PcsPrintRolled

/-! Reassemble the per-set block from its staged or direct column reads. -/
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
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

def offset (z : Generator.IntermediateSets) (i : Nat) :=
  ((z.pointSets.take i).map List.length).foldl (fun a b => a + b) 0

structure Columns (es : List CommitmentEntry) : Prop where
  count : es.length ≤ 2^64
  width : ∀ e ∈ es, e.evals.length ≤ 2^64
  words : ∀ e ∈ es, ∀ w ∈ e.evals, Readable w.ptr.value

theorem evalAt (i p : Nat) (z : Generator.IntermediateSets)
    (e : CommitmentEntry) (es : List CommitmentEntry) (hc : Columns (e::es))
    (hp : p ≤ 2^240) (ho : offset z i ≤ 2^128) :
    Printed (Pcs.Render.evaluation z p i (e::es) e) (pcsBlock3Ast i (e::es) z p) := by
  have hn := hc.width e List.mem_cons_self
  have hm := hc.count
  have hw : ∀ w ∈ e.evals, Readable w.ptr.value := hc.words e List.mem_cons_self
  have hs := mapped (enumIdx e.evals)
    (f := fun row => "let q_eval_set_" ++ toString row.1 ++ " := " ++ wordKey row.2)
    (g := fun row => ylet ("q_eval_set_" ++ toString row.1) (wordExpr row.2))
    (fun row he => seed row.1 row.2 (hw _ (List.of_mem_zip he).2))
  have ht := mapped (List.range e.evals.length)
    (f := fun k => "mstore(add(Q_EVAL_SET_MPTR, " ++ hashHex ((offset z i + k) * wordBytes)
      ++ "), q_eval_set_" ++ toString k ++ ")")
    (g := fun k => mstoreAdd "Q_EVAL_SET_MPTR" ((offset z i + k) * wordBytes)
      (yvar ("q_eval_set_" ++ toString k)))
    (fun k hk => persist _ _ (by
      have := List.mem_range.mp hk
      change (offset z i + k) * 32 < 2^256
      omega))
  simp only [Pcs.Render.evaluation,pcsBlock3Ast,
    show (e::es).getD 0 { comm := g1Identity, setIndex := i, evals := [] } = e from rfl]
  split
  · refine Printed.append ?_ ht
    rw [List.append_assoc,List.append_assoc]
    refine Printed.append (Printed.append ?_ hs) (rolled _ _ _ hp hm hn)
    refine (evalRollComment _ _ _).append ?_
    apply Printed.flatMap
    rintro ⟨j,c⟩ hj
    have hj' : j < (e::es).length := List.mem_range.mp (List.of_mem_zip hj).1
    have he : c ∈ e::es := (List.of_mem_zip hj).2
    apply mapped
    rintro ⟨k,w⟩ hk
    have hk' : k < c.evals.length := List.mem_range.mp (List.of_mem_zip hk).1
    refine stage _ _ (hc.words c he w (List.of_mem_zip hk).2) ?_
    have hm' := Nat.mul_le_mul (hj'.le.trans hm) hn
    have := hc.width c he
    change p + (j * e.evals.length + k) * 32 < 2^256
    omega
  · refine Printed.append (Printed.append ((evalComment _ _ _).append hs) ?_) ht
    apply Printed.flatMap
    rintro ⟨j,c⟩ h
    have hj := List.mem_of_mem_drop h
    have hj' : j < (e::es).length := List.mem_range.mp (List.of_mem_zip hj).1
    have he : c ∈ e::es := (List.of_mem_zip hj).2
    apply mapped
    rintro ⟨k,w⟩ hk
    exact folded j k w (hc.words c he w (List.of_mem_zip hk).2)
      (by change j * 32 < _; omega)

#assert_axioms evalAt [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
