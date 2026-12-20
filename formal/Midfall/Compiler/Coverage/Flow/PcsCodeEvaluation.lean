import Midfall.Compiler.Coverage.Flow.PcsReady

/-! The exact two generated evaluation loops and sizing facts for an individual point set. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsCode

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

def evaluationName (k : Nat) := numbered "q_eval_set_" k

def seed (p : Nat × Generator.Word) := ylet (evaluationName p.1) (wordExpr p.2)

def persist (o k : Nat) :=
  mstoreAdd "Q_EVAL_SET_MPTR" ((o+k) * wordBytes) (yvar (evaluationName k))

def foldAt (k : Nat) (source weight : E) :=
  yset (evaluationName k) (yop Op.addmod [yvar (evaluationName k),
    yop Op.mulmod [source,weight,yvar "r"],yvar "r"])

def stage (p n : Nat) (entry : Nat × CommitmentEntry) :=
  (enumIdx entry.2.evals).map fun (k,ev) =>
    yexpr (yop Op.mstore [ylit (p+(entry.1*n+k)*wordBytes),ptrExpr ev.ptr])

def cursor (k : Nat) :=
  if k == 0 then yvar "eval_p" else yop Op.add [yvar "eval_p", ylit (k * wordBytes)]

def staged (k : Nat) :=
  foldAt k (yop Op.mload [yop Op.mload [cursor k]]) (yvar "pow")

def advance (s : String) (n : Nat) := yset s (yop Op.add [yvar s,ylit n])

def rollBody (n : Nat) :=
  [ylet "pow" (yop Op.mload [yvar "pow_p"])] ++ (List.range n).map staged ++
  [advance "pow_p" wordBytes,advance "eval_p" (n * wordBytes)]

def rolled (p n count : Nat) :=
  [ylet "pow_p" (yop Op.add [yvar "X1_POWERS_MPTR",ylit wordBytes]),
   ylet "eval_p" (yop Op.add [ylit p,ylit (n*wordBytes)]),
   yfor [ylet "i" (ylit 1)] (yop Op.lt [yvar "i",ylit count]) [advance "i" 1] (rollBody n)]

def straight (entry : Nat × CommitmentEntry) :=
  (enumIdx entry.2.evals).map fun (k,ev) => foldAt k (wordExpr ev) (x1Pow entry.1)

def block3 (p o : Nat) (e : CommitmentEntry) (es : List CommitmentEntry) : Body :=
  let entries := e::es
  let n := e.evals.length
  let seeds := (enumIdx e.evals).map seed
  let stores := (List.range n).map (persist o)
  if qEvalStrategy entries == QEvalStrategy.rolled then
    (enumIdx entries).flatMap (stage p n) ++ seeds ++ rolled p n entries.length ++ stores
  else seeds ++ ((enumIdx entries).drop 1).flatMap straight ++ stores

theorem block3_eq (z : Generator.IntermediateSets) (p i : Nat) (e : CommitmentEntry)
    (es : List CommitmentEntry) :
    pcsBlock3Ast i (e::es) z p = block3 p (PcsText.offset z i) e es := rfl

structure Shape (p o : Nat) (e : CommitmentEntry) (es : List CommitmentEntry) : Prop where
  source : p ≤ 2^240
  offset : o ≤ 4000000
  count : (e::es).length ≤ 2000
  size : e.evals.length ≤ 2000
  width : ∀ c ∈ e::es, c.evals.length = e.evals.length
  words : ∀ c ∈ e::es, ∀ w ∈ c.evals, PcsText.Readable w.ptr.value

theorem shape {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
    (h : PcsText.Ready m d w z bs) {es : List CommitmentEntry} (he : (i,es) ∈ enumIdx bs) :
    ∃ c cs, es = c :: cs ∧ Shape w.pcsQEvalSourceTableMptr (PcsText.offset z i) c cs := by
  have hp := h.planned
  have hj : i < bs.length := List.mem_range.mp (List.of_mem_zip he).1
  have hu : i < z.pointSets.length := hp.groups.size ▸ hj
  have hb : es ∈ bs := (List.of_mem_zip he).2
  obtain ⟨c,cs,rfl,_⟩ := Pcs.Render.first_safe hp hb
  have hc : bs[i]? = some (c::cs) := PcsProof.index_zip he
  have hw {c' : CommitmentEntry} (h' : c' ∈ c::cs) :=
    hp.groups.width hp.indexed hc (List.getElem?_eq_getElem hu) h'
  have hx := (hw (c' := c) List.mem_cons_self).2.1
  refine ⟨c,cs,rfl,h.source,PcsText.offset_le hp.indexed i,(hp.groups.limits hp.indexed hb).2,?_,?_,?_⟩
  · rw [hx]; exact (hp.indexed.rows _ (List.getElem_mem hu)).2
  · exact fun _ h' => (hw h').2.1.trans hx.symm
  · exact fun _ h' => h.words _ (hw h').2.2

#assert_axioms block3_eq [propext] native []
#assert_axioms shape [propext, Classical.choice, Quot.sound] native []

end PcsCode

end Midfall.CheckedGenerator.Coverage.Flow
