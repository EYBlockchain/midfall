import Midfall.Compiler.Coverage.Pcs.Emit
import Midfall.Compiler.Coverage.Flow.PcsCodeInterpolation

/-! A pure row-level view of the generated proof-open MSM and the discarded trace MSM. -/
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

open Pcs.Render (Grouping cost)
open Midfall.LoweringV3 (listGetMut_eq_ok)

abbrev Cursor := Nat × Body

structure Pass where
  text : Pcs.Render.Pass
  scalar : Nat → Nat → E
  split : E
  scale : E

def tracePass (w : VerifierMemoryLayout) : Pass :=
  ⟨Pcs.Render.tracePass w,fun _ i => if i == 0 then ylit 1 else x1Pow i,
   yop Op.mload [yvar "QUOTIENT_MPTR"],yop Op.mload [yop Op.add [yvar "QUOTIENT_MPTR", ylit wordBytes]]⟩

def finalPass (w : VerifierMemoryLayout) : Pass :=
  ⟨Pcs.Render.finalPass w,pcsFinalMsmScalar,yvar "lin_x_split",yvar "lin_one_minus_x_n"⟩

def addr (a k : Nat) := a + k * g1MsmPairBytes

def limb (m : ConstraintSystemMeta) (p : Pass) (cur : String)
    (st : Cursor) (i : Nat) : Cursor :=
  let pair := pcsMsmPair (addr p.text.base st.1)
    (yop Op.add [yvar "QUOTIENT_LIMB_COMMS_MPTR_BASE", ylit (i * g1Bytes)]) (yvar cur)
  if i + 1 != m.numQuotients then
    (st.1+1,st.2 ++ pair ++ [yset cur (yop Op.mulmod [yvar cur,p.split,yvar "r"])])
  else (st.1+1,st.2 ++ pair)

def selector (p : Pass) (q : String) (st : Cursor) (j : Nat) (fixed : EcPoint) : Cursor :=
  let y := yop Op.mload [yop Op.add [yvar "SELECTOR_ACC_MPTR", ylit (j * wordBytes)]]
  (st.1+1,st.2 ++ pcsMsmPair (addr p.text.base st.1)
    (ptrExpr fixed.base) (yop Op.mulmod [yvar q,y,yvar "r"]))

def selected (d : Data) (p : Pass) (q : String) (st : Cursor) (t : Nat × Nat) : Cursor :=
  selector p q st t.1 (d.fixedComms.getD t.2 g1Identity)

def selected? (d : Data) (p : Pass) (q : String) (st : Cursor) :
    Nat × Nat → Except Fault Cursor
  | (i,col) => do
    let fixed ← listGetMut d.fixedComms col p.text.fault
    pure (selector p q st i fixed)

def expansion (m : ConstraintSystemMeta) (d : Data) (p : Pass) (k : Nat)
    (q cur : String) : Cursor :=
  let a := (List.range m.numQuotients).foldl (limb m p cur) (k,[])
  let b := (enumIdx m.simpleSelectorCols).foldl (selected d p q) (a.1,[])
  (b.1,a.2 ++ b.2)

def bindings (p : Pass) (q cur : String) (s : E) :=
  [ylet q s, ylet cur (yop Op.mulmod [yvar q,p.scale,yvar "r"])]

def step (m : ConstraintSystemMeta) (d : Data) (p : Pass) (j : Nat)
    (st : Cursor) (c : Nat × CommitmentEntry) : Cursor :=
  if ecPointBeq c.2.comm g1Identity then st
  else
    let scalar := p.scalar j c.1
    if ecPointBeq c.2.comm (linearizationComm d) then
      let q := p.text.query j c.1 st.1
      let cur := p.text.current j c.1 st.1
      let ls := expansion m d p st.1 q cur
      (ls.1,st.2 ++ bindings p q cur scalar ++ ls.2)
    else
      (st.1+1,st.2 ++ pcsMsmPair (addr p.text.base st.1) (commExpr c.2.comm) scalar)

def step? (m : ConstraintSystemMeta) (d : Data) (p : Pass) (j : Nat)
    (st : Cursor) : Nat × CommitmentEntry → Except Fault Cursor
  | (i,c) => do
    if ecPointBeq c.comm g1Identity then pure st
    else do
      let (k,acc) := st
      let scalar := p.scalar j i
      if ecPointBeq c.comm (linearizationComm d) then do
        let q := p.text.query j i k
        let cur := p.text.current j i k
        let (n,ls) ← pcsLinExpansion p.text.base k m.numQuotients m.simpleSelectorCols d
          q cur p.split p.text.fault
        pure (n,acc ++ bindings p q cur scalar ++ ls)
      else pure (k+1,acc ++ pcsMsmPair (addr p.text.base k) (commExpr c.comm) scalar)

def group (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (acc : Cursor) (row : Nat × List CommitmentEntry) :=
  (enumIdx row.2).foldl (step m d p row.1) acc

def group? (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (acc : Cursor) : Nat × List CommitmentEntry → Except Fault Cursor
  | (j,cs) => (enumIdx cs).foldlM (step? m d p j) acc

def materialize (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) (bs : Grouping) :=
  (enumIdx bs).foldl (group m d (finalPass w)) (0,[])

def materialize? (m : ConstraintSystemMeta) (d : Data) (w : VerifierMemoryLayout) (bs : Grouping) :=
  (enumIdx bs).foldlM (group? m d (finalPass w)) (0,[])

variable {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
  {phase : Pass} {tr : Bool} {q cur : String} {acc : Cursor}
  {es : List CommitmentEntry} {c : CommitmentEntry}

theorem consume {α β : Type} {a : α} {e : Except Fault α}
    {k : α → Except Fault β} {b : β}
    (he : e = .ok a) (hk : k a = .ok b) : (e >>= k) = .ok b := by
  rw [he]; exact hk

theorem selected_ok (h : Pcs.Render.Columns m d) (st : Cursor) (t : Nat × Nat)
    (ht : t ∈ enumIdx m.simpleSelectorCols) :
    selected? d phase q st t = .ok (selected d phase q st t) := by
  obtain ⟨i,col⟩ := t
  have hc := h col (List.of_mem_zip ht).2
  rw [selected?,listGetMut_eq_ok _ _ _ hc,selected,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hc]
  rfl

theorem expansion_ok (h : Pcs.Render.Columns m d) :
    pcsLinExpansion phase.text.base k m.numQuotients m.simpleSelectorCols d
      q cur phase.split phase.text.fault = .ok (expansion m d phase k q cur) := by
  have ht := Pcs.Render.folded (f := selected d phase q) (selected_ok h)
    (init := (((List.range m.numQuotients).foldl (limb m phase cur) (k,[])).1,[]))
  rw [pcsLinExpansion]
  exact consume ht rfl

theorem step_ok (h : Pcs.Render.Columns m d) (st : Cursor) (t : Nat × CommitmentEntry) :
    step? m d phase j st t = .ok (step m d phase j st t) := by
  rcases t with ⟨i,c⟩
  rcases st with ⟨k,b⟩
  simp only [step?,step]
  split
  · rfl
  split
  · rw [expansion_ok h]
    rfl
  · rfl

theorem group_ok (h : Pcs.Render.Columns m d) (st : Cursor) (t : Nat × List CommitmentEntry) :
    group? m d phase st t = .ok (group m d phase st t) := by
  rcases t with ⟨j,cs⟩
  exact Pcs.Render.folded (fun a x _ => step_ok h a x)

theorem materialize_ok (h : Pcs.Render.Columns m d) :
    materialize? m d w bs = .ok (materialize m d w bs) :=
  Pcs.Render.folded (fun a x _ => group_ok h a x)

#assert_axioms materialize_ok [propext, Classical.choice, Quot.sound] native []

end PcsCode

end Midfall.CheckedGenerator.Coverage.Flow
