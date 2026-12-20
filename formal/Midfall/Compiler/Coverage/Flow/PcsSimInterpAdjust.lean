import Midfall.Compiler.Coverage.Flow.PcsSimInterpTerms
import Midfall.Compiler.Coverage.Flow.PcsSimInterpDenominator

/-! Execute one multiply-multiply-subtract per evaluation and prove the exact symbolic adjustment value. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Interpolation

noncomputable section

open Opening (x2At x3At byPower rotate minus product batch recover fValue termStep
  qAt Row guards adjust)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)
open Evaluations (result baseAt)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}


open PcsCode (invName prefixProducts)
variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}
def adjustment (k j : Nat) :=
  let ev := yop Op.mload [yop Op.add [yvar "Q_EVAL_SET_MPTR", ylit ((k+j) * wordBytes)]]
  yop Op.mulmod [yop Op.mulmod [ev, yvar (numbered "dx_inv_" j), yvar "r"],
    yvar (numbered "lbasis_inv_" j), yvar "r"]

theorem adjustment_read (h : Inverted l rs v ds bs' s) (hp : DataAt cs ctx l i k ts s.heap)
    (hd : ds[j]? = some a₀) (hl : bs'[j]? = some b₀) (hy : ts[j]? = some c₀) :
    Read ctx 0 s (slot cs 64 (adjustment k j)) (.field (times (times c₀ a₀) b₀)) := by
  have ha := hp.refs.supply
  have he := hp.eval (s := s) (d := 2) (D := 60) (by decide) (by decide) hy
  have hf := Read.named (ctx := ctx) (s := s) (d := 2) (D := 62)
    (by decide) (by decide) ha dxi (h.dxInv hd)
  have hg := Read.named (ctx := ctx) (s := s) (d := 1) (D := 63)
    (by decide) (by decide) ha lbi (h.lbInv hl)
  exact Read.product (by decide) (by decide) ha h.active.modulus
    (Read.product (by decide) (by decide) ha h.active.modulus he.scalar hf.scalar).scalar hg.scalar

theorem adjustment_step (h : Inverted l rs v ds bs' s) (hp : DataAt cs ctx l i k ts s.heap)
    (hd : ds[j]? = some a₀) (hl : bs'[j]? = some b₀) (hy : ts[j]? = some c₀)
    (hh : as₀.length = j) :
    let delta := times (times c₀ a₀) b₀
    Raw cs ctx 61 2000 (register s as₀ acc) (PcsCode.term k j)
      (register s (as₀ ++ [delta]) (minus acc delta)) := by
  let delta := times (times c₀ a₀) b₀
  let t := register s as₀ acc
  let u := register s (as₀ ++ [delta]) acc
  have hu : u = t.push (numbered "term_" j) (.field delta) := by
    rw [show u = register s (as₀ ++ [delta]) acc from rfl,register_next,hh]
  have hr : Raw cs ctx 61 2000 t [ylet (numbered "term_" j) (adjustment k j)] u := by
    rw [hu]
    exact Raw.init (by decide) (adjustment_read h.register hp hd hl hy)
  have ha := hp.refs.supply
  have he : Read ctx 1 u (slot cs 63 (yvar "eval")) (.field acc) :=
    Read.localAt (by decide) (by decide) ha (by decide +kernel) register_get
  have hf : Read ctx 2 u (slot cs 62 (yvar (numbered "term_" j))) (.field delta) := by
    rw [hu]
    exact Read.named (by decide) (by decide) ha term_stem get_head
  exact hr.cons (Raw.assign (by decide)
    (Read.diff (by decide) (by decide) ha h.register.active.modulus he.scalar hf) register_set)

theorem adjust_all (h : Inverted l rs v ds bs' s) (hp : DataAt cs ctx l i k ts s.heap)
    (hd : ds.length = ts.length) (hl : bs'.length = ts.length) :
    Raw cs ctx 61 2000 (s.push "eval" (.field acc))
      ((List.range ts.length).flatMap (PcsCode.term k))
      (register s (terms ds bs' ts) (adjust ds bs' ts acc)) := by
  let ys := terms ds bs' ts
  have he : ys.length = ts.length := terms_length hd hl
  have hh : deduct s ys acc ts.length = register s ys (adjust ds bs' ts acc) := by
    change register s (ys.take ts.length) (subtract ys acc ts.length) = _
    rw [←he,List.take_length,subtract_full]
  rw [←hh]
  apply Raw.range (deduct s ys acc) (by decide)
  intro j hj
  have hd' := List.getElem?_eq_getElem (show j < ds.length by omega)
  have hl' := List.getElem?_eq_getElem (show j < bs'.length by omega)
  have hy := List.getElem?_eq_getElem hj
  have ht := terms_at hd' hl' hy
  rw [deduct,deduct,List.take_add_one,ht,Option.toList_some,subtract_next ht]
  exact adjustment_step h hp hd' hl' hy (by rw [List.length_take,min_eq_left (by omega)])

#assert_axioms adjustment_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms adjustment_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms adjust_all [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
