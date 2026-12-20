import Midfall.Compiler.Coverage.Flow.PcsSimInterpQuotient
import Midfall.Compiler.Coverage.Flow.PcsSimReverse

/-! The generated reverse loop implements precisely the recursive Montgomery batch-inversion state, down to index one. -/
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
theorem step (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hi : 1 ≤ j) (hx : (pack l ps)[j]? = some b₀) :
    let ys := times a₀ (accum (pack l ps) j) :: as₀
    Raw cs ctx 61 2000 (during l ps s a₀ (j+1) as₀) (PcsCode.inverse ps.length j)
      (during l ps s (times a₀ b₀) j ys) := by
  let ys := times a₀ (accum (pack l ps) j) :: as₀
  let t := during l ps s a₀ (j+1) as₀
  let u := during l ps s a₀ j ys
  have hj := (List.getElem?_eq_some_iff.mp hx).choose
  have hd := during_active (a₀ := a₀) (i := j+1) (as₀ := as₀) h
  have hu := during_active (a₀ := a₀) (i := j) (as₀ := ys) h
  have hs : j < ps.length+ps.length := by rwa [pack_size,PcsText.batch_length] at hj
  have hq : Read ctx 1 t (slot cs 63 (yvar "bq")) (.field a₀) :=
    Read.localAt (by decide) (by decide) ha (by decide +kernel) during_bq
  have hp : Read ctx 1 t (slot cs 63 (yvar (numbered "bp_" (j-1)))) (.field (accum (pack l ps) j)) :=
    Read.named (by decide) (by decide) ha bp (during_prefix hi hj.le)
  have he : Read ctx 1 u (slot cs 63 (yvar "bq")) (.field a₀) :=
    Read.localAt (by decide) (by decide) ha (by decide +kernel) during_bq
  have hf : Read ctx 1 u (slot cs 63 (yvar (source ps.length j))) (.field b₀) :=
    Read.localAt (by decide) (by decide) ha (source_atom hs) (during_source h hx)
  have hr : Raw cs ctx 61 2000 t
      [ylet (invName ps.length j) (yop Op.mulmod [yvar "bq", yvar (numbered "bp_" (j-1)), yvar "r"])] u :=
    Raw.init (by decide) (Read.product (by decide) (by decide) ha hd.modulus hq.scalar hp.scalar)
  exact hr.cons (Raw.assign (by decide)
    (Read.product (by decide) (by decide) ha hu.modulus he.scalar hf.scalar) during_set)

def back (l : Vm.Plan) (ps : List Int) (s : State) (q : Vm.Term) (i : Nat) :=
  let t := recover q (accum (pack l ps) i) ((pack l ps).drop i)
  during l ps s t.1 i t.2

theorem back_step (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hi : 1 ≤ j) (hj : j < (pack l ps).length) :
    Raw cs ctx 61 2000 (back l ps s a₀ (j+1)) (PcsCode.inverse ps.length j) (back l ps s a₀ j) := by
  have hx := List.getElem?_eq_getElem hj
  simp only [back,drop_step hx,recover,accum_step hx]
  exact step ha h hi hx

theorem back_all (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hn : 0 < (pack l ps).length) :
    Raw cs ctx 61 2000 ((full l ps s).push "bq" (.field a₀))
      (((List.range (PcsCode.batch ps.length).length).drop 1).reverse.flatMap (PcsCode.inverse ps.length))
      (back l ps s a₀ 1) := by
  have ht := Raw.reverse (cs := cs) (ctx := ctx) (body := PcsCode.inverse ps.length)
    (back l ps s a₀) (by decide) (show 1 ≤ (pack l ps).length from hn)
    (fun j hi hj => back_step ha h hi hj)
  have he : back l ps s a₀ (pack l ps).length = (full l ps s).push "bq" (.field a₀) := by
    rw [back,List.drop_length]; rfl
  rw [←pack_size (l := l),←he]
  exact ht

#assert_axioms step [propext, Classical.choice, Quot.sound] native []
#assert_axioms back_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms back_all [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
