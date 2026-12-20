import Midfall.Compiler.Coverage.Flow.PcsSimInterpStep

/-! Call the symbolic inverse once, account for its scratch, and restore the first coefficient after the reverse loop. -/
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
theorem recover_size (q a : Vm.Term) (ts : List Vm.Term) :
    (recover q a ts).2.length = ts.length := by
  induction ts generalizing a with
  | nil => rfl
  | cons x xs ih => rw [recover,List.length_cons,ih,List.length_cons]

theorem batch_size (q : Vm.Term) (ts : List Vm.Term) :
    (batch ts q).length = ts.length := recover_size ..

def first (ts : List Vm.Term) (q : Vm.Term) := recover q (accum ts 1) (ts.drop 1)

theorem first_eq (h : 0 < as₀.length) :
    batch as₀ a₀ = (first as₀ a₀).1 :: (first as₀ a₀).2 := by
  cases as₀ with
  | nil => cases h
  | cons x xs =>
    rw [batch,recover]
    dsimp only
    rw [unit_right]
    rfl

def done (l : Vm.Plan) (ps : List Int) (s : State) (q : Vm.Term) :=
  during l ps s (first (pack l ps) q).1 0 (batch (pack l ps) q)

theorem last_inverse (ha : Supply Typing.common cs) (hn : 0 < (pack l ps).length) :
    Raw cs ctx 61 2000 (back l ps s a₀ 1)
      [ylet (invName ps.length 0) (yvar "bq")] (done l ps s a₀) := by
  rw [done,first_eq hn]
  exact Raw.init (by decide) (Read.localAt (by decide) (by decide) ha (by decide +kernel) during_bq)

def changed (s : State) (ctx : Context) (a : Vm.Term) : State :=
  ⟨s.vars,Opening.forget s.heap ctx.scratch 192,s.guards ++ [a],[]⟩

theorem Packed.changed (h : Packed l rs ps v s) (ctx : Context) (a : Vm.Term) :
    Packed l rs ps v (Interpolation.changed s ctx a) := by
  obtain ⟨⟨ls,hf,hs⟩,hx⟩ := h
  exact ⟨⟨ls,hf,hs⟩,hx⟩

def reverseCode (m : Nat) :=
  let n := (PcsCode.batch m).length
  [ylet "bq" (ycall "scalar_inv" [yvar (numbered "bp_" (n - 1))])] ++
  ((List.range n).drop 1).reverse.flatMap (PcsCode.inverse m) ++
  [ylet (invName m 0) (yvar "bq")]

theorem inverse (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hn : 0 < (pack l ps).length)
    (hc : ctx.inverses.lookup (product (pack l ps)) = some a₀) :
    Raw cs ctx 61 2000 (full l ps s) (reverseCode ps.length)
      (done l ps (changed s ctx (product (pack l ps))) a₀) := by
  let t := changed s ctx (product (pack l ps))
  have hi : Raw cs ctx 61 2000 (full l ps s)
      [ylet "bq" (ycall "scalar_inv" [yvar (numbered "bp_" ((PcsCode.batch ps.length).length-1))])]
      ((full l ps t).push "bq" (.field a₀)) :=
    Raw.inverse (by decide) (read_product ha hn).scalar hc
  exact (hi.append (back_all ha (h.changed ctx _) hn)).append (last_inverse ha hn)

#assert_axioms batch_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms first_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms last_inverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms inverse [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
