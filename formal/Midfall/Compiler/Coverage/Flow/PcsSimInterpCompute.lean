import Midfall.Compiler.Coverage.Flow.PcsSimInterpAdjust

/-! Supply the evaluation consumed by a multi-point Horner step from the two reciprocal banks and the saved values. -/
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
def initEval (i : Nat) :=
  ylet "eval" (yop Op.mulmod [PcsCode.proofEval i, yvar "den_inv", yvar "r"])

def den (s : State) (ds : List Vm.Term) := s.push "den_inv" (.field (product ds))

theorem Inverted.den (h : Inverted l rs v ds bs' s) :
    Inverted l rs v ds bs' (Interpolation.den s ds) :=
  h.push (by decide +kernel) (by decide +kernel)

theorem begin_eval (h : Inverted l rs v ds bs' s) (hp : DataAt cs ctx l i k ts s.heap) :
    Raw cs ctx 61 2000 (den s ds) [initEval i]
      ((den s ds).push "eval" (.field (times (qAt i) (product ds)))) := by
  have ha := hp.refs.supply
  have he := hp.proof (s := den s ds) (d := 1) (D := 61) h.den.active (by decide) (by decide)
  have hf : Read ctx 1 (den s ds) (slot cs 63 (yvar "den_inv")) (.field (product ds)) :=
    Read.latest (by decide) (by decide) ha (by decide +kernel)
  exact Raw.init (by decide)
    (Read.product (by decide) (by decide) ha h.den.active.modulus he.scalar hf.scalar)

def value (i : Nat) (ds bs ts : List Vm.Term) :=
  adjust ds bs ts (times (qAt i) (product ds))

def assessed (s : State) (i : Nat) (ds bs ts : List Vm.Term) :=
  register (den s ds) (terms ds bs ts) (value i ds bs ts)

def compute (i k m : Nat) :=
  denominatorCode m ++ [initEval i] ++ (List.range m).flatMap (PcsCode.term k)

theorem compute_eval (h : Inverted l rs v ds bs' s) (hp : DataAt cs ctx l i k ts s.heap)
    (hd : ds.length = m) (hl : bs'.length = m) (ht : ts.length = m) (hn : 0 < m) :
    Raw cs ctx 61 2000 s (compute i k m) (assessed s i ds bs' ts) := by
  subst m
  rw [compute,←show ts.length = ds.length from ht]
  rw [show denominatorCode ts.length = denominatorCode ds.length from congrArg denominatorCode ht]
  exact ((denominator hp.refs.supply h hn).append (begin_eval h hp)).append
    (adjust_all h.den hp ht.symm (hl.trans ht.symm))

theorem assessed_active (h : Inverted l rs v ds bs' s) :
    Active l rs v (assessed s i ds bs' ts) := h.den.register.active

#assert_axioms begin_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms compute_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms assessed_active [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
