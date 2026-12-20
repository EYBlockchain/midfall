import Midfall.Compiler.Coverage.Flow.PcsSimInterpReady
import Midfall.Compiler.Coverage.Flow.PcsSimInterpData

/-! The per-term register order and subtraction fold implement the three-vector interpolation adjustment. -/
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
def terms (ds bs ys : List Vm.Term) :=
  ((ds.zip bs).zip ys).map (fun e => times (times e.2 e.1.1) e.1.2)

theorem terms_length (hd : ds.length = ts.length) (hl : bs'.length = ts.length) :
    (terms ds bs' ts).length = ts.length := by simp [terms,hd,hl]

theorem terms_at (hd : ds[j]? = some a₀) (hl : bs'[j]? = some b₀) (hy : ts[j]? = some c₀) :
    (terms ds bs' ts)[j]? = some (times (times c₀ a₀) b₀) := by
  simp only [terms,List.zip_eq_zipWith,List.getElem?_map,List.getElem?_zipWith,hd,hl,hy,
    Option.map_some]

def subtract (ts : List Vm.Term) (acc : Vm.Term) (i : Nat) := (ts.take i).foldl minus acc

theorem subtract_next (h : ts[i]? = some a₀) :
    subtract ts acc (i+1) = minus (subtract ts acc i) a₀ := by
  rw [subtract,List.take_add_one,h,Option.toList_some,List.foldl_append]
  rfl

theorem subtract_full :
    subtract (terms ds bs' ts) acc (terms ds bs' ts).length = adjust ds bs' ts acc := by
  rw [subtract,List.take_length,terms,List.foldl_map]
  rfl

theorem term_stem : "term_" ∈ stems := by decide +kernel

def register (s : State) (before : List Vm.Term) (a : Vm.Term) :=
  extend (s.push "eval" (.field a)) (fields "term_" before)

theorem Inverted.register (h : Inverted l rs v ds bs' s) :
    Inverted l rs v ds bs' (Interpolation.register s as₀ a₀) :=
  (h.push (by decide +kernel) (by decide +kernel)).more (.fields term_stem (by decide))
    (fun _ => names_other term_stem dxi (by decide))
    (fun _ => names_other term_stem lbi (by decide))

theorem register_get :
    get "eval" (register s ts a₀).vars = some (.field a₀) := by
  dsimp only [register,extend]
  rw [fields,(names_fixed term_stem (by decide +kernel : stem "eval" ∉ stems)).get]
  exact get_head

theorem register_set :
    set "eval" (.field b₀) (register s ts a₀).vars = some (register s ts b₀).vars :=
  (names_fixed term_stem (by decide +kernel : stem "eval" ∉ stems)).set set_head

theorem register_next : register s (ts ++ [b₀]) a₀ =
    (register s ts a₀).push (numbered "term_" ts.length) (.field b₀) := by
  rw [register,fields_push,extend_cons]; rfl

def deduct (s : State) (ts : List Vm.Term) (a : Vm.Term) (i : Nat) :=
  register s (ts.take i) (subtract ts a i)

#assert_axioms terms_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms subtract_full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Inverted.register [propext, Classical.choice, Quot.sound] native []
#assert_axioms register_set [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
