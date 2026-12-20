import Midfall.Compiler.Coverage.Flow.PcsSimInterpPack

/-! Symbolic prefix products, including the first assignment without multiplication. -/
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
def accum (ts : List Vm.Term) (n : Nat) := product (ts.take n)
def prefixes (ts : List Vm.Term) := (List.range ts.length).map (fun i => accum ts (i+1))

theorem accum_zero : accum as₀ 0 = .lit 1 := rfl
theorem accum_full : accum as₀ as₀.length = product as₀ := by rw [accum,List.take_length]

theorem accum_step (h : as₀[i]? = some a₀) :
    accum as₀ (i+1) = times (accum as₀ i) a₀ := by
  rw [accum,accum,List.take_add_one,h,Option.toList_some,product,List.foldl_append]
  rfl

theorem prefixes_size : (prefixes as₀).length = as₀.length := by
  rw [prefixes,List.length_map,List.length_range]

theorem prefixes_get (h : i < as₀.length) :
    (prefixes as₀)[i]? = some (accum as₀ (i+1)) := by
  rw [prefixes,List.getElem?_map,List.getElem?_eq_getElem (by rwa [List.length_range]),
    List.getElem_range]; rfl

def stored (l : Vm.Plan) (ps : List Int) (s : State) (i : Nat) :=
  bank s "bp_" (prefixes (pack l ps)) i

theorem stored_get (hi : i < (pack l ps).length) (hj : i < j) :
    get (numbered "bp_" i) (stored l ps s j).vars = some (.field (accum (pack l ps) (i+1))) :=
  fields_get bp (by rw [List.getElem?_take,ite_eq_left hj]; exact prefixes_get hi)

theorem Packed.stored_more (h : Packed l rs ps v s) (j : Nat) :
    Packed l rs ps v (stored l ps s j) := by
  refine ⟨h.active.more (.fields bp (by decide)),?_⟩
  intro i x hx
  have hi := (List.getElem?_eq_some_iff.mp hx).choose
  rw [pack_size,PcsText.batch_length] at hi
  dsimp only [stored,bank,extend]
  rw [(source_apart bp (by decide) (by decide) hi).get]
  exact h.factors hx

theorem Packed.read (h : Packed l rs ps v s) (ha : Supply Typing.common cs)
    (hd : d < 32) (hu : 0 < D) (hx : (pack l ps)[i]? = some a₀) :
    Read ctx d s (slot cs D (yvar (source ps.length i))) (.field a₀) := by
  have hi := (List.getElem?_eq_some_iff.mp hx).choose
  rw [pack_size,PcsText.batch_length] at hi
  exact Read.localAt hd hu ha (source_atom hi) (h.factors hx)

theorem first_product (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hn : 0 < (pack l ps).length) :
    Raw cs ctx 61 2000 s [ylet "bp_0" (yvar (source ps.length 0))] (stored l ps s 1) := by
  have hi := List.getElem?_eq_getElem hn
  rw [stored,bank_succ (prefixes_get hn),bank_empty,accum_step hi,accum_zero,unit_left]
  exact Raw.init (by decide) (h.read ha (by decide) (by decide) hi)

#assert_axioms accum_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms stored_get [propext, Classical.choice, Quot.sound] native []
#assert_axioms Packed.stored_more [propext, Classical.choice, Quot.sound] native []
#assert_axioms first_product [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
