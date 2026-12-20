import Midfall.Compiler.Coverage.Flow.PcsSimInterpPrefix

/-! Execute every forward multiplication, ending at the product used by the single inversion call. -/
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
theorem each_product (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hi : 1 ≤ i) (hx : (PcsCode.batch ps.length)[i]? = some x) :
    Raw cs ctx 61 2000 (stored l ps s i) [PcsCode.product (i,x)] (stored l ps s (i+1)) := by
  have hh : i < (pack l ps).length := by
    rw [pack_size]; exact (List.getElem?_eq_some_iff.mp hx).choose
  have hs : source ps.length i = x := by rw [source,List.getD_eq_getElem?_getD,hx]; rfl
  subst x
  have hr := List.getElem?_eq_getElem hh
  have ht := h.stored_more i
  have he := stored_get (s := s) (i := i-1) (show i-1 < (pack l ps).length by omega)
    (show i-1 < i by omega)
  rw [Nat.sub_add_cancel hi] at he
  rw [show stored l ps s (i+1) =
      (stored l ps s i).push (numbered "bp_" i) (.field (times (accum (pack l ps) i)
        (pack l ps)[i])) from by
    rw [stored,bank_succ (prefixes_get hh),accum_step hr]; rfl]
  exact Raw.init (by decide)
    (Read.product (by decide) (by decide) ha ht.active.modulus
      (Read.named (by decide) (by decide) ha bp he).scalar
      (ht.read ha (by decide) (by decide) hr).scalar)

def full (l : Vm.Plan) (ps : List Int) (s : State) := stored l ps s (pack l ps).length

theorem products (ha : Supply Typing.common cs) (h : Packed l rs ps v s)
    (hn : 0 < (pack l ps).length) :
    Raw cs ctx 61 2000 s (prefixProducts ps.length) (full l ps s) := by
  have hh : 1 ≤ (PcsCode.batch ps.length).length := pack_size ▸ hn
  rw [prefixProducts,full,pack_size,←PcsTyping.single_map]
  apply (first_product ha h hn).append
  exact Raw.enumDrop (stored l ps s) (by decide) (PcsCode.batch ps.length) hh
    (fun _ hi _ hx => each_product ha h hi hx)

theorem read_product (ha : Supply Typing.common cs) (hn : 0 < (pack l ps).length) :
    Read ctx 0 (full l ps s)
      (slot cs 63 (yvar (numbered "bp_" ((PcsCode.batch ps.length).length - 1))))
      (.field (product (pack l ps))) := by
  have hj : (pack l ps).length-1 < (pack l ps).length := by omega
  have hf := stored_get (s := s) hj hj
  rw [Nat.sub_add_cancel hn,accum_full] at hf
  rw [←pack_size (l := l)]
  exact Read.named (by decide) (by decide) ha bp hf

#assert_axioms each_product [propext, Classical.choice, Quot.sound] native []
#assert_axioms products [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_product [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
