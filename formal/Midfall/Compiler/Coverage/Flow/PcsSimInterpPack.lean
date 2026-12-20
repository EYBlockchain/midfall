import Midfall.Compiler.Coverage.Flow.PcsSimInterpBasis

/-! Read arbitrary factors from the two input register banks in the generator's chosen order. -/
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
theorem bp : "bp_" ∈ stems := by decide +kernel
theorem dxi : "dx_inv_" ∈ stems := by decide +kernel
theorem lbi : "lbasis_inv_" ∈ stems := by decide +kernel

theorem unit_left (a : Vm.Term) : times (.lit 1) a = a := by
  cases a <;> simp [times]
theorem unit_right (a : Vm.Term) : times a (.lit 1) = a := by
  cases a <;> simp [times]

def pack (l : Vm.Plan) (ps : List Int) := deltas l ps ++ bases l ps

theorem pack_size : (pack l ps).length = (PcsCode.batch ps.length).length := by
  rw [pack,List.length_append,deltas_length,bases_size,PcsText.batch_length]

theorem pack_eq (hn : 1 < ps.length) :
    (make l i ps as₀).factors (x3At l) = pack l ps := by
  rw [Row.factors,size,ite_eq_right (by omega),deltas_eq,bases_eq,pack]

def source (n i : Nat) := (PcsCode.batch n).getD i ""

theorem source_left (h : i < n) : source n i = numbered "dx_" i := by
  simp [source,PcsCode.batch,List.getD_eq_getElem?_getD,List.getElem?_append_left,h,
    List.getElem?_eq_getElem]

theorem source_right (h : n ≤ i) (hi : i < n+n) : source n i = numbered "lbasis_" (i-n) := by
  have hh : i-n < n := by omega
  rw [source,List.getD_eq_getElem?_getD,PcsCode.batch,List.getElem?_append_right
    (by simpa using h)]
  simp [List.getElem?_eq_getElem,hh]

theorem source_atom (hi : i < n+n) : atom (source n i) = true := by
  rcases Nat.lt_or_ge i n with h|h
  · rw [source_left h]; exact PcsText.suffix_atom dx _
  · rw [source_right h hi]; exact PcsText.suffix_atom lb _

theorem source_apart (h : x ∈ stems) (hd : x ≠ "dx_") (hl : x ≠ "lbasis_")
    (hi : i < n+n) : Apart (source n i) (fields x as₀) := by
  rcases Nat.lt_or_ge i n with h'|h'
  · rw [source_left h']; exact names_other h dx hd
  · rw [source_right h' hi]; exact names_other h lb hl

structure Packed (l : Vm.Plan) (rs ps : List Int) (v : Reading) (s : State) : Prop where
  active : Active l rs v s
  factors : ∀ ⦃j x⦄, (pack l ps)[j]? = some x → get (source ps.length j) s.vars = some (.field x)

theorem packed (h : Active l rs v s) :
    Packed l rs ps v
      (extend (extend s (fields "dx_" (deltas l ps))) (fields "lbasis_" (bases l ps))) := by
  refine ⟨(h.more (.fields dx (by decide))).more (.fields lb (by decide)),?_⟩
  intro j x hx
  have hj := (List.getElem?_eq_some_iff.mp hx).choose
  rw [pack_size,PcsText.batch_length] at hj
  rw [pack] at hx
  dsimp only [extend]
  rcases Nat.lt_or_ge j ps.length with h'|h'
  · rw [List.getElem?_append_left (by rw [deltas_length]; exact h')] at hx
    rw [source_left h',(show Apart (numbered "dx_" j) (fields "lbasis_" (bases l ps)) from
      names_other lb dx (by decide)).get]
    exact fields_get dx hx
  · rw [List.getElem?_append_right (by rw [deltas_length]; exact h'),deltas_length] at hx
    rw [source_right h' hj]
    exact fields_get lb hx

#assert_axioms unit_left [propext, Classical.choice, Quot.sound] native []
#assert_axioms unit_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms pack_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms source_atom [propext, Classical.choice, Quot.sound] native []
#assert_axioms packed [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
