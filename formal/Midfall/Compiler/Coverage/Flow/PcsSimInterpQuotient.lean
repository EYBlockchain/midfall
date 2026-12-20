import Midfall.Compiler.Coverage.Flow.PcsSimInterpProducts
import Midfall.Compiler.Coverage.Flow.PcsSimInterpSuffix

/-! Preserve access to the running quotient, the forward products, and the original factors during reverse traversal. -/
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
def during (l : Vm.Plan) (ps : List Int) (s : State)
    (q : Vm.Term) (i : Nat) (ys : List Vm.Term) :=
  extend ((full l ps s).push "bq" (.field q)) (suffix ps.length i ys)

theorem during_active (h : Packed l rs ps v s) :
    Active l rs v (during l ps s a₀ i as₀) :=
  ((h.stored_more _).active.push (by decide +kernel) (by decide +kernel)).more suffix_fresh

theorem during_bq :
    get "bq" (during l ps s a₀ i as₀).vars = some (.field a₀) := by
  dsimp only [during,extend]
  rw [(suffix_static (by decide +kernel : stem "bq" ∉ stems)).get]
  exact get_head

theorem during_set :
    set "bq" (.field b₀) (during l ps s a₀ i as₀).vars =
      some (during l ps s b₀ i as₀).vars := by
  exact (suffix_static (by decide +kernel : stem "bq" ∉ stems)).set set_head

theorem during_prefix (hi : 1 ≤ j) (hj : j ≤ (pack l ps).length) :
    get (numbered "bp_" (j-1)) (during l ps s a₀ i as₀).vars = some (.field (accum (pack l ps) j)) := by
  have hn : j-1 < (pack l ps).length := by omega
  have hh := stored_get (s := s) hn hn
  rw [Nat.sub_add_cancel hi] at hh
  dsimp only [during,extend,State.push]
  rw [(suffix_number bp (by decide) (by decide)).get,
    get_next (numbered_static bp (by decide +kernel) _)]
  exact hh

theorem during_source (h : Packed l rs ps v s) (hj : (pack l ps)[j]? = some b₀) :
    get (source ps.length j) (during l ps s a₀ i as₀).vars = some (.field b₀) := by
  have hh : Apart (source ps.length j) (("bq",Reading.field a₀)::suffix ps.length i as₀) := by
    rcases Nat.lt_or_ge j ps.length with hlt|hle
    · rw [source_left hlt]
      exact .cons (numbered_static dx (by decide +kernel) _)
        (suffix_number dx (by decide) (by decide))
    · have hhi := (List.getElem?_eq_some_iff.mp hj).choose
      rw [pack_size,PcsText.batch_length] at hhi
      rw [source_right hle hhi]
      exact .cons (numbered_static lb (by decide +kernel) _)
        (suffix_number lb (by decide) (by decide))
  have he : Apart (source ps.length j) (suffix ps.length i as₀ ++ [("bq",.field a₀)]) := by
    simp only [Apart,List.map_cons,List.mem_cons,not_or] at hh
    exact .append hh.2 (.cons hh.1 .nil)
  have ht := he.get.trans ((h.stored_more (pack l ps).length).factors hj)
  rw [List.append_assoc] at ht
  exact ht

#assert_axioms during_active [propext, Classical.choice, Quot.sound] native []
#assert_axioms during_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms during_source [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
