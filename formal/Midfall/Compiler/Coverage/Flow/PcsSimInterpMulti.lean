import Midfall.Compiler.Coverage.Flow.PcsSimInterpCompute
import Midfall.Compiler.Coverage.Flow.PcsSimInterpUpdate

/-! Multi-point interpolation computes the exact formal value and appends exactly its batch guard. -/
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
def multiCode (i : Nat) (ps rs : List Int) (k : Nat) :=
  ((enumIdx ps).map (PcsCode.difference rs) ++
    ((enumIdx ps).map (PcsCode.basis rs ps)).flatten ++
     prefixProducts ps.length ++ reverseCode ps.length ++ compute i k ps.length)

theorem multi_code (hn : 1 < ps.length) :
    PcsCode.interpolateSet i ps rs k = multiCode i ps rs k ++ [PcsCode.update] := by
  have he : (ps.length == 1) = false := by simp [show ps.length ≠ 1 by omega]
  simp only [PcsCode.interpolateSet,he,Bool.false_eq_true,ite_false,multiCode,PcsCode.horner,
    reverseCode,compute,denominatorCode,initEval,List.append_assoc]

theorem multi_value (hn : 1 < ps.length) :
    (make l i ps ts).value (x3At l) =
      value i (dxTerms l ps (.load (4,i))) (lbTerms l ps (.load (4,i))) ts := by
  rw [Row.value,size,ite_eq_right (by omega),pack_eq hn]
  simp only [value,dxTerms,lbTerms,make,List.toList_toArray]

theorem multi (h : s.vars = frame l rs v) (hv : v.value.canonical = some a₀) (hp : ps ⊆ rs)
    (hn : 1 < ps.length) (ht : ts.length = ps.length) (ha : DataAt cs ctx l i k ts s.heap)
    (hc : ctx.inverses.lookup ((make l i ps ts).guard (x3At l)) = some (make l i ps ts).inverse) :
    Raw cs ctx 62 2600 s [yblock (PcsCode.interpolateSet i ps rs k)]
      (finish l rs s ctx ((make l i ps ts).guard (x3At l))
        (termStep (x2At l) (x3At l) a₀ (make l i ps ts))) := by
  rw [Row.guard,pack_eq hn] at hc
  change _ = some (Vm.Term.load (4,i)) at hc
  have hs := ha.refs.supply
  have hg := Active.start h
  have hpck := packed (ps := ps) hg
  have hn' : 0 < (pack l ps).length := by rw [pack_size,PcsText.batch_length]; omega
  have hi := inverted (a₀ := .load (4,i)) (hpck.changed ctx (product (pack l ps)))
  have hb := differences (ctx := ctx) hs hg hp
  have hl := basis_all (ctx := ctx) hs
    (hg.more (.fields dx (by decide) (as₀ := deltas l ps))) hp hn
  have hr := (((hb.append hl).append (products hs hpck hn')).append
    (inverse hs hpck hn' hc)).append
    (compute_eval hi (ha.keep Writes.forget) dx_size lb_size ht (by omega))
  rw [multi_code hn,Row.guard,pack_eq hn,termStep,multi_value hn]
  exact block h hs hv hr (assessed_active hi) register_get rfl rfl rfl

#assert_axioms multi_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms multi_value [propext, Classical.choice, Quot.sound] native []
#assert_axioms multi [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
