import Midfall.Compiler.Coverage.Flow.PcsSimInterpMulti
import Midfall.Compiler.Coverage.Flow.PcsSimInterpSingle

/-! Each indexed set selects the row that supplied its inverse and stored evaluations. -/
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

variable {rows : List Row}
theorem per_set (h : s.vars = frame l rs v) (hv : v.value.canonical = some a₀) (hp : ps ⊆ rs)
    (hn : 0 < ps.length) (ht : ts.length = ps.length) (ha : DataAt cs ctx l i k ts s.heap)
    (hc : ctx.inverses.lookup ((make l i ps ts).guard (x3At l)) = some (make l i ps ts).inverse) :
    Raw cs ctx 62 2600 s [yblock (pcsSetBlockAst i ps rs k)]
      (finish l rs s ctx ((make l i ps ts).guard (x3At l))
        (termStep (x2At l) (x3At l) a₀ (make l i ps ts))) := by
  rw [PcsCode.set_eq]
  by_cases hh : 1 < ps.length
  · exact multi h hv hp hh ht ha hc
  obtain ⟨r,rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 by omega)
  obtain ⟨a,rfl⟩ := List.length_eq_one_iff.mp ht
  exact single h hv (hp List.mem_cons_self) ha hc

def forSet (out : Generator.IntermediateSets) (i : Nat) :=
  [yblock (pcsSetBlockAst i (out.pointSets.getD i []) (rotations out) (offset out i))]

structure Sets (cs : Source.Table) (ctx : Context) (l : Vm.Plan)
    (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping) (rows : List Row)
    (s : State) : Prop where
  indexed : Indexed l out bs rows
  inverses : ctx.inverses = rows.map (fun r => (r.guard (x3At l),r.inverse))
  values : ∀ ⦃i ps es⦄, out.pointSets[i]? = some ps → bs[i]? = some es →
    (result l (powerCount bs) es).length = ps.length ∧
    DataAt cs ctx l i (offset out i) (result l (powerCount bs) es) s.heap

theorem Sets.step (h : Sets cs ctx l out bs rows s) (hi : i < out.pointSets.length)
    (hv : v.value.canonical = some a₀) (ht : t.vars = frame l (rotations out) v)
    (hw : Writes s.heap t.heap ctx.scratch 192) :
    ∃ row, rows[i]? = some row ∧ Raw cs ctx 62 2600 t (forSet out i)
      (finish l (rotations out) t ctx (row.guard (x3At l))
        (termStep (x2At l) (x3At l) a₀ row)) := by
  have hp := List.getElem?_eq_getElem hi
  have he := List.getElem?_eq_getElem (show i < bs.length from by
    rw [h.indexed.plan.groups.size]; exact hi)
  have hr := h.indexed.group hp he
  have hc := h.indexed.lookup h.inverses (List.mem_of_getElem? hr)
  obtain ⟨hlen,ha⟩ := h.values hp he
  refine ⟨_,hr,?_⟩
  have hn := (h.indexed.plan.indexed.rows _ (List.mem_of_getElem? hp)).1
  have hs : out.pointSets[i] ⊆ rotations out :=
    fun _ hu => Pcs.Render.rotations_mem.mpr ⟨_,List.mem_of_getElem? hp,hu⟩
  rw [forSet,List.getD_eq_getElem?_getD,hp,Option.getD_some]
  exact per_set ht hv hs hn hlen (ha.keep hw) hc

#assert_axioms per_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms Sets.step [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
