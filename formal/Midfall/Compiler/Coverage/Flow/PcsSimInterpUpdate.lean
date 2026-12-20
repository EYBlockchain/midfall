import Midfall.Compiler.Coverage.Flow.PcsSimInterpAdjust

/-! Apply the final Horner update and close each inner block, removing its temporary bindings. -/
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
theorem frame_set :
    set "f_eval" w (frame l rs v) = some (frame l rs w) :=
  (names_fixed rotStem (by decide +kernel : stem "f_eval" ∉ stems)).set rfl

theorem frame_length :
    (frame l rs v).length = rs.length + 4 := by
  rw [frame,List.length_append,fields_length,List.length_map]; rfl

theorem pop (h : s.vars = frame l rs v) :
    s.pop {t with vars := ls ++ frame l rs w} = running l rs t w := by
  rw [State.pop,h,List.length_append,frame_length,frame_length,
    Nat.add_sub_cancel,List.drop_left]
  rfl

theorem update (ha : Supply Typing.common cs) (h : Active l rs v t)
    (hv : v.value.canonical = some a₀) (he : get "eval" t.vars = some (.field b₀))
    (hs : s.vars = frame l rs v) :
    ∃ u, Raw cs ctx 61 2000 t [PcsCode.update] u ∧
      s.pop u = running l rs t (.field (plus (times a₀ (x2At l)) b₀)) := by
  have hh := h.shift (ctx := ctx) ha hv he
  obtain ⟨ls,hl,hr⟩ := h
  refine ⟨{t with vars := ls ++ frame l rs (.field (plus (times a₀ (x2At l)) b₀))},
    Raw.assign (by decide) hh ?_,pop hs⟩
  rw [hr]
  exact (hl.static _ (by decide +kernel)).set frame_set

def finish (l : Vm.Plan) (rs : List Int) (s : State) (ctx : Context)
    (q a : Vm.Term) := running l rs (changed s ctx q) (.field a)

theorem block (hs : s.vars = frame l rs v) (ha : Supply Typing.common cs)
    (hv : v.value.canonical = some a₀)
    (hr : Raw cs ctx 61 2000 s a t)
    (h : Active l rs v t) (he : get "eval" t.vars = some (.field b₀))
    (ht : t.heap = Opening.forget s.heap ctx.scratch 192)
    (hg : t.guards = s.guards ++ [p₀]) (hh : t.table = []) :
    Raw cs ctx 62 2600 s [yblock (a ++ [PcsCode.update])]
      (finish l rs s ctx p₀ (plus (times a₀ (x2At l)) b₀)) := by
  obtain ⟨u,hu,hu'⟩ := update (ctx := ctx) ha h hv he hs
  have eq : running l rs t (.field (plus (times a₀ (x2At l)) b₀)) =
      finish l rs s ctx p₀ (plus (times a₀ (x2At l)) b₀) := by
    simp only [finish,changed,running,ht,hg,hh]
  rw [←eq,←hu']
  exact (hr.append hu).block (by decide) (by decide)

#assert_axioms frame_set [propext, Classical.choice, Quot.sound] native []
#assert_axioms update [propext, Classical.choice, Quot.sound] native []
#assert_axioms block [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
