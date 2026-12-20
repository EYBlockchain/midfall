import Midfall.Compiler.Coverage.Flow.PcsSimInterpLookup

/-! Keep the shared point registers and Horner accumulator visible under each temporary register bank. -/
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

def extend (s : State) (ls : Locals) : State := {s with vars := ls ++ s.vars}

theorem extend_nil : extend s [] = s := rfl
theorem extend_cons : extend s ((x,v)::ls) = (extend s ls).push x v := rfl
theorem extend_append : extend s (ls ++ ks) = extend (extend s ks) ls := by
  simp only [extend,List.append_assoc]

def inputs (l : Vm.Plan) (v : Reading) : Locals :=
  [("Q_EVAL_CPTR",.literal l.proofLayout.qEvalCptr),("f_eval",v),
   ("x3",.field (x3At l)),("x2",.field (x2At l))]

def frame (l : Vm.Plan) (rs : List Int) (v : Reading) : Locals :=
  fields "rot_pt_" (rs.map (point l)) ++ inputs l v

def fixed : List String := ["r","x2","x3","Q_EVAL_CPTR","f_eval"]

theorem fixedStem (h : x ∈ fixed) : stem x ∉ stems :=
  (show ∀ x ∈ fixed, stem x ∉ stems by decide +kernel) x h

theorem rotStem : "rot_pt_" ∈ stems := by decide +kernel

structure Fresh (ls : Locals) : Prop where
  static : ∀ x ∈ fixed, Apart x ls
  points : ∀ i, Apart (numbered "rot_pt_" i) ls

theorem Fresh.nil : Fresh [] := ⟨fun _ _ => .nil,fun _ => .nil⟩

theorem Fresh.append (h : Fresh ls) (h' : Fresh ks) : Fresh (ls ++ ks) :=
  ⟨fun _ hx => (h.static _ hx).append (h'.static _ hx),
    fun _ => (h.points _).append (h'.points _)⟩

theorem Fresh.fields (hx : x ∈ stems) (hn : x ≠ "rot_pt_") :
    Fresh (PcsSim.fields x as₀) :=
  ⟨fun _ he => names_fixed hx (fixedStem he),fun _ => names_other hx rotStem hn⟩

theorem Fresh.numbered (hx : x ∈ stems) (hn : x ≠ "rot_pt_") (h : Fresh ls) :
    Fresh ((PcsCode.numbered x i,v)::ls) := by
  exact ⟨fun _ he => .cons (Ne.symm (numbered_static hx (fixedStem he) _)) (h.static _ he),
    fun _ => .cons (numbered_ne rotStem hx (Ne.symm hn) _ _) (h.points _)⟩

theorem Fresh.single (hx : x ∉ fixed) (hs : stem x ∉ stems) (h : Fresh ls) :
    Fresh ((x,v)::ls) :=
  ⟨fun _ he => .cons (fun h => hx (h ▸ he)) (h.static _ he),
    fun _ => .cons (numbered_static rotStem hs _) (h.points _)⟩

def Active (l : Vm.Plan) (rs : List Int) (v : Reading) (s : State) :=
  ∃ ls, Fresh ls ∧ s.vars = ls ++ frame l rs v

theorem Active.start (h : s.vars = frame l rs v) : Active l rs v s := ⟨[],.nil,h⟩

theorem Active.more (h : Active l rs v s) (he : Fresh ks) : Active l rs v (extend s ks) := by
  obtain ⟨ls,hl,hr⟩ := h
  exact ⟨_,he.append hl,by rw [extend]; dsimp only; rw [hr,List.append_assoc]⟩

theorem Active.push (h : Active l rs v s) (hx : x ∉ fixed) (hs : stem x ∉ stems) :
    Active l rs v (s.push x w) := h.more (Fresh.single hx hs .nil)

theorem Active.fixed_get (h : Active l rs v s) (hx : x ∈ fixed) :
    get x s.vars = get x (inputs l v) := by
  obtain ⟨ls,hl,hr⟩ := h
  rw [hr,(hl.static _ hx).get,frame]
  exact (names_fixed rotStem (fixedStem hx)).get

theorem Active.modulus (h : Active l rs v s) : get "r" s.vars = some R := by
  rw [h.fixed_get (by decide +kernel)]; rfl

theorem Active.pointAt (h : Active l rs v s) (hr : r₀' ∈ rs) :
    get (rotRef rs r₀') s.vars = some (.field (point l r₀')) := by
  obtain ⟨ls,hl,he⟩ := h
  have hf : rs.findIdx? (fun y => y == r₀') = some (rs.idxOf r₀') :=
    List.findIdx?_eq_some_of_exists ⟨r₀',hr,by simp⟩
  rw [rotRef,hf,Option.getD_some,he,(hl.points _).get,frame]
  exact fields_get rotStem (by rw [List.getElem?_map,List.getElem?_idxOf hr]; rfl)

#assert_axioms Active.more [propext, Classical.choice, Quot.sound] native []
#assert_axioms Active.pointAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Active.modulus [propext, Classical.choice, Quot.sound] native []

end
end Interpolation

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
