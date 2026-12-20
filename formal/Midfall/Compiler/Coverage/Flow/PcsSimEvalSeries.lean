import Midfall.Compiler.Coverage.Flow.PcsSimEvalInputs

/-! Prefix invariant for the whole list of evaluation body slices. -/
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


namespace Evaluations

open Opening (weights powTerm)
open Vm.Execution (plus times)
open PcsProof (scalar vector combineRow content matrix evalAddr)
open PcsCode (evaluationName block3 foldAt seed persist staged stage advance cursor)
variable {es : List CommitmentEntry} {entry : CommitmentEntry} {wd : Generator.Word}
  {α β : Opening.Heap} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term}


open Pcs.Render (powerCount)
open PcsText (offset slots)
variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping} {rs : List Int}
  {cap o : Nat}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

theorem iteration {α : Type} {line : Nat × α → Body}
    (inv : Nat → State → Prop) (zs : List α) (hs : inv 0 s)
    (h : ∀ j a, zs[j]? = some a → ∀ t, inv j t →
      ∃ u, Series cs ctx t [line (j,a)] u ∧ inv (j+1) u) :
    ∃ t, Series cs ctx s ((enumIdx zs).map line) t ∧ inv zs.length t := by
  induction zs using List.reverseRecOn with
  | nil => exact ⟨s,.nil,hs⟩
  | append_singleton zs a ih =>
    obtain ⟨t,ht,hi⟩ := ih (fun j y hy => h j y (by
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).choose]; exact hy))
    obtain ⟨u,hu,hi'⟩ := h zs.length a (by simp) t hi
    rw [PcsTyping.enum_append,List.length_append,List.length_singleton,List.map_append,
      List.map_singleton]
    exact ⟨u,ht.append hu,hi'⟩

structure Prefix (l : Vm.Plan) (out : Generator.IntermediateSets) (bs : Pcs.Render.Grouping)
    (s : State) (i : Nat) (t : State) : Prop where
  vars : t.vars = []
  table : t.table = []
  guards : t.guards = s.guards
  change : Change l out bs s.heap t.heap
  saved : ∀ j es, bs[j]? = some es → j < i →
    Saved t.heap (baseAt l (offset out j)) (result l (powerCount bs) es)

theorem Prefix.start (hs : s.vars = []) (ht : s.table = []) :
    Prefix l out bs s 0 s :=
  ⟨hs,ht,rfl,.refl,fun _ _ _ hi => by omega⟩

theorem Prefix.next (h : Input cs l out bs s) (he : bs[i]? = some es)
    (hr : out.pointSets[i]? = some rs) (ht : Prefix l out bs s i t)
    (hu : Output l (powerCount bs) (tableBase l) (capacity out bs) (offset out i) es t u) :
    Prefix l out bs s (i+1) u := by
  obtain ⟨β,hw,hf⟩ := hu.writes
  rw [h.size he hr] at hf
  refine ⟨hu.vars,hu.table,hu.guards.trans ht.guards,ht.change.trans ?_,?_⟩
  · intro p n hn hp
    exact (hw hn hp.1).trans (hf hn (hp.2.shrink (offset_small hr)))
  intro j a hj hj'
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj') with rfl|hj'
  · cases Option.some.inj (he.symm.trans hj)
    exact hu.saved
  have hjs : j < out.pointSets.length := h.planned.groups.size ▸
    (List.getElem?_eq_some_iff.mp hj).choose
  have hs := List.getElem?_eq_getElem hjs
  have hlen := h.size hj hs
  refine ((ht.saved j a hj hj').keep hw ?_).keep hf ?_
  · rw [hlen]
    exact (h.apart.symm.shrink (offset_small hs)).symm
  · rw [hlen]
    exact offset_distinct hs hr hj'

#assert_axioms iteration [propext, Classical.choice, Quot.sound] native []
#assert_axioms Prefix.next [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
