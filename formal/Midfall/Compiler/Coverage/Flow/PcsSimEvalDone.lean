import Midfall.Compiler.Coverage.Flow.PcsSimEvalSave

/-! Both generated strategies realize the native matrix with disjoint scratch and output writes. -/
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


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

variable {o cap : Nat}

structure Output (l : Vm.Plan) (m p cap o : Nat) (es : List CommitmentEntry) (s t : State) : Prop where
  vars : t.vars = []
  table : t.table = []
  guards : t.guards = s.guards
  writes : ∃ β, Writes s.heap β p cap ∧ Writes β t.heap (baseAt l o) ((result l m es).length * 32)
  saved : Saved t.heap (baseAt l o) (result l m es)

theorem finish (h : Literals cs l) (hf : FreshVars ls)
    (hs : s.vars = []) (ht : s.table = []) (hu : t.guards = s.guards)
    (hw : Writes s.heap t.heap p cap)
    (hp : Safe (baseAt l o) ((result l m es).length * 32))
    (hr : Raw cs ctx 62 2600 s b (registers t ls (result l m es))) :
    ∃ u, Series cs ctx s [b ++ (List.range (result l m es).length).map (persist o)] u ∧
      Output l m p cap o es s u := by
  obtain ⟨u,hr',hp'⟩ := save (s := t) (ctx := ctx) h hf hp
  exact ⟨u.clear,.single (hr.append hr') hs ht,rfl,rfl,hp'.guards.trans hu,
    ⟨_,hw,hp'.writes⟩,hp'.saved_all⟩

theorem Separate.shrink (h : Separate l m es p cap) (he : q ≤ cap) : Separate l m es p q :=
  ⟨h.powers.shrink ⟨Nat.le_refl _,Nat.add_le_add_left he _⟩,
   fun a ha w hw => (h.cells a ha w hw).shrink ⟨Nat.le_refl _,Nat.add_le_add_left he _⟩⟩

theorem complete (h : Assets cs l entry.evals.length m (entry::es) s.heap)
    (hs : s.vars = []) (ht : s.table = []) (hp : Safe (baseAt l o) (entry.evals.length*32))
    (hc : (qEvalStrategy (entry::es) == QEvalStrategy.rolled) = true →
      (entry::es).length * entry.evals.length * 32 ≤ cap ∧
      Safe p cap ∧ Separate l m (entry::es) p cap) :
    ∃ t, Series cs ctx s [block3 p o entry es] t ∧ Output l m p cap o (entry::es) s t := by
  have hp' : Safe (baseAt l o) ((result l m (entry::es)).length * 32) := by rwa [result_size h]
  rw [block3]
  split
  next he =>
    obtain ⟨hl,hsafe,hsep⟩ := hc he
    have hh := hsafe.inside (show Encloses p cap p ((entry::es).length * entry.evals.length * 32)
      from ⟨Nat.le_refl _,Nat.add_le_add_left hl _⟩)
    obtain ⟨u,hu,hprep⟩ := prepare (ctx := ctx) h hh ht
    have hrun := (hprep.rolled h hh (hsep.shrink hl)).done (ctx := ctx) (hprep.vars.trans hs)
    have hh' := finish h.refs fresh_cursors hs ht hprep.guards
      (hprep.writes.widen ⟨Nat.le_refl _,Nat.add_le_add_left hl _⟩) hp' (hu.append hrun)
    rw [result_size h,← List.append_assoc] at hh'
    exact hh'
  next =>
    have hh := finish h.refs .nil hs ht rfl (Writes.refl (p := p) (n := cap)) hp'
      (straight (ctx := ctx) h hs)
    rw [result_size h] at hh
    exact hh

#assert_axioms complete [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
