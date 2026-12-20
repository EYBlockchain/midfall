import Midfall.Compiler.Coverage.Flow.PcsSimControl

/-! Block summaries compose without carrying local variables or staged pointers across sibling scopes. -/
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

variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def State.clear (s : State) : State := {s with vars := [], table := []}

theorem Raw.release (ha : Raw cs ctx d k s a t) :
    Raw cs ctx d k s a {t with table := []} := by
  intro D hd
  have hb := ha D hd
  refine ⟨Seq.simple hb,Seq.replay (t := t) hb,?_⟩
  intro amb xs h hs
  exact (Seq.access hb hs).weaken (fun _ _ hy => ⟨hy.vars,fun _ _ he => by cases he⟩) (Nat.le_refl _)

theorem Raw.close (ha : Raw cs ctx 62 2600 s a t) (hs : s.vars = []) :
    Raw cs ctx 63 3000 s [yblock a] t.clear := by
  have he : s.pop {t with table := []} = t.clear := by simp [State.pop,State.clear,hs]
  rw [← he]
  exact ha.release.block (by decide) (by decide)

def PermissionsOK (cs : Source.Table) (b : Body) : Prop :=
  Supply Typing.common cs → Typing.region 62 Typing.common Typing.main b = true →
    Access.Pcs (Inline.inlineContractConstants cs b)

structure Series (cs : Source.Table) (ctx : Context) (s : State) (bs : List Body) (t : State) : Prop where
  runs : Raw cs ctx 63 3000 s (bs.map YulSemantics.Stmt.block) t
  access : ∀ b ∈ bs, PermissionsOK cs b

variable {as bs : List Body}

theorem Series.nil : Series cs ctx s [] s :=
  ⟨Raw.nil (by decide),fun _ h => by cases h⟩

theorem Series.single (ha : Raw cs ctx 62 2600 s a t) (hs : s.vars = []) (ht : s.table = []) :
    Series cs ctx s [a] t.clear := by
  refine ⟨ha.close hs,?_⟩
  intro b hb
  obtain rfl := List.mem_singleton.mp hb
  exact ha.pcs hs ht (by decide)

theorem Series.append (ha : Series cs ctx s as t) (hb : Series cs ctx t bs u) :
    Series cs ctx s (as ++ bs) u := by
  refine ⟨by rw [List.map_append]; exact ha.runs.append hb.runs,?_⟩
  intro b hx
  exact (List.mem_append.mp hx).elim (ha.access b) (hb.access b)

theorem Series.cons (ha : Series cs ctx s [a] t) (hb : Series cs ctx t bs u) :
    Series cs ctx s (a::bs) u := ha.append hb

theorem Series.run (hb : Series cs ctx s bs t) (hs : s.vars = []) (hg : s.guards = [])
    (hc : Supply Typing.common cs)
    (ht : ∀ b ∈ bs, Typing.region 62 Typing.common Typing.main b = true) :
    let body := Inline.inlineContractConstants cs [.block (bs.map YulSemantics.Stmt.block)]
    Opening.run ctx (Opening.testFuel body) s.heap body = some (t.heap,t.guards) := by
  have he := Typing.pcs ht
  dsimp only
  rw [Typing.mapSeq_eq hc (by decide +kernel) he]
  have hw := hb.runs.block (by decide) (n := 4096) (by decide) 64 (by decide)
  exact hw.run hs (by simp [State.pop,hs]) hg (by decide)

theorem Series.permissions (hb : Series cs ctx s bs t)
    (hc : Supply Typing.common cs)
    (ht : ∀ b ∈ bs, Typing.region 62 Typing.common Typing.main b = true) :
    ∀ b ∈ bs, Access.Pcs (Inline.inlineContractConstants cs b) :=
  fun b hm => hb.access b hm hc (ht b hm)

#assert_axioms Series.run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Series.permissions [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
