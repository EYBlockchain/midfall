import Midfall.Compiler.Coverage.Flow.PcsSimWalkAdvance

/-! Only requested rotations are stored. Already-computed entries at other indices remain intact. -/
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


namespace Walkers

open PcsProof (forward backward)
open Opening (byPower rotate)
open Vm.Execution (times)
variable {rs : List Int} {r r' : Int} {a₀ b₀ : Vm.Term} {root : State}
    {P Q : Int → Prop}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

theorem different (hr : r ∈ rs) (hr' : r' ∈ rs) (hn : r ≠ r') :
    rs.idxOf r ≠ rs.idxOf r' := by
  intro he
  apply hn
  apply Option.some.inj
  rw [← List.getElem?_idxOf hr,← List.getElem?_idxOf hr',he]

theorem absent (hr : r ∉ rs) : saved rs r = [] := by
  have hf : rs.findIdx? (fun y => y == r) = none := by
    apply List.findIdx?_eq_none_iff.mpr
    intro y hy
    exact Bool.eq_false_iff.mpr (fun he => hr ((eq_of_beq he) ▸ hy))
  rw [saved,hf]; rfl

theorem present (hr : r ∈ rs) :
    saved rs r = [mstoreAdd "ROT_POINTS_MPTR" (rs.idxOf r * wordBytes) (yvar "x_pow_of_omega")] := by
  have hf : rs.findIdx? (fun y => y == r) = some (rs.idxOf r) :=
    List.findIdx?_eq_some_of_exists ⟨r,hr,by simp⟩
  rw [saved,hf]; rfl

theorem place (h : Input cs l rs root) (ha : Invariant l rs root P a₀ s)
    (he : a₀ = rotate l (.value r))
    (hq : ∀ r' ∈ rs, Q r' → r' ≠ r → P r') :
    Reaches cs ctx 62 2600 s (saved rs r) (Invariant l rs root Q a₀) := by
  by_cases hr : r ∈ rs
  · rw [present hr]
    have hi := List.idxOf_lt_length_of_mem hr
    have hs : Safe (cellAt (baseAddr l) (rs.idxOf r)) 32 := cell_safe h.safe hi
    refine ⟨_, Raw.writeAt (by decide) h.refs.rot
      (Read.localAt (by decide) (by decide) h.refs.supply (by decide +kernel) ha.current) hs,
      ⟨ha.vars,ha.guards,ha.writes.trans (Writes.word.widen (cell_bound hi)),?_⟩⟩
    intro r' hr' hq'
    by_cases hn : r' = r
    · subst r'
      subst a₀
      exact load_insert
    · exact (cell_keep (different hr' hr hn)).load (ha.cells _ hr' (hq _ hr' hq' hn))
  · rw [absent hr]
    exact .nil (by decide) (ha.restrict (fun y hy hy' =>
      hq y hy hy' (fun he => hr (he ▸ hy))))

def Pos (i : Nat) (r : Int) : Prop := 0 ≤ r ∧ r ≤ i
def Neg (i : Nat) (r : Int) : Prop := -(i : Int) ≤ r

theorem origin (h : Input cs l rs s) :
    Reaches cs ctx 62 2600 s (setup ++ saved rs 0) (Invariant l rs s (Pos 0) (X l)) := by
  have h0 : Invariant l rs s (fun _ => False) (X l) {s with vars := locals l (X l)} :=
    ⟨rfl,rfl,.refl,fun _ _ he => he.elim⟩
  obtain ⟨t,ht,hp⟩ := place (ctx := ctx) (Q := Pos 0) h h0 (r := 0) rfl
    (fun y _ hy hy' => by unfold Pos at hy; omega)
  exact ⟨t,(start h).append ht,hp⟩

#assert_axioms origin [propext, Classical.choice, Quot.sound] native []

end Walkers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
