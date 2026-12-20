import Midfall.Compiler.Coverage.Flow.PcsSimMemory

/-! Access footprints compose over adjacent byte intervals and preserve separated word slots. -/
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


variable {α β γ : Opening.Heap} {cell cell' : Opening.Cell} {point : Opening.Point}
    {val : Vm.Execution.Value} {l : Vm.Plan}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def Writes (α β : Opening.Heap) (p n : Nat) : Prop :=
  ∀ ⦃q m⦄, 0 < m → Outside q m p n → Still α β q m

theorem Writes.refl : Writes α α p n := fun _ _ _ _ => .refl

theorem Writes.trans (ha : Writes α β p n) (hb : Writes β γ p n) : Writes α γ p n :=
  fun _ _ hm hp => (ha hm hp).trans (hb hm hp)

theorem Writes.widen (ha : Writes α β p n) (hh : Encloses q m p n) : Writes α β q m :=
  fun _ _ hn ht => ha hn (ht.shrink hh)

theorem Writes.next (ha : Writes α β p n) (hb : Writes β γ (p+n) m) : Writes α γ p (n+m) :=
  (ha.widen (by unfold Encloses; omega)).trans (hb.widen (by unfold Encloses; omega))

theorem Writes.zero (ha : Writes α β p n) (hb : Writes β γ p m) :
    Writes α γ p (max n m) :=
  (ha.widen (by unfold Encloses; omega)).trans (hb.widen (by unfold Encloses; omega))

theorem Writes.insert (hp : 0 < cell.bytes) :
    Writes α (Opening.insert α p cell) p cell.bytes :=
  fun _ _ hn ho => Still.insert hn hp ho

theorem Writes.forget : Writes α (Opening.forget α p n) p n :=
  fun _ _ _ ho => Still.forgot ho

theorem Writes.word : Writes α (Opening.insert α p (.word val)) p 32 :=
  Writes.insert (by exact Nat.succ_pos _)

theorem Writes.pointAt : Writes α (Opening.insert α p (.point point)) p 128 :=
  Writes.insert (by exact Nat.succ_pos _)

theorem Writes.load (ha : Writes α β p n) (ho : Outside q 32 p n)
    (he : Opening.load α q = some val) : Opening.load β q = some val :=
  (ha (by decide) ho).load he

theorem Writes.readPoint (ha : Writes α β p n) (ho : Outside q 128 p n)
    (he : Opening.pointAt α q = some point) : Opening.pointAt β q = some point :=
  (ha (by decide) ho).pointAt he

def cellAt (p i : Nat) : Nat := p + i * 32

theorem cell_bound (hi : i < n) : Encloses p (n*32) (cellAt p i) 32 := by
  unfold Encloses cellAt; omega

theorem cell_outside (hi : i ≠ j) : Outside (cellAt p i) 32 (cellAt p j) 32 := by
  unfold Outside cellAt; omega

theorem cell_safe (hp : Safe p (n*32)) (hi : i < n) : Safe (cellAt p i) 32 :=
  hp.inside (cell_bound hi)

theorem cell_keep (hi : i ≠ j) :
    Still α (Opening.insert α (cellAt p j) (.word val)) (cellAt p i) 32 :=
  Writes.word (by decide) (cell_outside hi)

theorem cell_add (p i j : Nat) : cellAt (cellAt p i) j = cellAt p (i+j) := by
  unfold cellAt; omega

theorem cell_next (p i : Nat) : cellAt p (i+1) = cellAt p i + 32 := by
  unfold cellAt; omega

#assert_axioms Writes.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms cell_keep [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
