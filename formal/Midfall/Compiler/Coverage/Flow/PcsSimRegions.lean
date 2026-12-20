import Midfall.Compiler.Coverage.Flow.PcsSimPairRun
import Midfall.Compiler.Coverage.Flow.PcsTyping
import Midfall.Compiler.Coverage.SyntaxBounds
import Midfall.Compiler.Accumulator.PcsFrame

/-! PCS uses two disjoint placements for long-lived arrays. Source cells and all retained markers lie outside either placement. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open PlanNew (pn)
open Permissions (boundary)
open Opening (Context wordAt unitPoint Point Row)
open Pcs.Render (rotations powerCount)
open PcsProof (atPlan Specs Frame)
open Vm.Execution (selectorSlot resultSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {l : Vm.Plan} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {ctx : Context} {s t u : State}
    {v : Key} {n a k i j p q m : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {z : Site} {o : CertOut}
    {δ : Fr r} {pro : Opening.Program}
    {α β γ : Opening.Heap} {P Q : Point} {rows : List Row}
    {es : List CommitmentEntry} {c : CommitmentEntry} {wd : Generator.Word}
    {rs : List Int} {r' : Int}

def temp (z : Site) := tmpBase z.s z.a

def width (out : Generator.IntermediateSets) := (rotations out).length*32
def powersSize (bs : Pcs.Render.Grouping) := powerCount bs*32
def evalSize (out : Generator.IntermediateSets) := Evaluations.total out*32
def msmSize (l : Vm.Plan) (bs : Pcs.Render.Grouping) := Fused.termCount l bs*160

def Live (z : Site) (p n : Nat) :=
  z.v ≤ p ∧ p+n ≤ temp z ∧ (p+n ≤ z.t+1216 ∨ z.t+6432 ≤ p)

def Keeps (z : Site) (α β : Opening.Heap) :=
  ∀ ⦃p n⦄, Live z p n → 0 < n → Still α β p n

theorem Keeps.refl : Keeps z α α := fun _ _ _ _ => .refl

theorem Keeps.trans (h : Keeps z α β) (h' : Keeps z β γ) : Keeps z α γ :=
  fun _ _ hp hn => (h hp hn).trans (h' hp hn)

structure Windows (z : Site) (l : Vm.Plan) (out : Generator.IntermediateSets)
    (bs : Pcs.Render.Grouping) : Prop where
  rot : z.t+1664 ≤ Walkers.baseAddr l
  powers : Walkers.baseAddr l + width out ≤ Powers.addr l
  evals : Powers.addr l + powersSize bs ≤ Evaluations.addr l
  limit : Evaluations.addr l + evalSize out < 2^256
  mode : Evaluations.addr l + evalSize out ≤ z.t+6432 ∨
    (temp z + Evaluations.capacity out bs ≤ Walkers.baseAddr l ∧
     temp z + msmSize l bs ≤ Walkers.baseAddr l)

structure Geometry (z : Site) (l : Vm.Plan) (out : Generator.IntermediateSets)
    (bs : Pcs.Render.Grouping) : Prop where
  addrs : Addresses z.s l.memory z.v z.t z.a
  start : 4384 ≤ z.v
  theta : z.v + 992 ≤ z.t
  limit : temp z < 2^240
  table : Evaluations.tableBase l = temp z
  final : Fused.baseAddr l = temp z
  pair : PairInputs.scratch l = 4096
  inverse : Opening.scratch l = z.v - 256
  sizes : Pcs.Limited (Pcs.requirements l.meta_ l.data out bs)
  windows : Windows z l out bs

theorem before_temp (z : Site) : z.edge ≤ temp z := by
  have he : z.edge ≤ selBase z.s z.a := selector_bound _ _
  have := temp_bound z.s z.a
  unfold temp
  omega

theorem first_early (z : Site) : z.t+7040 ≤ temp z := by
  have := z.evals_le
  have := before_temp z
  unfold Site.edge at *
  omega

theorem Live.safe (h : Live z p n) (hg : Geometry z l out bs) : Safe p n := by
  have := hg.start
  have := hg.limit
  unfold Live at h
  unfold Safe Permissions.boundary
  omega

theorem Keeps.word (h : Keeps z α β) (hp : Live z p 32) (ha : InputWord α p) :
    InputWord β p := ⟨ha.1,(h hp (by decide)).load ha.2⟩

theorem Keeps.point (h : Keeps z α β) (hp : Live z p 128) (ha : InputPoint α p) :
    InputPoint β p := ⟨ha.1,(h hp (by decide)).pointAt ha.2⟩

#assert_axioms Keeps.trans [propext, Classical.choice, Quot.sound] native []
#assert_axioms before_temp [propext, Classical.choice, Quot.sound] native []
#assert_axioms first_early [propext, Classical.choice, Quot.sound] native []
#assert_axioms Live.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Keeps.word [propext, Classical.choice, Quot.sound] native []
#assert_axioms Keeps.point [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

