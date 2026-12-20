import Midfall.Compiler.Coverage.Flow.PcsSimPairCall

/-! The left pairing input is a copy of pi and remains intact across all scratch operations. -/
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


namespace PairInputs

noncomputable section

open Opening (x3At x4At fullPower powTerm qAt weights qTerms dot vTerm Row Point unitPoint scaled)
open Interpolation (unit_left unit_right)
open Vm.Execution (plus times)
open PcsText (offset)
open Pcs.Render (powerCount rotations)

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {rs ps : List Int} {a₀ b₀ c₀ : Vm.Term} {as₀ bs₀ : List Vm.Term}
    {entry : CommitmentEntry} {es : List CommitmentEntry}
    {α β γ : Opening.Heap} {r₀' r₁ : Int}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}

open Fused (compare_append compare_refl deposit deposit_writes finalAddr vAddr)
open Opening (header)

def lhs (l : Vm.Plan) := pn l.memory.pairingLhsMptr
def rhs (l : Vm.Plan) := pn l.memory.pairingRhsMptr
def scratch (l : Vm.Plan) := l.memory.pcsPairingScratchMptr
def pi (l : Vm.Plan) := pn l.memory.piMptr
def generator (l : Vm.Plan) := Opening.header l .g1Base

def Protected (l : Vm.Plan) (p n : Nat) :=
  Outside p n (lhs l) 128 ∧ Outside p n (scratch l) 288

structure Layout (l : Vm.Plan) : Prop where
  lhsSafe : Safe (lhs l) 128
  rhsSafe : Safe (rhs l) 128
  temp : Safe (scratch l) 288
  lhsTemp : Outside (lhs l) 128 (scratch l) 288
  distinct : Outside (lhs l) 128 (rhs l) 128
  pi : Protected l (PairInputs.pi l) 128
  x3 : Protected l (pn l.memory.x3Mptr) 32
  g1 : Protected l (generator l) 128
  final : Protected l (finalAddr l) 128
  v : Protected l (vAddr l) 32

structure Input (cs : Source.Table) (l : Vm.Plan) (val : Vm.Term) (pt : Point)
    (s : State) : Prop where
  refs : Literals cs l
  gas : Gas cs
  vars : s.vars = []
  table : s.table = []
  bounds : Layout l
  pi : InputPoint s.heap (PairInputs.pi l)
  g1 : InputPoint s.heap (generator l)
  x3 : InputWord s.heap (pn l.memory.x3Mptr)
  final : Safe (finalAddr l) 128
  value : Safe (vAddr l) 32
  saved : Opening.pointAt s.heap (finalAddr l) = some pt
  stored : Opening.load s.heap (vAddr l) = some (.field val)

structure Stage (l : Vm.Plan) (s t : State) : Prop where
  vars : t.vars = []
  guards : t.guards = s.guards
  left : Opening.pointAt t.heap (lhs l) = some (unitPoint (pi l))
  writes : ∃ α, Writes s.heap α (lhs l) 128 ∧ Writes α t.heap (scratch l) 288

theorem Stage.keep (h : Stage l s t) (ho : Protected l p n) (hn : 0 < n) :
    Still s.heap t.heap p n := by
  obtain ⟨_,ha,hb⟩ := h.writes
  exact (ha hn ho.1).trans (hb hn ho.2)

theorem Stage.next (h : Stage l s t) (hl : Layout l)
    (hv : u.vars = t.vars) (hg : u.guards = t.guards)
    (hw : Writes t.heap u.heap (scratch l) 288) : Stage l s u := by
  obtain ⟨_,ha,hb⟩ := h.writes
  exact ⟨hv.trans h.vars,hg.trans h.guards,hw.readPoint hl.lhsTemp h.left,_,ha,hb.trans hw⟩

def leftCode := yexpr (yop Op.mcopy [yvar "PAIRING_LHS_MPTR",yvar "PI_MPTR",ylit g1Bytes])
def leftState (l : Vm.Plan) (s : State) := s.copy (lhs l) (unitPoint (pi l))

theorem left (h : Input cs l a₀ P s) :
    Raw cs ctx 62 2600 s [leftCode] (leftState l s) ∧ Stage l s (leftState l s) :=
  ⟨Raw.copy (by decide)
    (Read.const (by decide) (by decide) h.refs.lhs)
    (Read.const (by decide) (by decide) h.refs.pi)
    h.bounds.lhsSafe h.pi.1 h.pi.2,
    h.vars,rfl,point_insert,_,Writes.pointAt,Writes.refl⟩

#assert_axioms Stage.keep [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stage.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms left [propext, Classical.choice, Quot.sound] native []

end
end PairInputs

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
