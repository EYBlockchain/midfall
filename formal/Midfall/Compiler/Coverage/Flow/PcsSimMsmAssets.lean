import Midfall.Compiler.Coverage.Flow.PcsSimMsmStep

/-! Separate static provenance of commitments from scratch writes, including the selector column address and split limbs. -/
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


namespace Fused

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
    {v w r₀ : Reading} {ls ks : Locals}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}

open PcsCode (Cursor finalPass)
variable {v₂ : Vm.Execution.Value} {from_ mid to_ : Cursor}
    {A B C : State → Prop} {col : EcPoint} {dst : Nat}

variable {env : Setup}
def limbAddr (l : Vm.Plan) (i : Nat) := pn l.memory.quotientLimbCommsMptrBase + 128*i
def limbTerm (l : Vm.Plan) (i : Nat) :=
  times (residue l) (fullPower (splitTerm l) i)
def limb (l : Vm.Plan) (i : Nat) := (limbAddr l i,limbTerm l i)
def linear (l : Vm.Plan) : Point :=
  (List.range l.meta_.numQuotients).map (limb l) ++
  l.meta_.simpleSelectorCols.map (Opening.selector l)
def source (l : Vm.Plan) (col : EcPoint) :=
  Opening.pointOf (linear l) (PcsProof.tagged l.data col)

def sourceOf (env : Setup) (col : EcPoint) :=
  if ecPointBeq col g1Identity then source env.l col = []
  else if ecPointBeq col (linearizationComm env.l.data) then source env.l col = linear env.l
  else ∃ p, source env.l col = unitPoint p ∧
    slot env.cs 63 (commExpr col) = ylit p ∧ PointSource env p

def sel (l : Vm.Plan) (j : Nat) := cellAt l.memory.selectorAccMptr j
def fixed (l : Vm.Plan) (k : Nat) := Opening.fixedBase l + 128*k

structure Selector (env : Setup) (j k : Nat) : Prop where
  ptr : slot env.cs 63 (ptrExpr (env.l.data.fixedComms.getD k g1Identity).base) =
    ylit (fixed env.l k)
  address : Vm.Execution.selectorSlot env.l k = sel env.l j
  point : PointSource env (fixed env.l k)
  word : WordSource env (sel env.l j)

structure Assets (env : Setup) : Prop where
  refs : Literals env.cs env.l
  safe : Safe env.base env.bytes
  powers : Powers.Values env.l env.m env.origin.heap
  bound : Safe (Powers.addr env.l) (env.m*32)
  away : Outside (Powers.addr env.l) (env.m*32) env.base env.bytes
  limbs : ∀ i, i < env.l.meta_.numQuotients → PointSource env (limbAddr env.l i)
  selectors : ∀ (jk : Nat × Nat), jk ∈ enumIdx env.l.meta_.simpleSelectorCols →
    Selector env jk.1 jk.2
  f : PointSource env (pn env.l.memory.fComMptr)

theorem Assets.power (h : Assets env) (hi : 0 < i) (hj : i < env.m)
    (hw : Writes env.origin.heap s.heap env.base env.bytes)
    (hd : d+2 < 32) (hD : 0 < D) :
    Read env.ctx d s (slot env.cs (D+2) (x1Pow i)) (.field (powTerm 2 i)) :=
  Read.wordAt hd hD h.refs.powers (cell_safe h.bound hj)
    (hw.load (h.away.symm.shrink (cell_bound hj)).symm (h.powers _ hi hj))

#assert_axioms Assets.power [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
