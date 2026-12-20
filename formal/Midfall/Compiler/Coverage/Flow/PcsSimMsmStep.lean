import Midfall.Compiler.Coverage.Flow.PcsSimMsmCourse

/-! Show that appending the next staged pair stays within the scratch region and preserves all external sources. -/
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
theorem Setup.room (h : i+1 ≤ env.cap) :
    Encloses env.base env.bytes (env.pair i) 160 := by
  unfold Encloses Setup.pair Setup.bytes
  omega

theorem Setup.safe (h : Safe env.base env.bytes) (hi : i+1 ≤ env.cap) :
    Safe (env.pair i) 160 := h.inside (Setup.room hi)

theorem Ready.pair (h : Ready env i P s) (hi : i+1 ≤ env.cap)
    (hv : v.value.canonical = some a₀) (he : samePoint (scaled a₀ X) Q = true) :
    Ready env (i+1) (P ++ Q) (deposit s (env.pair i) X v) :=
  ⟨h.regs,h.guards,h.writes.trans (deposit_writes.widen (Setup.room hi)),
    deposit_append h.staged hv he⟩

theorem Ready.partialWrite (h : Ready env i P s) (hi : i+1 ≤ env.cap) :
    Writes env.origin.heap (s.copy (env.pair i) X).heap env.base env.bytes :=
  h.writes.trans (Writes.pointAt.widen
    ((Setup.room hi).trans (by unfold Encloses; omega)))

theorem Ready.regs_only (h : Ready env i P s)
    (hr : Registers env.l env.n env.val ls) :
    Ready env i P {s with vars := ls} :=
  ⟨hr,h.guards,h.writes,h.staged⟩

def PointSource (env : Setup) (p : Nat) :=
  InputPoint env.origin.heap p ∧ Outside p 128 env.base env.bytes

def WordSource (env : Setup) (p : Nat) :=
  InputWord env.origin.heap p ∧ Outside p 32 env.base env.bytes

theorem PointSource.use (h : PointSource env p)
    (hw : Writes env.origin.heap α env.base env.bytes) : InputPoint α p :=
  ⟨h.1.1,hw.readPoint h.2 h.1.2⟩

theorem WordSource.use (h : WordSource env p)
    (hw : Writes env.origin.heap α env.base env.bytes) : InputWord α p :=
  ⟨h.1.1,hw.load h.2 h.1.2⟩

#assert_axioms Setup.safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ready.pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ready.partialWrite [propext, Classical.choice, Quot.sound] native []
#assert_axioms Ready.regs_only [propext, Classical.choice, Quot.sound] native []
#assert_axioms PointSource.use [propext, Classical.choice, Quot.sound] native []
#assert_axioms WordSource.use [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
