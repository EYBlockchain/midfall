import Midfall.Compiler.Coverage.Flow.PcsSimMsmLimbValue

/-! Copy the indexed limb commitment and deposit the current coefficient. -/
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

open Opening (byPower)
variable {rj ri : Nat}
def limbAt (i : Nat) :=
  yop Op.add [yvar "QUOTIENT_LIMB_COMMS_MPTR_BASE",ylit (i*g1Bytes)]

theorem limb_read (h : Assets env) :
    Read env.ctx 0 s (slot env.cs 63 (limbAt i)) (.known (limbAddr env.l i)) := by
  rw [limbAddr,Nat.mul_comm 128]
  exact Read.add (by decide)
    (Read.const (D := 62) (by decide) (by decide) h.refs.limbs)
    (Read.number (by decide) (i*g1Bytes))

def limbBody (env : Setup) (k j i : Nat) :=
  pcsMsmPair (env.pair j) (limbAt i) (yvar (current k))

theorem limb_write (h : Assets env) (hi : i < env.l.meta_.numQuotients) :
    let a := coefficient rj ri
    let B := Current env k a (running env.l a i)
    Course env from_ (from_.1+1,from_.2 ++ limbBody env k from_.1 i)
      (expected rj ri [limb env.l i]) B B := by
  intro a B
  refine ⟨Nat.le_succ _,?_⟩
  intro s X hn hs hc
  have hp := (h.limbs i hi).use hs.writes
  let t := s.copy (env.pair from_.1) (unitPoint (limbAddr env.l i))
  have hh : Read env.ctx 0 t (slot env.cs 63 (yvar (current k)))
      (.field (running env.l a i)) :=
    Read.named (by decide) (by decide) h.refs.supply current_stem hc.get
  have hr := write_pair (Setup.safe h.safe hn) hp.1 hp.2 (limb_read (s := s) h) hh
  exact ⟨_,_,rfl,hr,hs.pair hn rfl compare_limb,hc⟩

#assert_axioms limb_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms limb_write [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
