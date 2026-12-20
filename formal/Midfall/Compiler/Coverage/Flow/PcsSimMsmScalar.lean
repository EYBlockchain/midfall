import Midfall.Compiler.Coverage.Flow.PcsSimMsmAssets

/-! All four scalar cases select the exact x1 and x4 powers, including set zero and commitment zero. -/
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
theorem Assets.scalar (h : Assets env)
    (hr : Registers env.l env.n env.val s.vars)
    (hw : Writes env.origin.heap s.heap env.base env.bytes)
    (hj : j < env.n) (hi : i < env.m) (hd : 0 < D) :
    Scalar env.ctx 0 s (slot env.cs (D+3) (pcsFinalMsmScalar j i)) (coefficient j i) := by
  cases j with
  | zero =>
    rw [coefficient,show powTerm 3 0 = .lit 1 from rfl,unit_right]
    cases i with
    | zero => exact Read.one (by decide)
    | succ i => exact (h.power (D := D+1) (by omega) hi hw (by decide) (by omega)).scalar
  | succ j =>
    have hp := hr.power (j+1) (by omega) hj.le
    cases i with
    | zero =>
      rw [coefficient,show powTerm 2 0 = .lit 1 from rfl,unit_left]
      exact (Read.named (by decide) (by omega) h.refs.supply pow_stem hp).scalar
    | succ i =>
      exact (Read.product (D := D+2) (by decide) (by omega) h.refs.supply hr.modulus
        (h.power (D := D) (by omega) hi hw (by decide) hd).scalar
        (Read.named (by decide) (by omega) h.refs.supply pow_stem hp).scalar).scalar

theorem ordinary (h : Assets env) (hj : j < env.n) (hi : i < env.m)
    (he : slot env.cs 63 e = ylit p) (hp : PointSource env p) :
    Course env from_
      (from_.1+1,from_.2 ++ pcsMsmPair (env.pair from_.1) e (pcsFinalMsmScalar j i))
      (expected j i (unitPoint p)) Any Any := by
  refine ⟨Nat.le_succ _,?_⟩
  intro s X hn hs _
  have hx := hp.use hs.writes
  let t := s.copy (env.pair from_.1) (unitPoint p)
  have hc : Read env.ctx 0 s (slot env.cs 63 e) (.known p) := by
    rw [he]; exact Read.number (by decide) _
  obtain ⟨v,hv,he'⟩ := h.scalar (s := t) hs.regs (hs.partialWrite hn) hj hi
    (D := 60) (by decide)
  exact ⟨_,_,rfl,write_pair (Setup.safe h.safe hn) hx.1 hx.2 hc hv,
    hs.pair hn he' compare_unit,trivial⟩

#assert_axioms Assets.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms ordinary [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
