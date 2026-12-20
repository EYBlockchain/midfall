import Midfall.Compiler.Coverage.Flow.PcsSimMsmGroups

/-! The last staged pair is the F commitment, with the highest x4 power and the exact computed term count. -/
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

open Opening (combinePoints finalPoint)
open PcsProof (combination content)
def target (l : Vm.Plan) (m : Nat) (bs : Pcs.Render.Grouping) :=
  finalPoint (assigned l m bs).toArray (pn l.memory.fComMptr)

theorem target_eq : target l m bs = aggregate l m bs ++
    scaled (powTerm 3 bs.length) (unitPoint (pn l.memory.fComMptr)) := by
  have hs : (assigned l m bs).length = bs.length := by rw [assigned,List.length_map]
  have hw : weights 3 (bs.length+1) = weights 3 bs.length ++ [powTerm 3 bs.length] := by
    rw [weights,List.range_succ,List.map_append,List.map_singleton]; rfl
  have hl : (assigned l m bs).length = (weights 3 bs.length).length := by simp [hs,weights]
  rw [target,finalPoint,List.toList_toArray,List.size_toArray,hs,hw,
    combinePoints,List.zip_append hl,List.flatMap_append]
  simp [aggregate,combinePoints]

def lastPair (env : Setup) (k : Nat) :=
  pcsMsmPair (env.pair k) (yvar "F_COM_MPTR") (yvar (numbered "x4_pow_" env.n))

theorem final_pair (h : Assets env) (hn : 0 < env.n) :
    Course env from_ (from_.1+1,from_.2 ++ lastPair env from_.1)
      (scaled (powTerm 3 env.n) (unitPoint (pn env.l.memory.fComMptr))) Any Any := by
  refine ⟨Nat.le_succ _,?_⟩
  intro s X hc hs _
  have hx := h.f.use hs.writes
  let t := s.copy (env.pair from_.1) (unitPoint (pn env.l.memory.fComMptr))
  have hv : Read env.ctx 0 t (slot env.cs 63 (yvar (numbered "x4_pow_" env.n)))
      (.field (powTerm 3 env.n)) :=
    Read.named (by decide) (by decide) h.refs.supply pow_stem (hs.regs.power _ hn le_rfl)
  have he := Read.const (s := s) (ctx := env.ctx) (d := 0) (D := 63)
    (by decide) (by decide) h.refs.fCom
  exact ⟨_,_,rfl,write_pair (Setup.safe h.safe hc) hx.1 hx.2 he hv,
    hs.pair hc rfl compare_refl,trivial⟩

def stagedBlock (env : Setup) (bs : Pcs.Render.Grouping) :=
  (material env.l bs).2 ++ lastPair env (material env.l bs).1

def termCount (l : Vm.Plan) (bs : Pcs.Render.Grouping) :=
  (finalMsmShape l.meta_ l.data bs).terms

theorem prepared (h : Assets env) (hn : bs.length = env.n)
    (hp : 0 < env.n) (hc : termCount env.l bs = env.cap)
    (hw : ∀ es ∈ bs, es.length ≤ env.m)
    (hs : ∀ es ∈ bs, ∀ c ∈ es, sourceOf env c.comm) :
    Course env (0,[]) (env.cap,stagedBlock env bs) (target env.l env.m bs) Any Any := by
  have hr := (materialize h hn hw hs).append (final_pair h hp)
  have he : (material env.l bs).1 + 1 = env.cap :=
    (PcsCode.total _ _ _ _).trans hc
  rw [target_eq,hn,stagedBlock,←he]
  exact hr

#assert_axioms target_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms final_pair [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
