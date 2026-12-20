import Midfall.Compiler.Coverage.Flow.PcsSimMsmLimbValue

/-! Introduce the two local scalars for a linearization, then advance only the current limb scalar. -/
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
theorem bind_query (h : Assets env) (hj : j < env.n) (hi : i < env.m) :
    let k := from_.1
    let lines := PcsCode.bindings (finalPass env.l.memory) (query k) (current k)
      (pcsFinalMsmScalar j i)
    Course env from_ (k,from_.2 ++ lines) [] Any
      (Current env k (coefficient j i) (running env.l (coefficient j i) 0)) := by
  intro k lines
  refine ⟨le_rfl,?_⟩
  intro s X _ hs _
  obtain ⟨v,hv,hc⟩ := h.scalar (s := s) hs.regs hs.writes hj hi (D := 61) (by decide)
  let t := s.push (query k) (.free v.value)
  let w := times (coefficient j i) (residue env.l)
  have ht : Registers env.l env.n env.val t.vars :=
    hs.regs.push query_stem (by decide)
  have he : Scalar env.ctx 1 t (slot env.cs 63 (yvar (query k))) (coefficient j i) :=
    ⟨_,Read.named (by decide) (by decide) h.refs.supply query_stem get_head,hc⟩
  have hf : Read env.ctx 1 t (slot env.cs 63 (yvar "lin_one_minus_x_n"))
      (.field (residue env.l)) :=
    Read.localAt (by decide) (by decide) h.refs.supply (by decide +kernel) ht.scale
  have hr : Raw env.cs env.ctx 62 2600 s lines (t.push (current k) (.field w)) :=
    Raw.cons (Raw.init (by decide) hv.free)
      (Raw.init (by decide) (Read.product (by decide) (by decide) h.refs.supply
        ht.modulus he hf.scalar))
  rw [List.append_nil]
  exact ⟨lines,_,rfl,hr,hs.regs_only (ht.push current_stem (by decide)),
    t.vars,ht,⟨_,get_head,hc⟩,rfl⟩

def advance (k : Nat) :=
  yset (current k) (yop Op.mulmod [yvar (current k),yvar "lin_x_split",yvar "r"])

theorem advance_current (h : Assets env) :
    Course env from_ (from_.1,from_.2 ++ [advance k]) []
      (Current env k a₀ b₀) (Current env k a₀ (times b₀ (splitTerm env.l))) := by
  refine ⟨le_rfl,?_⟩
  intro s X _ hs hc
  have he := Read.named (s := s) (ctx := env.ctx) (d := 1) (D := 63)
    (by decide) (by decide) h.refs.supply current_stem hc.get
  have hf := Read.localAt (s := s) (ctx := env.ctx) (d := 1) (D := 63)
    (by decide) (by decide) h.refs.supply (by decide +kernel) hs.regs.split
  obtain ⟨ls,hl,hq,hc⟩ := hc
  let ks : Locals := (current k,.field (times b₀ (splitTerm env.l)))::ls
  have hr : Raw env.cs env.ctx 62 2600 s [advance k] {s with vars := ks} :=
    Raw.assign (by decide) (Read.product (by decide) (by decide) h.refs.supply
      hs.regs.modulus he.scalar hf.scalar) (by rw [hc]; exact set_head)
  rw [List.append_nil]
  exact ⟨_,_,rfl,hr,hs.regs_only (hl.push current_stem (by decide)),ls,hl,hq,rfl⟩

#assert_axioms bind_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms advance_current [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
