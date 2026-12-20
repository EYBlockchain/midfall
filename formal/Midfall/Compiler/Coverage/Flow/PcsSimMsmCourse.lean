import Midfall.Compiler.Coverage.Flow.PcsSimMsmRegisters

/-! Relate code cursors to their staged MSM prefixes, preserving the original values and limiting writes. -/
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
structure Setup where
  l : Vm.Plan
  cs : Source.Table
  ctx : Context
  n : Nat
  m : Nat
  cap : Nat
  val : Vm.Term
  origin : State

def baseAddr (l : Vm.Plan) := l.memory.pcsFinalMsmScratchMptr

def Setup.base (env : Setup) := baseAddr env.l
def Setup.pair (env : Setup) (k : Nat) := env.base + k*160
def Setup.bytes (env : Setup) := env.cap*160

variable {env : Setup}

structure Ready (env : Setup) (k : Nat) (P : Point) (t : State) : Prop where
  regs : Registers env.l env.n env.val t.vars
  guards : t.guards = env.origin.guards
  writes : Writes env.origin.heap t.heap env.base env.bytes
  staged : Stored t.heap env.base k P

def Any (_ : State) := True

structure Course (env : Setup) (start stop : Cursor) (P : Point)
    (pre post : State → Prop) : Prop where
  mono : start.1 ≤ stop.1
  exec : ∀ ⦃s X⦄, stop.1 ≤ env.cap → Ready env start.1 X s → pre s →
    ∃ b t, stop.2 = start.2 ++ b ∧ Raw env.cs env.ctx 62 2600 s b t ∧
      Ready env stop.1 (X ++ P) t ∧ post t

theorem Course.empty : Course env from_ from_ [] A A :=
  ⟨le_rfl,fun s _ _ hs h => ⟨[],s,by simp,Raw.nil (by decide),by simpa using hs,h⟩⟩

theorem Course.append (h : Course env from_ mid P A B) (h' : Course env mid to_ Q B C) :
    Course env from_ to_ (P ++ Q) A C := by
  refine ⟨h.mono.trans h'.mono,?_⟩
  intro s X hn hs ha
  obtain ⟨a,t,he,hr,ht,hb⟩ := h.exec (h'.mono.trans hn) hs ha
  obtain ⟨b,u,he',hr',hu,hc⟩ := h'.exec hn ht hb
  rw [←List.append_assoc]
  exact ⟨a++b,u,by rw [he',he,List.append_assoc],hr.append hr',hu,hc⟩

theorem Course.finish (h : Course env from_ to_ P A B) (he : ∀ t, B t → C t) :
    Course env from_ to_ P A C := by
  refine ⟨h.mono,?_⟩
  intro s X hn hs ha
  obtain ⟨a,t,he',hr,ht,hb⟩ := h.exec hn hs ha
  exact ⟨a,t,he',hr,ht,he t hb⟩

theorem Course.prefixed (h : Course env (i,[]) to_ P A B) :
    Course env (i,a) (to_.1,a ++ to_.2) P A B := by
  refine ⟨h.mono,?_⟩
  intro s X hn hs ha
  obtain ⟨b,t,he,hr,ht,hb⟩ := h.exec hn hs ha
  exact ⟨b,t,congrArg (a ++ ·) he,hr,ht,hb⟩

#assert_axioms Course.empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Course.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Course.finish [propext, Classical.choice, Quot.sound] native []
#assert_axioms Course.prefixed [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
