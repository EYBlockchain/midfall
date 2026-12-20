import Midfall.Compiler.Coverage.Flow.PcsSimMsmFinal

/-! Check the final MSM precompile against exactly the staged input and register its point and scalar outputs. -/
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
def finalAddr (l : Vm.Plan) := pn l.memory.finalComMptr
def vAddr (l : Vm.Plan) := pn l.memory.vMptr

def call (env : Setup) : Opening.Call :=
  ⟨Midfall.Yul.g1MsmGasPairs env.cap,12,env.base,env.bytes,finalAddr env.l⟩

theorem call_eq (h : 0 < env.cap) :
    Opening.callPoints α (call env) = msmPoints α env.cap env.base := by
  have hp : env.bytes > 0 := by unfold Setup.bytes; omega
  have hm : env.bytes % 160 = 0 := by unfold Setup.bytes; omega
  have hd : env.bytes / 160 = env.cap := by unfold Setup.bytes; omega
  simp [Opening.callPoints,call,hp,hm,hd]

def issue (env : Setup) :=
  PcsCode.invoke (ylit (call env).gasN) 12 env.base env.bytes (yvar "FINAL_COM_MPTR")

def finalized (env : Setup) (s : State) (X : Point) :=
  (s.copy (finalAddr env.l) X).write (vAddr env.l) (.field env.val)

theorem invoke (h : Assets env) (hs : Ready env env.cap P s) (hn : 0 < env.cap)
    (hf : Safe (finalAddr env.l) 128) (hv : Safe (vAddr env.l) 32) :
    ∃ X, samePoint X P = true ∧
      Raw env.cs env.ctx 62 2600 s [issue env,PcsCode.storeV] (finalized env s X) := by
  obtain ⟨X,hx,hp⟩ := hs.staged
  have hc : Opening.callPoints s.heap (call env) = some X := by rw [call_eq hn,hx]
  have hr : Raw env.cs env.ctx 62 2600 s [issue env] (s.copy (finalAddr env.l) X) :=
    Raw.invoke (call := call env) (d := 60) (by decide) h.refs.supply rfl
      (at_number (by decide) h.refs.finalCom) ⟨h.safe,hf⟩ hs.regs.success hs.regs.loose hc
  refine ⟨X,hp,hr.cons ?_⟩
  exact Raw.store (by decide) (Read.const (by decide) (by decide) h.refs.v)
    (Read.localAt (by decide) (by decide) h.refs.supply (by decide +kernel) hs.regs.value) hv

structure Output (l : Vm.Plan) (bs : Pcs.Render.Grouping) (m : Nat) (val : Vm.Term)
    (s t : State) : Prop where
  vars : t.vars = []
  table : t.table = []
  guards : t.guards = s.guards
  writes : ∃ α β, Writes s.heap α (baseAddr l) (termCount l bs*160) ∧
    Writes α β (finalAddr l) 128 ∧ Writes β t.heap (vAddr l) 32
  point : ∃ X, Opening.pointAt t.heap (finalAddr l) = some X ∧
    samePoint X (target l m bs) = true
  value : Opening.load t.heap (vAddr l) = some (.field val)

theorem output (hs : Ready env env.cap (target env.l env.m bs) s)
    (hc : termCount env.l bs = env.cap)
    (hv : Outside (finalAddr env.l) 128 (vAddr env.l) 32)
    (hx : samePoint X (target env.l env.m bs) = true) :
    Output env.l bs env.m env.val env.origin (finalized env s X).clear := by
  refine ⟨rfl,rfl,hs.guards,⟨_,_,?_,Writes.pointAt,Writes.word⟩,⟨X,?_,hx⟩,load_insert⟩
  · rw [hc]; exact hs.writes
  · exact Writes.word.readPoint hv point_insert

#assert_axioms call_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms output [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
