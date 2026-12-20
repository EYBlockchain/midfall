import Midfall.Compiler.Coverage.Flow.PcsSimMsmCall

/-! Complete execution and access proof for the generated fused MSM block. -/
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
def setup (cs : Source.Table) (ctx : Context) (l : Vm.Plan) (bs : Pcs.Render.Grouping)
    (a : Vm.Term) (s : State) : Setup :=
  ⟨l,cs,ctx,bs.length,powerCount bs,termCount l bs,vTerm bs.length a,s⟩

structure Input (cs : Source.Table) (ctx : Context) (l : Vm.Plan) (bs : Pcs.Render.Grouping)
    (a : Vm.Term) (s : State) : Prop where
  head : Head cs l s
  table : s.table = []
  positive : 0 < bs.length
  masks : Masked ctx (x4At l) 3 bs.length
  queries : Queries ctx l bs.length
  safe : Safe (Interpolation.addr l) 32
  stored : Opening.load s.heap (Interpolation.addr l) = some (.field a)
  assets : Assets (setup cs ctx l bs a s)
  points : ∀ es ∈ bs, ∀ c ∈ es, sourceOf (setup cs ctx l bs a s) c.comm
  final : Safe (finalAddr l) 128
  v : Safe (vAddr l) 32
  separate : Outside (finalAddr l) 128 (vAddr l) 32

def introCode (n : Nat) := PcsCode.head ++ pcsX4PowersAst n true ++ pcsVLinesAst n

theorem final_code :
    let env := setup cs ctx l bs a₀ s
    PcsCode.final l.meta_ l.data l.memory bs true =
      introCode bs.length ++ stagedBlock env bs ++ [issue env,PcsCode.storeV] := by
  intro env
  rw [PcsCode.final,PcsCode.result]
  rw [stagedBlock,←List.append_assoc]
  rfl

theorem run (h : Input cs ctx l bs a₀ s) :
    ∃ t, Series cs ctx s [PcsCode.final l.meta_ l.data l.memory bs true] t ∧
      Output l bs (powerCount bs) (vTerm bs.length a₀) s t := by
  let env := setup cs ctx l bs a₀ s
  let u := equipped l bs.length s (vTerm bs.length a₀)
  have he : Raw cs ctx 62 2600 s (introCode bs.length) u :=
    begin_block h.head h.queries h.positive h.masks h.safe h.stored
  have hu : Ready env 0 [] u :=
    ⟨equipped_registers h.positive,rfl,.refl,.empty⟩
  have hh : Course env (0,[]) (env.cap,stagedBlock env bs) (target l (powerCount bs) bs) Any Any :=
    prepared h.assets rfl h.positive rfl (fun _ hx => Evaluations.power_bound hx) h.points
  obtain ⟨b,t,hb,hr,ht,_⟩ := hh.exec le_rfl hu trivial
  have hn : 0 < env.cap := by
    change 0 < (finalMsmShape l.meta_ l.data bs).terms
    rw [←PcsCode.total l.meta_ l.data l.memory bs]; omega
  obtain ⟨X,hx,hf⟩ := invoke h.assets ht hn h.final h.v
  rw [final_code (ctx := ctx) (cs := cs) (s := s) (a₀ := a₀)]
  change stagedBlock env bs = b at hb
  rw [←hb] at hr
  exact ⟨_,Series.single ((he.append hr).append hf) h.head.vars h.table,output ht rfl h.separate hx⟩

#assert_axioms final_code [propext, Classical.choice, Quot.sound] native []
#assert_axioms run [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
