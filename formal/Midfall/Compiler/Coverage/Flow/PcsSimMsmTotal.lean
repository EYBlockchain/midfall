import Midfall.Compiler.Coverage.Flow.PcsSimMsmValue

/-! The complete truncated power walk and v-fold read exactly the challenge and proof words in the verifier. -/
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
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}


open PcsText (stem stems)
open PcsCode (rotRef)
variable {ss : List Int} {row : Row} {p₀ z₀ : Vm.Term}
    {us vs : Locals} {lhs rhs : String}



variable {locs : Locals} {y₀ : Vm.Term}

variable {ds bs' ys' ts : List Vm.Term} {acc : Vm.Term}

variable {rows : List Row}
def queryLine (i : Nat) := accumulate i (PcsCode.proofEval i)
def lastLine (n : Nat) := accumulate n (yop Op.mload [yvar "F_EVAL_MPTR"])

theorem add_query (h : Literals cs l) (hq : Queries ctx l n)
    (hp : 0 < i) (hi : i < n) :
    Raw cs ctx 62 2600 (partialSum l n s i) [queryLine i] (partialSum l n s (i+1)) := by
  let t := equipped l n s (subtotal i)
  have he : get "Q_EVAL_CPTR" t.vars = some (.literal l.proofLayout.qEvalCptr) := by
    rw [show t = equipped l n s (subtotal i) from rfl,
      equipped_get (by decide),active_get (by decide +kernel)]
    rfl
  have he' := Read.localAt (s := t) (ctx := ctx) (D := 60) (d := 4)
    (by decide) (by decide) h.supply (by decide +kernel) he
  rw [partialSum,partialSum,subtotal_next]
  exact add h hp hi.le (Read.data (by decide)
    (Read.position (by decide) he' (Read.number (by decide) (i*wordBytes)))
    rfl (hq.bound _ hi) (hq.cells _ hi))

theorem value (h : Literals cs l) (hq : Queries ctx l n) (hn : 0 < n)
    (hs : Safe (Interpolation.addr l) 32)
    (hf : Opening.load s.heap (Interpolation.addr l) = some (.field a₀)) :
    Raw cs ctx 62 2600 (stage l s n) (pcsVLinesAst n) (equipped l n s (vTerm n a₀)) := by
  have hr := Raw.drop (partialSum l n s) (d := 62) (k := 2600)
    (body := fun i => [queryLine i]) (by decide) hn (fun _ => add_query h hq)
  rw [PcsTyping.single_map] at hr
  have hw : Raw cs ctx 62 2600 (partialSum l n s n) [lastLine n]
      (equipped l n s (vTerm n a₀)) := by
    rw [total]
    exact add h hn (Nat.le_refl _) (Read.load (by decide)
      (Read.const (D := 61) (by decide) (by decide) h.fEval) hs hf)
  exact ((declare h hq hn).append hr).append hw

theorem begin_block (h : Head cs l s) (hq : Queries ctx l n) (hn : 0 < n)
    (hm : Masked ctx (x4At l) 3 n) (hs : Safe (Interpolation.addr l) 32)
    (hf : Opening.load s.heap (Interpolation.addr l) = some (.field a₀)) :
    Raw cs ctx 62 2600 s (PcsCode.head ++ pcsX4PowersAst n true ++ pcsVLinesAst n)
      (equipped l n s (vTerm n a₀)) :=
  ((head h).append (powers h.refs hm)).append (value h.refs hq hn hs hf)

#assert_axioms add_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms value [propext, Classical.choice, Quot.sound] native []
#assert_axioms begin_block [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
