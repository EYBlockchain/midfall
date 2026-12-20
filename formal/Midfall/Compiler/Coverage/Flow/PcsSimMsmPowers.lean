import Midfall.Compiler.Coverage.Flow.PcsSimMsmBank

/-! The x4 walk multiplies the unmasked accumulator and masks each emitted power. -/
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
def stage (l : Vm.Plan) (s : State) (i : Nat) := {s with vars := active l i i}
def powerBody (i : Nat) :=
  [ yset "x4_pow_full" (yop Op.mulmod [yvar "x4_pow_full", yvar "x4", yvar "r"])
  , ylet (numbered "x4_pow_" (i+1))
      (yop Op.and [yvar "x4_pow_full", truncMaskExpr]) ]

theorem power_step (h : Literals cs l) (hm : Masked ctx (x4At l) 3 n) (hi : i < n) :
    Raw cs ctx 62 2600 (stage l s i) (powerBody i) (stage l s (i+1)) := by
  let t := {s with vars := active l i (i+1)}
  have he : get "x4_pow_full" (stage l s i).vars = some (full l i) :=
    active_get (by decide +kernel : stem "x4_pow_full" ∉ stems)
  have he' : get "x4_pow_full" t.vars = some (.field (fullPower (x4At l) (i+1))) :=
    active_get (by decide +kernel : stem "x4_pow_full" ∉ stems)
  have hx : get "x4" (stage l s i).vars = some (.field (x4At l)) :=
    active_get (by decide +kernel : stem "x4" ∉ stems)
  rw [powerBody,PcsText.mask_eq]
  refine Raw.cons (t := t) (Raw.assign (by decide)
    (Read.product (by decide) (by decide) h.supply active_modulus
      ⟨_,Read.localAt (by decide) (by decide) h.supply (by decide +kernel) he,full_canonical⟩
      (Read.localAt (by decide) (by decide) h.supply (by decide +kernel) hx).scalar)
    active_set) ?_
  exact Raw.init (v := .field (powTerm 3 (i+1))) (by decide) (Read.mask (by decide)
    (Read.localAt (by decide) (D := 63) (by decide) h.supply (by decide +kernel) he').scalar
    (Read.number (by decide) _) (hm i hi))

theorem powers (h : Literals cs l) (hm : Masked ctx (x4At l) 3 n) :
    Raw cs ctx 62 2600 (opened l s) (pcsX4PowersAst n true) (stage l s n) := by
  have hr := Raw.range (stage l s) (d := 62) (k := 2600) (body := powerBody)
    (by decide) n (fun _ => power_step h hm)
  exact Raw.cons (Raw.init (e := ylit 1) (by decide) (Read.number (by decide) 1)) hr

#assert_axioms power_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms powers [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
