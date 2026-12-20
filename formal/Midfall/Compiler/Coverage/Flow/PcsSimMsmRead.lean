import Midfall.Compiler.Coverage.Flow.PcsSimMsmCompare

/-! The symbolic precompile reads consecutive 160-byte pairs and ignores writes outside that slice. -/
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

open Opening (samePoint sameCoefficient monomial msmPoints)
open Vm.Poly (Factors expand)
variable {ξ η ζ : Factors} {u₀ v₁ : Vm.Term} {P Q X Y Z : Point}
theorem staged_step (h : msmPoints α (n+1) p = some P) :
    ∃ qs a v tail, Opening.pointAt α p = some qs ∧ Opening.load α (p+128) = some v ∧
      v.canonical = some a ∧ msmPoints α n (p+160) = some tail ∧ P = scaled a qs ++ tail := by
  rw [msmPoints] at h
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨qs,hq,v,hv,a,ha,tail,ht,he⟩ := h
  exact ⟨qs,a,v,tail,hq,hv,ha,ht,he.symm⟩

theorem staged_append (ha : msmPoints α n p = some P)
    (hb : msmPoints α m (p+n*160) = some Q) :
    msmPoints α (n+m) p = some (P ++ Q) := by
  induction n generalizing p P with
  | zero =>
    rw [msmPoints,Option.some.injEq] at ha
    simpa [←ha] using hb
  | succ n ih =>
    obtain ⟨qs,a,v,tail,hq,hv,he,ht,rfl⟩ := staged_step ha
    rw [show p + (n+1)*160 = p+160 + n*160 by omega] at hb
    rw [Nat.succ_add,msmPoints]
    simp only [hq,hv,he,ih ht hb,Option.bind_eq_bind,Option.bind_some,List.append_assoc]
    rfl

theorem staged_keep (ha : msmPoints α n p = some P)
    (hw : Writes α β q m) (ho : Outside p (n*160) q m) :
    msmPoints β n p = some P := by
  induction n generalizing p P with
  | zero => exact ha
  | succ n ih =>
    obtain ⟨qs,a,v,tail,hq,hv,he,ht,rfl⟩ := staged_step ha
    have hc := hw.readPoint (q := p) (by unfold Outside at *; omega) hq
    have hl := hw.load (q := p+128) (by unfold Outside at *; omega) hv
    have hh := ih ht (by unfold Outside at *; omega)
    rw [msmPoints]
    simp only [hc,hl,he,hh,Option.bind_eq_bind,Option.bind_some]
    rfl

#assert_axioms staged_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms staged_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms staged_keep [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
