import Midfall.Compiler.Coverage.Flow.PcsSimMsmRead

/-! Emit a point and scalar into the next input pair and preserve every earlier staged term. -/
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
def Stored (α : Opening.Heap) (p n : Nat) (P : Point) :=
  ∃ X, msmPoints α n p = some X ∧ samePoint X P = true

theorem Stored.empty : Stored α p 0 [] := ⟨[],rfl,rfl⟩

theorem Stored.keep (h : Stored α p n P) (hw : Writes α β q m)
    (ho : Outside p (n*160) q m) : Stored β p n P := by
  obtain ⟨X,hx,hp⟩ := h
  exact ⟨X,staged_keep hx hw ho,hp⟩

theorem Stored.append (h : Stored α p n P) (h' : Stored α (p+n*160) m Q) :
    Stored α p (n+m) (P ++ Q) := by
  obtain ⟨X,hx,hp⟩ := h
  obtain ⟨Y,hy,hq⟩ := h'
  exact ⟨_,staged_append hx hy,compare_append hp hq⟩

def deposit (s : State) (p : Nat) (X : Point) (v : Reading) :=
  (s.copy p X).write (p+128) v

theorem deposited (hv : v.value.canonical = some a₀) (he : samePoint (scaled a₀ X) Q = true) :
    Stored (deposit s p X v).heap p 1 Q := by
  have hp : Opening.pointAt (s.copy p X).heap p = some X := point_insert
  have hw : Writes (s.copy p X).heap (deposit s p X v).heap (p+128) 32 := .word
  have hh := hw.readPoint (Or.inl (Nat.le_refl _)) hp
  have hl : Opening.load (deposit s p X v).heap (p+128) = some v.value := load_insert
  refine ⟨_,?_,he⟩
  simp [msmPoints,hh,hl,hv]

theorem deposit_writes : Writes s.heap (deposit s p X v).heap p 160 :=
  Writes.pointAt.next Writes.word

theorem deposit_append (h : Stored s.heap p n P)
    (hv : v.value.canonical = some a₀) (he : samePoint (scaled a₀ X) Q = true) :
    Stored (deposit s (p+n*160) X v).heap p (n+1) (P ++ Q) :=
  (h.keep deposit_writes (Or.inl (Nat.le_refl _))).append (deposited hv he)

theorem write_pair (hp : Safe p 160) (hq : Safe q 128)
    (hh : Opening.pointAt s.heap q = some X)
    (he : Read ctx 0 s (slot cs 63 e) (.known q))
    (hf : Read ctx 0 (s.copy p X) (slot cs 63 f) v) :
    Raw cs ctx 62 2600 s (pcsMsmPair p e f) (deposit s p X v) := by
  refine Raw.cons (Raw.copy (by decide)
    (Read.number (by decide) p) he (hp.inside (by unfold Encloses; omega)) hq hh) ?_
  exact Raw.store (by decide) (Read.number (by decide) (p+128)) hf
    (hp.inside (by unfold Encloses; omega))

#assert_axioms Stored.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms deposited [propext, Classical.choice, Quot.sound] native []
#assert_axioms deposit_writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms deposit_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms write_pair [propext, Classical.choice, Quot.sound] native []

end
end Fused

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
