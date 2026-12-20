import Midfall.Compiler.Coverage.Flow.PcsSimMsmRun

/-! Symbolic execution of the single-pair scaling and two-point addition used to build the pairing inputs. -/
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


namespace PairInputs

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

open Fused (compare_append compare_refl deposit deposit_writes finalAddr vAddr)
structure Gas (cs : Source.Table) : Prop where
  scale : cs.lookup "G1MSM_GAS_1PAIR" = some 12000
  add : cs.lookup "G1ADD_GAS" = some 375

def one (p : Nat) : Opening.Call := ⟨12000,12,p,160,p⟩
def two (p : Nat) : Opening.Call := ⟨375,11,p,256,p⟩

def scaleCall (p : Nat) := PcsCode.invoke (yvar "G1MSM_GAS_1PAIR") 12 p 160 (ylit p)
def sumCall (p : Nat) := PcsCode.invoke (yvar "G1ADD_GAS") 11 p 256 (ylit p)

theorem one_eval :
    Opening.callPoints (deposit s p P (.field a₀)).heap (one p) = some (scaled a₀ P) := by
  let v := Reading.field a₀
  have hp : Opening.pointAt (s.copy p P).heap p = some P := point_insert
  have hw : Writes (s.copy p P).heap (deposit s p P v).heap (p+128) 32 := .word
  have hh := hw.readPoint (Or.inl (Nat.le_refl _)) hp
  have hl : Opening.load (deposit s p P v).heap (p+128) = some v.value := load_insert
  have hw' : Opening.callPoints (deposit s p P v).heap (one p) =
      msmPoints (deposit s p P v).heap 1 p := by simp [Opening.callPoints,one]
  rw [hw']
  change msmPoints (deposit s p P v).heap 1 p = _
  rw [msmPoints]
  simp only [hh,hl,Option.bind_eq_bind,Option.bind_some,
    show v.value.canonical = some a₀ from rfl,msmPoints,List.append_nil]
  rfl

theorem two_eval (ha : Opening.pointAt α p = some P)
    (hb : Opening.pointAt α (p+128) = some Q) :
    Opening.callPoints α (two p) = some (P ++ Q) := by
  simp [Opening.callPoints,two,ha,hb]

theorem scale (h : Literals cs l) (hg : Gas cs)
    (hs : s.vars = []) (hp : Safe p 160) (hq : InputPoint s.heap q)
    (he : Read ctx 0 s (slot cs 63 e) (.known q))
    (hf : Read ctx 0 (s.copy p (unitPoint q)) (slot cs 63 f) (.field a₀)) :
    let t := (deposit s p (unitPoint q) (.field a₀)).copy p (scaled a₀ (unitPoint q))
    Raw cs ctx 62 2600 s (pcsMsmPair p e f ++ [scaleCall p]) t ∧
      Writes s.heap t.heap p 160 := by
  intro t
  have hr := Fused.write_pair hp hq.1 hq.2 he hf
  let u := deposit s p (unitPoint q) (.field a₀)
  have hc : Raw cs ctx 62 2600 u [scaleCall p] t := by
    have hu : u.vars = [] := hs
    exact Raw.invoke (call := one p) (d := 60) (by decide)
      h.supply (at_number (by decide) hg.scale) rfl
      ⟨hp,hp.inside (by change Encloses p 160 p 128; unfold Encloses; omega)⟩
      (by rw [hu]; rfl) (by rw [hu]; intro _ _ hx; cases hx) one_eval
  exact ⟨hr.append hc,deposit_writes.trans (Writes.pointAt.widen
    (by unfold Encloses; omega))⟩

theorem plus (h : Literals cs l) (hg : Gas cs) (hs : s.vars = []) (hp : Safe p 256)
    (ha : Opening.pointAt s.heap p = some P) (hb : Opening.pointAt s.heap (p+128) = some Q) :
    Raw cs ctx 62 2600 s [sumCall p] (s.copy p (P ++ Q)) :=
  Raw.invoke (call := two p) (d := 60) (by decide) h.supply (at_number (by decide) hg.add)
    rfl ⟨hp,hp.inside (by change Encloses p 256 p 128; unfold Encloses; omega)⟩
    (by rw [hs]; rfl) (by rw [hs]; intro _ _ hx; cases hx) (two_eval ha hb)

#assert_axioms one_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms two_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms scale [propext, Classical.choice, Quot.sound] native []
#assert_axioms plus [propext, Classical.choice, Quot.sound] native []

end
end PairInputs

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
