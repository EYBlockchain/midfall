import Midfall.Compiler.Coverage.Flow.PcsSimWalkStart

/-! Both directions of the ω-power recurrence share the same local update. -/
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


namespace Walkers

open PcsProof (forward backward)
open Opening (byPower rotate)
open Vm.Execution (times)
variable {rs : List Int} {r r' : Int} {a₀ b₀ : Vm.Term} {root : State}
    {P Q : Int → Prop}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

theorem Invariant.restrict (h : Invariant l rs root P a₀ s) (hp : ∀ r ∈ rs, Q r → P r) :
    Invariant l rs root Q a₀ s :=
  ⟨h.vars,h.guards,h.writes,fun _ hr hq => h.cells _ hr (hp _ hr hq)⟩

theorem Invariant.current (h : Invariant l rs root P a₀ s) :
    get "x_pow_of_omega" s.vars = some (.field a₀) := by rw [h.vars]; rfl

theorem Invariant.modulus (h : Invariant l rs root P a₀ s) :
    get "r" s.vars = some R := by rw [h.vars]; rfl

theorem Invariant.set (h : Invariant l rs root P a₀ s) (b : Vm.Term) :
    PcsSim.set "x_pow_of_omega" (.field b) s.vars = some (locals l b) := by rw [h.vars]; rfl

theorem Invariant.change (h : Invariant l rs root P a₀ s) (b : Vm.Term) :
    Invariant l rs root P b {s with vars := locals l b} :=
  ⟨rfl,h.guards,h.writes,h.cells⟩

theorem reset (hl : Literals cs l) (h : Invariant l rs root P a₀ s) :
    Reaches cs ctx 62 2600 s [yset "x_pow_of_omega" (yvar "x")]
      (Invariant l rs root P (X l)) := by
  have hx : get "x" s.vars = some (.field (X l)) := by rw [h.vars]; rfl
  refine ⟨_,Raw.assign (by decide) ?_ (h.set _),h.change _⟩
  exact Read.localAt (by decide) (by decide) hl.supply (by decide +kernel) hx

theorem advance (hl : Literals cs l) (h : Invariant l rs root P a₀ s)
    (hat : atom x = true) (hx : get x s.vars = some (.field b₀)) :
    Reaches cs ctx 62 2600 s [walkStep x] (Invariant l rs root P (times a₀ b₀)) := by
  refine ⟨_,Raw.assign (by decide) ?_ (h.set _),h.change _⟩
  exact Read.mul (by decide)
    (Read.localAt (by decide) (D := 63) (by decide) hl.supply (by decide +kernel) h.current).scalar
    (Read.localAt (by decide) (D := 63) (by decide) hl.supply hat hx).scalar
    (Read.localAt (by decide) (D := 63) (by decide) hl.supply (by decide +kernel) h.modulus)

theorem advance_pos (hl : Literals cs l)
    (h : Invariant l rs root P (byPower (X l) (omega l) i) s) :
    Reaches cs ctx 62 2600 s [walkStep "omega"]
      (Invariant l rs root P (byPower (X l) (omega l) (i+1))) :=
  advance hl h (by decide +kernel) (by rw [h.vars]; rfl)

theorem advance_neg (hl : Literals cs l)
    (h : Invariant l rs root P (byPower (X l) (omegaInv l) i) s) :
    Reaches cs ctx 62 2600 s [walkStep "omega_inv"]
      (Invariant l rs root P (byPower (X l) (omegaInv l) (i+1))) :=
  advance hl h (by decide +kernel) (by rw [h.vars]; rfl)

#assert_axioms advance_neg [propext, Classical.choice, Quot.sound] native []

end Walkers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
