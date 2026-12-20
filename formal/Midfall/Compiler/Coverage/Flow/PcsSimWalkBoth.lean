import Midfall.Compiler.Coverage.Flow.PcsSimWalkPlace

/-! Unrolled walks cover every signed integer between the extremal rotations. -/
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

theorem positive (i : Nat) :
    byPower (X l) (omega l) (i+1) = rotate l (.value (forward i)) := by
  rw [rotate]
  change _ = if 0 ≤ forward i then byPower _ _ (forward i).toNat else _
  have hp : 0 ≤ forward i := by rw [forward,show Int.ofNat i = (i : Int) from rfl]; omega
  have hi : (forward i).toNat = i+1 := by rw [forward,show Int.ofNat i = (i : Int) from rfl]; omega
  rw [ite_eq_left hp,hi]
  rfl

theorem negative (i : Nat) :
    byPower (X l) (omegaInv l) (i+1) = rotate l (.value (backward i)) := by
  rw [rotate]
  change _ = if 0 ≤ backward i then _ else byPower _ _ (backward i).natAbs
  have hp : ¬0 ≤ backward i := by rw [backward,show Int.ofNat i = (i : Int) from rfl]; omega
  have hi : (backward i).natAbs = i+1 := by rw [backward,show Int.ofNat i = (i : Int) from rfl]; omega
  rw [ite_eq_right hp,hi]
  rfl

def posInv (l : Vm.Plan) (rs : List Int) (root : State) (i : Nat) :=
  Invariant l rs root (Pos i) (byPower (X l) (omega l) i)
def negInv (l : Vm.Plan) (rs : List Int) (root : State) (i : Nat) :=
  Invariant l rs root (Neg i) (byPower (X l) (omegaInv l) i)

def forwards (rs : List Int) (n : Int) : Body :=
  (intRangeInclusive 1 n).flatMap fun r => [walkStep "omega"] ++ saved rs r
def backwards (rs : List Int) (n : Int) : Body :=
  (intRange n 0).reverse.flatMap fun r => [walkStep "omega_inv"] ++ saved rs r

theorem up (h : Input cs l rs root) (h0 : posInv l rs root 0 s) (n : Int) :
    Reaches cs ctx 62 2600 s (forwards rs n) (posInv l rs root n.toNat) := by
  rw [forwards,PcsProof.positive,List.flatMap_map]
  apply Reaches.range (posInv l rs root) (by decide) n.toNat h0
  intro i _ _ hi
  exact (advance_pos h.refs hi).append fun _ ht =>
    place h ht (positive i) (fun y _ hy he => by unfold Pos at *; rw [forward,show Int.ofNat i = (i : Int) from rfl] at he; omega)

theorem down (h : Input cs l rs root) (h0 : negInv l rs root 0 s) (n : Int) :
    Reaches cs ctx 62 2600 s (backwards rs n) (negInv l rs root (-n).toNat) := by
  rw [backwards,PcsProof.negative,List.flatMap_map]
  apply Reaches.range (negInv l rs root) (by decide) (-n).toNat h0
  intro i _ _ hi
  exact (advance_neg h.refs hi).append fun _ ht =>
    place h ht (negative i) (fun y _ hy he => by unfold Neg at *; rw [backward,show Int.ofNat i = (i : Int) from rfl] at he; omega)

#assert_axioms up [propext, Classical.choice, Quot.sound] native []
#assert_axioms down [propext, Classical.choice, Quot.sound] native []

end Walkers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
