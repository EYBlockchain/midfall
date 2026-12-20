import Midfall.Compiler.Opening.Layout
import Midfall.LoweringV3.LagrangeAlg

/-!
A rotation token denotes the point at challenge one. Looking it up in
the circuit metadata recovers the emitted multiplication order. If two
rotation indices denote the same point, either representative is sound.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

def byPower (x w : Term) : Nat → Term
  | 0 => x
  | i+1 => times (byPower x w i) w

def rotate (l : Vm.Plan) (q : Rotation) : Term :=
  let x := wordAt (pn l.memory.xMptr)
  if 0 ≤ q.int then byPower x (wordAt (header l .omega)) q.int.toNat
  else byPower x (wordAt (header l .omegaInv)) q.int.natAbs

/-- Match the multiplication trace to an exponent actually queried by the PCS.
    An unused next or last-row rotation may coincide in the field with a used
    exponent, even when all distinct used exponents have distinct points. -/
def rotations (_cs : ConstraintSystem FrR) (l : Vm.Plan) : List Rotation :=
  l.meta_.protocol.pcsQueries.map fun q => .value (q.rotation l.meta_.rotationLast)

def rotation {G : Type} (vk : VerifyingKey FrR G) (l : Vm.Plan) (p : FrR) : Term :=
  match (rotations vk.cs l).find? (fun q => vk.domain.rotateOmega 1 q == p) with
  | some q => rotate l q
  | none => times (wordAt (pn l.memory.xMptr)) (.lit p)

theorem byPower_eval (x w : Term) (n : Nat) (m : Memory) :
    (byPower x w n).eval m = x.eval m * w.eval m ^ n := by
  induction n with
  | zero => rw [byPower,pow_zero,mul_one]
  | succ i ih => rw [byPower,Vm.Execution.times_eval,ih,mul_assoc,pow_succ]

variable {G : Type} {m : Memory} {l : Vm.Plan} {vk : VerifyingKey FrR G} {u : Rename G}

structure Domain (m : Memory) (vk : VerifyingKey FrR G) (l : Vm.Plan) (u : Rename G) : Prop where
  x : (wordAt (pn l.memory.xMptr)).eval m = u.x
  omega : (wordAt (header l .omega)).eval m = vk.domain.omega
  omegaInv : (wordAt (header l .omegaInv)).eval m = vk.domain.omegaInv

theorem Domain.rotate (h : Domain m vk l u) (q : Rotation) :
    (Opening.rotate l q).eval m = u.scale (vk.domain.rotateOmega 1 q) := by
  simp only [Opening.rotate,EvaluationDomain.rotateOmega,EvaluationDomain.getOmega,
    EvaluationDomain.getOmegaInv,LoweringV3.LagrangeAlg.powVartime_eq_pow,
    one_mul,Rename.scale]
  split
  · rw [byPower_eval,h.x,h.omega]
  · rw [byPower_eval,h.x,h.omegaInv]

theorem Domain.rotation (h : Domain m vk l u) : Rotates m (Opening.rotation vk l) u := by
  intro p
  unfold Opening.rotation
  cases he : (rotations vk.cs l).find? (fun q => vk.domain.rotateOmega 1 q == p) with
  | none => rw [Vm.Execution.times_eval,h.x,Term.eval,Rename.scale]
  | some q =>
    have hx := List.find?_some he
    have hp : vk.domain.rotateOmega 1 q = p := eq_of_beq hx
    rw [h.rotate,hp]

#assert_axioms Domain.rotation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
