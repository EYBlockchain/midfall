import Midfall.Compiler.Backend.Example
import Midfall.Compiler.Decider.Compile

/-! A test-only accumulator instance over a size-32 domain with public τ = 1.
The fixed selector is always one. The first identity opens the expanded
square of two weighted consecutive advice limbs. Eight further linear
identities make the VM schedule cross both the inline and callback
budgets. All identities vanish on the zero advice column. This is a
generation and replay witness, unsuitable for any deployment. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

def cur : Expression (Fr r) :=
  .advice { index := some 0, columnIndex := 0, rotation := .cur, phase := ⟨0⟩ }

def next : Expression (Fr r) :=
  .advice { index := some 1, columnIndex := 0, rotation := .next, phase := ⟨0⟩ }

def gate : Gate (Fr r) :=
  let sel : Expression (Fr r) := Expression.fixed { index := some 0, columnIndex := 0, rotation := .cur }
  let term (n : ℕ) (x y : Expression (Fr r)) : Expression (Fr r) :=
    .product (.constant (2 ^ n)) (.product x y)
  let square := Expression.sum
    (.sum (term 32 cur cur) (term 64 cur next))
    (.sum (term 64 next cur) (term 96 next next))
  let linear : List (Expression (Fr r)) := (List.range 8).map fun i =>
    .product sel (.sum cur (.product (.constant (i+1 : ℕ)) next))
  { Backend.Example.gate with
    name := "carried"
    constraintNames := #["square"] ++ ((List.range 8).map (fun i => s!"linear{i}")).toArray
    polys := #[.product sel square] ++ linear.toArray }

def domain : EvaluationDomain (Fr r) :=
  match EvaluationDomain.new frFc 3 5 with
  | .ok d => d
  | .error _ => Backend.Example.domain

def enc := Midfall.Generator.AccumulatorEncoding.new 0 7 56

def input (target : Decider.Target) : Backend.Input :=
  let gi := Backend.Example.input
  { gi with
    vk := { gi.vk with domain, cs := { gi.vk.cs with gates := #[gate] }}
    cfg := { GeneratorConfig.new 12 1 with accumulator := some enc }
    srs := { gi.srs with gLagrange := g1zGen :: List.replicate (domain.n - 1) 1 }
    flags := {gi.flags with externalQuotient := target.pin.isSome, expectedQuotient := target.pin} }

/-- Both bases are finite and distinct. In the positive sample the two
scalar multiples coincide. The negative sample changes only the final
public scalar. Neither the bases nor the outer proof bytes change. -/
def points (valid : Bool) : KzgAcc (Fr r) G₁z G2fold G₁z :=
  { lhs := { bases := #[g1zGen], scalars := #[1], fixedBaseScalars := #[] }
    rhs := { bases := #[g1zGen⁻¹], scalars := #[if valid then -1 else 1], fixedBaseScalars := #[] } }

def instances (valid : Bool) : Array (Fr r) :=
  (encodeAccInstances (Midfall.Lowering.toExec enc) g1CodecC (points valid)).map fun w => w.toNat

/-- Five compressed identity points and five scalar zeros. -/
def proof : Bytes := Backend.Example.proof 1

def compact : Decider.Target := .optimized {compact := true}

end Midfall.CheckedGenerator.CarriedExample

