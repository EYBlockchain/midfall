import Midfall.Compiler.Optimized.Source

/-! Executable regression checks for the Direct optimizer on the Poseidon fixture.
The extra polynomial identities below use its real memory layout to exercise
the helpers. They test the arithmetic validator independently of the example
circuit's native transcript. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 (constTableOf)

namespace Regression

private def run (ref : Release.Artifact) : Option Unit := do
  let .direct direct fs := ref.bundle.base | none
  let b := direct.build
  let B := ref.bundle.reads
  let O := ref.bundle.pieces
  let cs := constTableOf direct.result.out.model
  let orig ← Emit.translate b cs fs
  guard (orig.stats.dots = 3 ∧ orig.stats.reused = 2)
  guard (verify 2048 b B O orig.body)
  guard (!verify 32 b B O orig.body)
  guard (!verify 2048 b B O orig.body.dropLast)
  let clobber := Emit.put (Direct.num b.yp) (Direct.num 0)
  guard (!verify 2048 b B O (orig.body ++ [clobber]))

  -- Two shifted convolutions share a product table. They omit the
  -- degree-one term and use a non-contiguous rotated advice query.
  let adv : Nat → Int → Formula := fun i k => .slot (.advice i k)
  let sh : Formula → Formula := fun e => .sum e (.constant 7)
  let x0 := sh (adv 0 0)
  let x1 := sh (adv 1 0)
  let x2 := sh (adv 0 1)
  let y0 := adv 3 0
  let y1 := adv 4 0
  let times : Fr r → Formula → Formula → Formula :=
    fun c x y => .product (.constant c) (.product x y)
  let grouped : Fr r → Fr r → Fr r → Formula :=
    fun d0 d2 d3 => .sum (.sum (times d0 x0 y0) (times d2 x1 y1))
      (.sum (times d2 x2 y0) (times d3 x2 y1))
  let fifth : Formula → Formula :=
    fun x => .product x (.product (.product x x) (.product x x))
  let gs : Direct.Gates := [(some 13,grouped 2 5 11),(some 14,grouped 3 6 15),
    (some 15,fifth (adv 0 0))] ++ b.gs.drop 3
  let alter := {b with gs}
  let gen ← Emit.translate alter cs fs
  guard (gen.stats = { scratch := 21, dots := 5, tables := 1, powers := 1,
                       shifted := 1, copies := 1, reused := 3 })
  let parsed ← Source.block ("{" ++ Emit.render alter gen ++ "}")
  guard (YulSemantics.SyntaxEq.stmtsBeq parsed (program alter gen.body))
  guard (verify 2048 alter B O gen.body)
  let mutate : String → YulSemantics.Block YulSemantics.EVM.Op :=
    fun name => gen.body.map fun stmt =>
      match stmt with
      | .funDef n ps rs bl => if n = name then .funDef n ps rs bl.dropLast else stmt
      | _ => stmt
  for name in ["qo_sum_exprs","qo_pair_wise_prod","qo_pow5","qo_identity_0","qo_arguments"] do
    guard (!verify 2048 alter B O (mutate name))
  let wrong := {alter with gs := [(some 13,grouped 2 6 11)] ++ alter.gs.drop 1}
  guard (!verify 2048 wrong B O gen.body)
  -- Deny allocation for the optimizer, then check the inlined output
  -- against the same source arithmetic and actual validated layout.
  let noScratch := {alter with layout := {b.layout with stackWords := 0}}
  let fallback ← Emit.translate noScratch cs fs
  guard (fallback.stats.dots = 0 ∧ fallback.stats.tables = 0)
  guard (verify 2048 alter B O fallback.body)

def check (ref : Release.Artifact) : Bool := (run ref).isSome

end Regression



end Midfall.CheckedGenerator.Optimized

