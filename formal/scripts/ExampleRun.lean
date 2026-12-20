import Midfall.Compiler.Backend.ExampleCalls

/-!
Run from the formal directory with

    lake env lean --run scripts/ExampleRun.lean

This smoke test rechecks the four complete source files and both calldata
strings. The semantic consequences are proved by Example.Receipt.sound.
The test SRS is public and unsuitable for deployment.
-/
set_option autoImplicit false

open Midfall.Instances Midfall.CheckedGenerator.Backend.Example

def main : IO Unit := do
  let fuel := 20000
  let some r := issue fuel | throw (IO.userError "Example generation or encoding failed")
  unless r.check fuel do
    throw (IO.userError "Source or calldata check failed")
  unless r.qvm.1 != r.direct.1 && r.qvm.2.size > 0 && r.direct.2.size > 0 do
    throw (IO.userError "Expected two distinct verifier programs with separate keys")
  unless r.good != r.bad && r.good.size == 964 && r.bad.size == 964 do
    throw (IO.userError "Unexpected calldata")
  unless (native (proof 1)).isOk && !(native (proof g1zGen)).isOk do
    throw (IO.userError "Unexpected native verdicts")
  IO.println s!"QVM verified {r.qvm.1.size} verifier bytes and {r.qvm.2.size} key bytes."
  IO.println s!"Direct verified {r.direct.1.size} verifier bytes and {r.direct.2.size} key bytes."
  IO.println s!"Checked {r.good.size}-byte accepting and {r.bad.size}-byte rejecting calls."
