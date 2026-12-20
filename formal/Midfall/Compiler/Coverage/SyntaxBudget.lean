import Midfall.Compiler.Budget
import Midfall.Compiler.Decider.Shell
import Midfall.Compiler.Assembly

/-!
A source-derived budget for memory analysis. Every sequential statement
costs a unit of depth, in particular both directions of the PCS rotation
walk. Count the closed syntax itself before any permission check. The
three remaining parameters cover loops over instances, blind rows and
the immutable quotient bytecode.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Budget
open Midfall Midfall.Generator
open Scope (S)
open Source (Body Verifier)

def forBlock (instances blind programBytes : Nat) (body : Body) : Nat :=
  instances + blind + programBytes + 36000 + count 64 body

def forFile (instances blind programBytes : Nat) (p : Decider.Shell.Pin) (src : ByteArray) : Nat :=
  match Decider.Shell.verifier p src with
  | none => 0
  | some v => forBlock instances blind programBytes (Solidity.mainBlock v)

theorem file {p : Decider.Shell.Pin} {src : ByteArray} {v : Verifier}
    (hv : Decider.Shell.verifier p src = some v) (instances blind programBytes : Nat) :
    forFile instances blind programBytes p src =
    instances + blind + programBytes + 36000 + count 64 (Solidity.mainBlock v) := by
  rw [forFile,hv]
  rfl

#assert_axioms file [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Budget
