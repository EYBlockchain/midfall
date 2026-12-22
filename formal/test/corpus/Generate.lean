import Corpus
import Midfall.Gen.Generator

/-!
# Generate: write the contracts of the certified generator

`midfall-generate <directory of a key> <output directory>` runs `Midfall.gen`, the generator that
the theorems speak of, and writes `Halo2Verifier.sol` and `Halo2VerifyingKey.sol`.

It reads `vk.json`, `cs.json`, `params.json` and `generator_config.json` in the first directory, and
**no Solidity file**: what it writes can be compared with another generator's output by any tool.
`docs/NIGHTFALL.md` does this for the deployed Nightfall contracts.

With `--direct` in front, the verifier evaluates the circuit's identities with one Yul function for
each gate identity, not with the interpreter (`RenderOptions.quotientLowering`, ADR 0009). The
theorems hold for both. The Rust generator at the pin does not have this option.

It exits with 1, and writes nothing, when the key cannot be read, when one of its recorded facts
does not hold, or when the generator refuses it.
-/

open Midfall Midfall.Corpus

/-- The generator's input from the four files of a directory, and the recorded facts about it. -/
def readKeyDir (dir : System.FilePath) :
    IO (Except String (Spec.GenInput × List (String × Bool))) := do
  let js (n : String) := do return jParse (← IO.FS.readFile (← fileOf dir n))
  let vk ← js "vk.json"
  let cs ← js "cs.json"
  let params ← js "params.json"
  let cfg ← js "generator_config.json"
  return do
    let vk ← vk
    let cs ← cs
    let I ← readInput vk cs (← params) (← cfg)
    return (I, ← audit vk cs I)

def main (args : List String) : IO UInt32 := do
  let (direct, args) := match args with
    | "--direct" :: l => (true, l)
    | l => (false, l)
  let [dir, out] := args
    | IO.eprintln "usage: midfall-generate [--direct] <directory of a key> <output directory>"
      return 2
  match ← readKeyDir dir with
  | .error e => IO.eprintln s!"the key is not read: {e}"; return 1
  | .ok (I, facts) =>
    if let some (f, _) := facts.find? (!·.2) then
      IO.eprintln s!"a recorded fact does not hold: {f}"; return 1
    let how := if direct then .direct else I.render.quotientLowering
    match gen keccak256 { I with render := { I.render with quotientLowering := how } } with
    | .error e => IO.eprintln s!"the generator refuses the key: {e.reason}"; return 1
    | .ok A =>
      IO.FS.createDirAll out
      let write (name text : String) : IO Unit := do
        let file := System.FilePath.mk out / name
        IO.FS.writeFile file text
        IO.println s!"{file}: {text.utf8ByteSize} bytes"
      write "Halo2Verifier.sol" A.verifierSol
      write "Halo2VerifyingKey.sol" A.vkSol
      return 0
