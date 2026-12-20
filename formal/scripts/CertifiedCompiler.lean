import Midfall.Compiler.Codegen.Receipt

/-! Issue and independently check exact Solidity source receipts. -/
set_option autoImplicit false

open Midfall Midfall.CheckedGenerator Midfall.CheckedGenerator.Codegen System

private def usage : String :=
  "usage: lean --run scripts/CertifiedCompiler.lean (emit|check|check-vk-limit) (test|ceremony) " ++
  "(qvm|direct|optimized) REQUEST DIR [FUEL]\n" ++
  "       lean --run scripts/CertifiedCompiler.lean frame REQUEST NEW-FILE"

private def profile? : String → Option Profile
  | "test" => some .publicTest
  | "ceremony" => some .ceremony
  | _ => none

private def target? : String → Option Target
  | "qvm" => some .qvm
  | "direct" => some .direct
  | "optimized" => some (.optimized {})
  | _ => none

private def save (path : FilePath) (bytes : Bytes) : IO Unit := do
  IO.FS.withFile path .writeNew fun h => h.write bytes

private def writeReceipt (dir : FilePath) (b : Receipt) : IO Unit := do
  IO.FS.createDir dir
  save (dir / "request.bin") b.input
  save (dir / "Halo2Verifier.sol") b.files.1
  save (dir / "Halo2VerifyingKey.sol") b.files.2
  save (dir / "vk-runtime.bin") b.runtime
  save (dir / "manifest.json") b.manifest
  save (dir / "assembly.json") b.assembly
  if let some f := b.pairing then save (dir / "pairing.bin") f

private def readReceipt (dir : FilePath) (p : Profile) : IO Receipt := do
  let read (name : String) := IO.FS.readBinFile (dir / name)
  unless (← dir.readDir).size == (if p.frame then 7 else 6) do
    throw (IO.userError "unexpected number of files in receipt directory")
  let f ← if p.frame then some <$> read "pairing.bin" else pure none
  return ⟨← read "request.bin", (← read "Halo2Verifier.sol", ← read "Halo2VerifyingKey.sol"),
    ← read "vk-runtime.bin", ← read "manifest.json", ← read "assembly.json", f⟩

private def process (op profile mode : String) (request dir : FilePath) (fuel : Nat) : IO Unit := do
  let some p := profile? profile | throw (IO.userError usage)
  let some target := target? mode | throw (IO.userError usage)
  let job : Job := ⟨p,target,fuel,← IO.FS.readBinFile request⟩
  let bytes ← match op with
  | "emit" =>
    let some b := job.issue | throw (IO.userError "generation or certification refused")
    writeReceipt dir b
    unless (← readReceipt dir p) = b do throw (IO.userError "receipt readback mismatch")
    pure b.runtime.size
  | "check" | "check-vk-limit" =>
    let b ← readReceipt dir p
    unless Receipt.check job b do throw (IO.userError "receipt rejected")
    pure b.runtime.size
  | _ => throw (IO.userError usage)
  if bytes > 24576 then
    let warning := s!"VK returns {bytes} bytes and exceeds the 24576-byte code-size limit. Source only."
    if op == "check-vk-limit" then throw (IO.userError warning)
    IO.eprintln s!"WARNING. {warning}"
  else
    IO.println s!"VK returns {bytes} bytes, within the 24576-byte code-size limit."
  IO.println s!"{op} {mode} OK — {p.label}"
  if p.frame then
    IO.println "CONDITIONAL. Check the entire pairing.bin with EIP-2537 pairing and require output word 1."

def main (args : List String) : IO Unit := do
  match args with
  | ["frame",request,dest] =>
    let some f := Ceremony.frameOf (← IO.FS.readBinFile request)
      | throw (IO.userError "invalid public point request")
    save dest f
    IO.println s!"{f.size} bytes for independent pairing verification"
  | [op,p,m,r,d] => process op p m r d 20000
  | [op,p,m,r,d,b] =>
    let some fuel := b.toNat? | throw (IO.userError usage)
    process op p m r d fuel
  | _ => throw (IO.userError usage)
