import Midfall.Compiler.Delivery.Receipt

/-! Source certificate issuer and consumer for both opening profiles.
An external bundle accepts the evaluator *source* and its pin separately.
A length/hash input suffices. Bytecode is never executed by the checker. -/
set_option autoImplicit false

open Midfall Midfall.CheckedGenerator Midfall.CheckedGenerator.Delivery System

private def usage : String :=
  "usage: lean --run scripts/DeciderCompiler.lean preview PROFILE REQUEST NEW-SOURCE [FUEL MAX-K]\n" ++
  "       lean --run scripts/DeciderCompiler.lean (emit|check|check-vk-limit) PROFILE REQUEST DIR TARGET [FUEL MAX-K]\n" ++
  "       lean --run scripts/DeciderCompiler.lean frame REQUEST NEW-FRAME\n" ++
  "PROFILE is test or ceremony. TARGET is qvm, direct, optimized, compact,\n" ++
  "external SOURCE LENGTH 0xHASH or external-image SOURCE IMAGE. Defaults are 20000 and 20."

private def parseProfile (p : String) : IO Codegen.Profile :=
  match p with
  | "test" => pure .publicTest
  | "ceremony" => pure .ceremony
  | _ => throw (IO.userError usage)

private def limits : List String → IO (Nat × Nat)
  | [] => pure (20000,20)
  | [fuel,maxK] => do
    let some n := fuel.toNat? | throw (IO.userError usage)
    let some k := maxK.toNat? | throw (IO.userError usage)
    return (n,k)
  | _ => throw (IO.userError usage)

private def save (path : FilePath) (bs : Bytes) : IO Unit := do
  IO.FS.withFile path .writeNew fun h => h.write bs

private def read (dir : FilePath) (j : Job) : IO Receipt := do
  let file (name : String) := IO.FS.readBinFile (dir / name)
  let expected := 6 + (if j.profile.frame then 1 else 0) + (if j.target.pin.isSome then 1 else 0)
  unless (← dir.readDir).size == expected do
    throw (IO.userError "Unexpected number of receipt files")
  let verifier ← file "Halo2Verifier.sol"
  let key ← file "Halo2VerifyingKey.sol"
  let files ← if j.target.pin.isSome then do
      pure <| Decider.Files.triple verifier key (← file "Halo2QuotientEvaluator.sol")
    else pure <| Decider.Files.pair verifier key
  let query ← if j.profile.frame then some <$> file "pairing.bin" else pure none
  return ⟨← file "request.bin",files,← file "vk-runtime.bin",← file "manifest.json",
    ← file "assembly.json",query⟩

private def write (dir : FilePath) (x : Receipt) : IO Unit := do
  IO.FS.createDir dir
  save (dir / "request.bin") x.input
  save (dir / "Halo2Verifier.sol") x.files.verifier
  save (dir / "Halo2VerifyingKey.sol") x.files.key
  if let some src := x.files.evaluator then save (dir / "Halo2QuotientEvaluator.sol") src
  save (dir / "vk-runtime.bin") x.runtime
  save (dir / "manifest.json") x.manifest
  save (dir / "assembly.json") x.assembly
  if let some f := x.pairing then save (dir / "pairing.bin") f

private def externalPin (length digest : String) : IO Evaluator.Pin := do
  let some n := length.toNat? | throw (IO.userError "Invalid runtime length")
  unless digest.startsWith "0x" && digest.length == 66 do
    throw (IO.userError "Provide the full 32-byte hash prefixed with 0x")
  let mut h := 0
  for c in (digest.drop 2).toString.toLower.toList do
    if c.isDigit then h := h * 16 + (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then h := h * 16 + (c.toNat - 'a'.toNat + 10)
    else throw (IO.userError "Invalid hex digit")
  return (n,BitVec.ofNat 256 h)

private def parseJob (p : Codegen.Profile) (bs : Bytes) (args : List String) : IO Job := do
  let finish (t : Decider.Target) (e : Option Bytes) (tail : List String) : IO Job := do
    let (fuel,k) ← limits tail
    return ⟨bs,p,t,e,k,fuel⟩
  match args with
  | "qvm" :: tail => finish .qvm none tail
  | "direct" :: tail => finish .direct none tail
  | "optimized" :: tail => finish (.optimized {}) none tail
  | "compact" :: tail => finish (.optimized {compact := true}) none tail
  | "external" :: src :: n :: h :: tail =>
    finish (.external (← externalPin n h)) (some (← IO.FS.readBinFile src)) tail
  | "external-image" :: src :: img :: tail =>
    finish (DeciderRequest.Bootstrap.target (← IO.FS.readBinFile img)) (some (← IO.FS.readBinFile src)) tail
  | _ => throw (IO.userError usage)

private def process (op : String) (dir : FilePath) (j : Job) : IO Unit := do
  let bytes ← match op with
  | "emit" =>
    let some x := j.issue | throw (IO.userError "Request or source certification refused")
    write dir x
    unless (← read dir j) = x do throw (IO.userError "Receipt readback mismatch")
    pure x.runtime.size
  | "check" | "check-vk-limit" =>
    let x ← read dir j
    unless Receipt.check j x do throw (IO.userError "Receipt rejected")
    pure x.runtime.size
  | _ => throw (IO.userError usage)
  if bytes > 24576 then
    let warning := s!"VK returns {bytes} bytes and exceeds the 24576-byte code-size limit. Source only."
    if op == "check-vk-limit" then throw (IO.userError warning)
    IO.eprintln s!"WARNING. {warning}"
  else
    IO.println s!"VK returns {bytes} bytes, within the 24576-byte code-size limit."
  IO.println s!"{op} OK — {Report.label j.profile}"
  if j.profile.frame then
    IO.println "CONDITIONAL. This binds pairing.bin. Independent pairing evidence on that frame is required."
  if j.target.pin.isSome then
    IO.println "External calls use the checked evaluator source. The runtime pin alone cannot establish its behavior."

def main (args : List String) : IO Unit := do
  match args with
  | ["frame",request,dest] =>
    let some (some frame) := DeciderRequest.frameOf (← IO.FS.readBinFile request)
      | throw (IO.userError "Expected a decider request containing a public setup point")
    save dest frame
    IO.println s!"{frame.size} bytes for independent pairing verification"
  | "preview" :: p :: r :: dst :: tail =>
    let profile ← parseProfile p
    let (fuel,k) ← limits tail
    let some (frame,src) := DeciderRequest.Bootstrap.preview k fuel (← IO.FS.readBinFile r)
      | throw (IO.userError "Evaluator preview refused")
    unless frame.isSome = profile.frame do throw (IO.userError "Setup profile mismatch")
    save dst src
    IO.println s!"{src.size} evaluator bytes — preliminary output only, {Report.label profile}"
  | op :: p :: r :: d :: rest =>
    let j ← parseJob (← parseProfile p) (← IO.FS.readBinFile r) rest
    process op d j
  | _ => throw (IO.userError usage)
