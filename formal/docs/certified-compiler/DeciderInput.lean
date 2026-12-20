import Midfall.Instances.PoseidonFixture
import Midfall.Compiler.DeciderRequest.Model

/-! Read the constraint system, verifying key and accumulator shape directly
from the public decider export. This is an executable integration test.
The historical export lacks the setup basis. The shape probe uses a
deliberately public test setup, never an assertion about that ceremony. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.DeciderFixture

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Generator.Certified
open Midfall.Instances Midfall.Yul Midfall.Assumptions Midfall.Conformance
open Midfall.Instances.PoseidonFixture
open Release.Pinned

scoped instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
scoped instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

abbrev Input := GenInput r G₁z G2fold G₁z

def points (v : JValue) (name : String) : Except String (Array G₁z) := do
  (← jHexArr v name).mapM fun b =>
    match g1CodecC.ofCompressed? b with
    | .some p => .ok p
    | .none => .error ("bad compressed point in " ++ name)

def key (v c : JValue) : Except String (VerifyingKey (Fr r) G₁z) := do
  let info ← parseVk v
  let .ok dom := EvaluationDomain.new Release.Pinned.field info.csDegree info.k
    | throw "invalid evaluation domain"
  unless dom.n == info.n && info.csDegree == (← jNat c "cs_degree") &&
      info.truncatedChallenges && info.scalarNumBits == 255 && info.transcriptRepr.size == 32 &&
      bytesToNatBE info.transcriptRepr < r &&
      dom.omega.val == bytesToNatBE (← jHexFixed v "omega_be_hex" 32) &&
      dom.omegaInv.val == bytesToNatBE (← jHexFixed v "omega_inv_be_hex" 32) do
    throw "invalid verifier profile"
  let fixed ← points v "fixed_commitments_compressed_hex"
  let perm ← points v "permutation_commitments_compressed_hex"
  let phases ← jNatArr v "advice_column_phase"
  let aq ← jQueryArr v "advice_queries"
  let flags ← jSelectorFlags v "selector_flags"
  unless phases.size == info.numAdviceColumns && aq.all (fun q => q.1 < phases.size) do
    throw "invalid advice columns"
  let bare : ConstraintSystem (Fr r) :=
    { ConstraintSystem.default with
      numFixedColumns := info.numFixedColumns
      numAdviceColumns := info.numAdviceColumns
      numInstanceColumns := info.numInstanceColumns
      numSelectors := flags.size
      selectorFlags := flags
      numChallenges := info.numChallenges
      adviceColumnPhase := phases.map fun ph => { val := ph }
      adviceQueries := aq.map fun (i,d) =>
        (⟨i,.advice {phase := ⟨phases[i]?.getD 0⟩}⟩,.value d)
      numAdviceQueries := (Array.range info.numAdviceColumns).map fun i =>
        (aq.filter fun q => q.1 == i).size
      instanceQueries := (← jQueryArr v "instance_queries").map fun (i,d) =>
        (⟨i,.instance⟩,.value d)
      fixedQueries := (← jQueryArr v "fixed_queries").map fun (i,d) =>
        (⟨i,.fixed⟩,.value d) }
  let cs : ConstraintSystem (Fr r) :=
    { bare with
      challengePhase := (← jNatArr c "challenge_phase").map fun ph => ({val := ph} : Phase)
      gates := ← (← jArray c "gates").mapM jGate
      permutation := {columns := ← (← jArray c "permutation_columns").mapM jColumnOf}
      lookups := ← jLookups (← jArray c "lookups")
      trashcans := ← (← jArray c "trashcans").mapM jTrash }
  unless fixed.size == cs.numFixedColumns && perm.size == cs.permutation.columns.size &&
      cs.lookups.size == (← jNat v "num_lookups") && cs.trashcans.size == (← jNat v "num_trashcans") do
    throw "circuit and key disagree"
  return { domain := dom, fixedCommitments := fixed, permutation := { commitments := perm },
           cs := cs, csDegree := info.csDegree, transcriptRepr := (bytesToNatBE info.transcriptRepr : Fr r) }

structure Data where
  vk : VerifyingKey (Fr r) G₁z
  cfg : GeneratorConfig
  pin : Nat × Word256

def parse (v c p : JValue) : Except String Data := do
  let vk ← key v c
  let a ← jObject p "accumulator"
  let ext ← jObject p "external_quotient"
  let offset ← jNat a "offset"
  let n ← jNat p "num_instances"
  let ch ← jString ext "codehash_word"
  unless (← jBool ext "authorized") && ch.startsWith "0x" &&
      (← jString a "kind") == "pointAndScalar" &&
      (← jNat a "limb_bits") == 56 && (← jNat a "num_limbs") == 7 &&
      (← jNat a "payload_words") == 12 && (← jArray a "fixed_scalar_tail").isEmpty &&
      (← jNat p "final_acc_offset") == offset && n == offset + 12 &&
      (← jNat v "nb_public_inputs") == n && (← jNat v "num_committed_instances") == 1 &&
      (← jNat p "k") == vk.domain.k && (← jNat p "ivc_k") + 1 == vk.domain.k &&
      (← jString p "g2_compressed_hex") == (← jString p "ivc_g2_compressed_hex") &&
      (← jString p "s_g2_compressed_hex") == (← jString p "ivc_s_g2_compressed_hex") do
    throw "incompatible decider parameters"
  let h ← jHexBytes (ch.drop 2).toString 32
  return ⟨vk, { GeneratorConfig.new n 1 with
    accumulator := some (Generator.AccumulatorEncoding.new offset 7 56) },
    (← jNat ext "runtime_len", BitVec.ofNat 256 (bytesToNatBE h))⟩

def load (dir : System.FilePath := "fixtures/conformance/ivc") : IO Data := do
  let read (f : String) : IO JValue := do
    IO.ofExcept (jParse (← IO.FS.readFile (dir / f)))
  IO.ofExcept (parse (← read "vk.json") (← read "cs.json") (← read "params.json"))

def Data.input (d : Data) (basis : List G₁z) (tau : G2fold) (external : Bool) : Input :=
  let q : Request := ⟨d.vk,basis,tau,d.cfg.numInstances,none⟩
  { q.input with cfg := d.cfg, flags := { q.input.flags with
      externalQuotient := external, expectedQuotient := if external then some d.pin else none } }

/-- Fast test of generation before setup-length validation. The singleton
basis at τ = 1 is strictly for inspecting the lowering of the real key.
The checked compiler must reject a truncated basis. -/
def probe (external : Bool := true) : IO (Input × CertOut) := do
  let d ← load
  let gi := d.input [g1zGen] (g2foldExp 1) external
  let .ok out := Certified.generate gi | throw (IO.userError "raw generation refused")
  return (gi,out)

/-- This converts only the *format* of the original F1 test setup. It
retains every basis point and encodes the public G2 point of the same
scalar. The SRS is still an insecure public test vector. -/
def poseidon (file : System.FilePath) : IO DeciderRequest.Input := do
  let some q := Midfall.CheckedGenerator.Request.decode (← IO.FS.readBinFile file)
    | throw (IO.userError "Expected a pinned public test request")
  let some p := Ceremony.Point.parse (g2foldToEip q.sG2)
    | throw (IO.userError "Invalid setup point")
  return ⟨q.key,q.instances,none,q.tag,some (q.basis,p)⟩

def writeRequest (file : System.FilePath) (q : DeciderRequest.Input) : IO Unit := do
  let raw := DeciderRequest.encode q
  let some q' := DeciderRequest.decode raw | throw (IO.userError "Roundtrip failed")
  unless DeciderRequest.encode q' == raw &&
      (DeciderRequest.decode (raw.push 0)).isNone &&
      (DeciderRequest.decode (raw.extract 0 (raw.size-1))).isNone do
    throw (IO.userError "Unexpected binary decoder behavior")
  IO.FS.withFile file .writeNew fun h => h.write raw
  IO.println s!"{file} {raw.size} bytes, k={q.key.domain.k}, instances={q.instances}, offset={q.accOffset}"

end Midfall.CheckedGenerator.DeciderFixture

open Midfall.CheckedGenerator Midfall.CheckedGenerator.DeciderFixture in
def main (args : List String) : IO Unit := do
  match args with
  | ["ivc",file] =>
    let d ← load
    writeRequest file ⟨d.vk,d.cfg.numInstances,d.cfg.accumulator.map (·.offset),none,none⟩
    IO.println "For shape testing only. The historical key is paired with a public tau=1 setup."
  | ["poseidon",src,file] =>
    writeRequest file (← poseidon src)
    IO.println "Public-point encoding of the insecure Poseidon test SRS. Requires pairing evidence."
  | _ => throw (IO.userError "Expected ivc NEW-FILE or poseidon PUBLIC-TEST-REQUEST NEW-FILE")
