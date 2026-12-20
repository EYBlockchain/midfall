import Midfall.Compiler.Production.TestProfile
import Midfall.Compiler.Backend.Poseidon.Setup
import Midfall.Compiler.WidenedWitness.PoseidonPublic

/-! Closed public-point witness for the tracked Poseidon test setup.
The actual public test G2 coordinates and their inverse come from the
independent params.json. No external query result or generated artifact
is a premise of the setup proof. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance poseidonG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance poseidonG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace PublicTest.Poseidon

open Backend.F1 (request publicPoint publicPoint_bytes parameter_bytes sBytes negSBytes)
open Midfall.LoweringV2 (wordToBytesBE_size)

def input : Ceremony.Input := Coverage.pointInput Backend.F1.request publicPoint

def requestBytes : Bytes := Ceremony.encode input

def deciderBytes : Bytes := wideBytes input none

theorem closed_setup : Closed input Backend.F1.request.sG2 := by
  refine closed publicPoint_bytes Backend.F1.sum Backend.F1.setup.consistent
    ⟨Backend.F1.setup.full,?_⟩
  change Backend.F1.domain.n = 2^Backend.F1.domain.k
  rw [Backend.F1.domain_size.1,Backend.F1.domain_size.2.1]
  rfl

theorem meaning : Ceremony.Denotes requestBytes Backend.F1.request := closed_setup.typed

theorem exact_query :
    input.frame = pairingFrame
      [(g1CodecC.toEip (gsmul (p := r) Backend.F1.trapdoor g1zGen),g2foldToEip (g2foldExp 1)),
        (g1CodecC.toEip g1zGen⁻¹,sBytes)] := by
  have ht : srsTauCommitment input.basis input.key.domain.getOmega =
      gsmul (p := r) Backend.F1.trapdoor g1zGen := Backend.F1.tau
  have hp : input.point.bytes = sBytes := parameter_bytes.1
  change pairingFrame
    [(g1CodecC.toEip (srsTauCommitment input.basis input.key.domain.getOmega),
      g2foldToEip (g2foldExp 1)),(g1CodecC.toEip g1zGen⁻¹,input.point.bytes)] = _
  rw [ht,hp]

/-- Closed witness for the exact publicly encoded F1 setup, through
both binary request formats, including the independently exported bytes. -/
theorem attestation :
    Ceremony.decode requestBytes = some input ∧
    publicInput deciderBytes = some input ∧
    Ceremony.frameOf requestBytes = some input.frame ∧
    requestQuery deciderBytes = some input.frame ∧
    input.frame.size = 768 ∧ bytesSlice input.frame 512 256 = sBytes ∧
    input.point.neg = negSBytes ∧
    matchesReply .publicTest endpoint (some input.frame) (report input) = true ∧
    matchesReply .ceremony endpoint (some input.frame) (report input) = false ∧
    Law Backend.product ∧ Observed Backend.product (report input) ∧ Represented (report input) ∧
    Backend.product input.frame = true ∧
    pairingOutput Backend.product input.frame = some Ceremony.success ∧ Ceremony.success.size = 32 :=
  ⟨Ceremony.decode_encode _,wide_input _ _,closed_setup.query,wide_frame _ _,
   input.frame_size,(point_at input).trans parameter_bytes.1,parameter_bytes.2,
   closed_setup.matched,separate _ _ _,concrete,closed_setup.observed,closed_setup.represented,
   closed_setup.valid.1,closed_setup.measured.reply,wordToBytesBE_size _⟩

theorem base_generation (c : Codegen.Target) (fuel : Nat) :
    (Coverage.publicPoint Backend.F1.request publicPoint c fuel).compile =
      Codegen.generate fuel Backend.F1.input c :=
  Codegen.Job.compile_eq closed_setup.attested meaning

theorem widened_generation (t : Decider.Target) (fuel : Nat) :
    DeciderRequest.generate fuel deciderBytes t =
      (Decider.generate fuel (wideModel input none t Backend.F1.request.sG2) t).map
        (fun j => (some input.frame,j)) :=
  closed_setup.wide_generate none t fuel

theorem outer_advertised (t : Decider.Target) (ht : Coverage.Legal t) :
    Coverage.Advertised t (wide input none) :=
  ⟨Backend.F1.circuit,⟨Backend.F1.request.sG2,publicPoint_bytes,Backend.F1.setup⟩,trivial,ht⟩

theorem common (t : Decider.Target) :
    Joint Backend.product requestBytes deciderBytes Backend.F1.request
      (wideModel input none t Backend.F1.request.sG2) :=
  closed_setup.both none t

theorem check_keys : pairCheck requestBytes deciderBytes (some input.frame) = true := by
  have ok := (common .qvm).recheck
  rw [show requestQuery deciderBytes = some input.frame from wide_frame _ _] at ok
  exact ok

end PublicTest.Poseidon

#assert_axioms PublicTest.Poseidon.closed_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.meaning [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.exact_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.attestation [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.base_generation [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.widened_generation [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.outer_advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.common [propext, Classical.choice, Quot.sound] native []
#assert_axioms PublicTest.Poseidon.check_keys [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

