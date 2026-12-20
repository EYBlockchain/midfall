import Midfall.Compiler.Coverage.Arena.Model

/-! The memory map and spill rewrite yield exactly the same thirty regions used in the region proof. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

open Layout (allocated atOffset)
open WirePlan (top words)

variable {s : Streams} {n k : Nat} {key : Halo2VerifyingKey} {cfg : VerifierMemoryLayoutConfig}

namespace Spec

variable (z : Spec)

def firstEnd := z.trace+32 + z.pcs.rotPointsWords*32
def nextEnd := z.firstEnd + z.pcs.x1PowersWords*32
def lastEnd := z.nextEnd + z.pcs.qEvalSetWords*32

def pairInput (_z : Spec) : MemoryRegion :=
  ⟨"constructor_smoke_scratch",4096,768,.phase .constructorSmoke⟩
def transWindow : MemoryRegion :=
  ⟨"transcript_buffer",4096,z.transcript*32,.phase .transcript⟩
def pcsFrame (_z : Spec) : MemoryRegion :=
  ⟨"pcs_pairing_static_working",4096,1024,.phase .pcsPairing⟩
def retWord (_z : Spec) : MemoryRegion :=
  ⟨"verifier_return",4096,32,.phase .verifierReturn⟩
def qRet : MemoryRegion :=
  ⟨"quotient_return",4096,(2+z.selectors)*32,.phase .quotientReturn⟩
def batchFrame (_z : Spec) : MemoryRegion :=
  ⟨"final_pairing_scratch",4672,800,.phase .finalPairing⟩
def vkPayload : MemoryRegion :=
  ⟨"vk_payload",z.offset,z.keyBytes,.permanent⟩
def scalarBuffer : MemoryRegion :=
  ⟨"scalar_inv_scratch",z.offset-256,192,.phase .scalarInv⟩
def challenges : MemoryRegion :=
  ⟨"challenge_slots",z.challenge,0,.permanent⟩
def thetaBlock : MemoryRegion :=
  ⟨"theta_scalar_and_g1_slots",z.theta,1664,.permanent⟩
def rotations (moved : Bool) : MemoryRegion :=
  ⟨"rot_points",if moved then z.trace+32 else z.theta+1664,z.pcs.rotPointsWords*32,.phase .pcsFixed⟩
def powers (moved : Bool) : MemoryRegion :=
  ⟨"x1_powers",if moved then z.firstEnd else z.theta+2560,z.pcs.x1PowersWords*32,.phase .pcsFixed⟩
def qCom : MemoryRegion :=
  ⟨"q_com_fixed_window",z.theta+4640,z.pcs.qComWords*32,.phase .pcsFixed⟩
def evalTable (moved : Bool) : MemoryRegion :=
  ⟨"q_eval_set",if moved then z.nextEnd else z.theta+4640,z.pcs.qEvalSetWords*32,.phase .pcsFixed⟩
def cptr : MemoryRegion :=
  ⟨"q_eval_cptr_slot",z.theta+6432,32,.permanent⟩
def identityPoint : MemoryRegion :=
  ⟨"g1_identity",z.theta+6688,128,.permanent⟩
def evalSlots : MemoryRegion :=
  ⟨"decoded_evals",z.theta+7040,z.evals*32,.permanent⟩
def decompressed : MemoryRegion :=
  ⟨"decompressed_commitments",z.advice,z.commitments*128,.permanent⟩
def smokeWindow : MemoryRegion :=
  ⟨"constructor_g1msm_smoke_scratch",z.sel,z.smoke,.phase .constructorSmoke⟩
def selectorsBuffer : MemoryRegion :=
  ⟨"selector_accumulators",z.sel,z.selectors*32,.phase .pcsFinalMsm⟩
def inverter : MemoryRegion :=
  ⟨"batch_invert_scratch",z.sel,z.invBytes,.phase .lagrangeBatchInvert⟩
def denominators : MemoryRegion :=
  ⟨"lagrange_denoms",z.den,z.batch*32,.phase .lagrangeBatchInvert⟩
def quotientState : MemoryRegion :=
  ⟨"quotient_state",z.tmp,z.state*32,.phase .quotientVm⟩
def quotientStack : MemoryRegion :=
  ⟨"quotient_stack",z.stackStart,z.stackBytes,.phase .quotientVm⟩
def sourceTable : MemoryRegion :=
  ⟨"pcs_q_eval_source_table",z.tmp,z.pcs.qEvalSourceTableWords*32,.phase .pcsQEvalSourceTable⟩
def traceMsm : MemoryRegion :=
  ⟨"pcs_q_com_trace_msm",z.tmp,z.qBytes,.phase .pcsQComTrace⟩
def finalMsm : MemoryRegion :=
  ⟨"pcs_final_msm",z.tmp,z.fBytes,.phase .pcsFinalMsm⟩
def accMsm : MemoryRegion :=
  ⟨"accumulator_msm",z.accBase,z.acc*160,.phase .accumulatorMsm⟩
def accBatch (_z : Spec) : MemoryRegion :=
  ⟨"accumulator_pairing_batch",4096,576,.phase .accumulatorPairingBatch⟩
def traceWord : MemoryRegion :=
  ⟨"trace_u256_log_word",z.trace,32,.permanent⟩

def regions (moved : Bool) : List MemoryRegion :=
  [z.pairInput, z.transWindow, z.pcsFrame, z.retWord, z.qRet,
   z.batchFrame, z.vkPayload, z.scalarBuffer, z.challenges, z.thetaBlock,
   z.rotations moved, z.powers moved, z.qCom, z.evalTable moved, z.cptr,
   z.identityPoint, z.evalSlots, z.decompressed, z.smokeWindow, z.selectorsBuffer,
   z.inverter, z.denominators, z.quotientState, z.quotientStack, z.sourceTable,
   z.traceMsm, z.finalMsm, z.accMsm, z.accBatch, z.traceWord]

end Spec

end Arena

end Midfall.CheckedGenerator.Coverage
