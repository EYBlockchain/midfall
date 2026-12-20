import Midfall.Compiler.Coverage.Flow.Table

/-! Resolve the parser and interpolation constant slots to the addresses of a planned layout. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000


open Solidity (Parameters Artifact directTable)
open Source (Table)

open PlanNew (pn)

structure Hits (z : Site) (cs : Table) : Prop where
  keys : Upper cs
  proof : cs.lookup "PROOF_CPTR" = some (z.pc)
  stop : cs.lookup "NUM_INSTANCE_CPTR" = some (z.stop)
  ins : cs.lookup "INSTANCE_CPTR" = some (z.stop+32)
  transcript : cs.lookup "TRANSCRIPT_MPTR" = some (buf)
  vkDigest : cs.lookup "VK_DIGEST_MPTR" = some (z.v)
  nInv : cs.lookup "N_INV_MPTR" = some (z.v+96)
  omega : cs.lookup "OMEGA_MPTR" = some (z.v+128)
  omegaInvToL : cs.lookup "OMEGA_INV_TO_L_MPTR" = some (z.v+192)
  theta : cs.lookup "THETA_MPTR" = some (z.t)
  beta : cs.lookup "BETA_MPTR" = some (z.t+32)
  gamma : cs.lookup "GAMMA_MPTR" = some (z.t+64)
  trashChallenge : cs.lookup "TRASH_CHALLENGE_MPTR" = some (z.t+96)
  y : cs.lookup "Y_MPTR" = some (z.t+128)
  x : cs.lookup "X_MPTR" = some (z.t+160)
  x1 : cs.lookup "X1_MPTR" = some (z.t+192)
  x2 : cs.lookup "X2_MPTR" = some (z.t+224)
  x3 : cs.lookup "X3_MPTR" = some (z.t+256)
  x4 : cs.lookup "X4_MPTR" = some (z.t+288)
  fCom : cs.lookup "F_COM_MPTR" = some (z.t+320)
  pi : cs.lookup "PI_MPTR" = some (z.t+448)
  xN : cs.lookup "X_N_MPTR" = some (z.t+832)
  xNMinus1Inv : cs.lookup "X_N_MINUS_1_INV_MPTR" = some (z.t+864)
  lLast : cs.lookup "L_LAST_MPTR" = some (z.t+896)
  lBlind : cs.lookup "L_BLIND_MPTR" = some (z.t+928)
  l0 : cs.lookup "L_0_MPTR" = some (z.t+960)
  instanceEval : cs.lookup "INSTANCE_EVAL_MPTR" = some (z.t+992)
  qEvalCptr : cs.lookup "Q_EVAL_CPTR_MPTR" = some (z.t+6432)
  reversedEvals : cs.lookup "REVERSED_EVALS_MPTR" = some (z.t+7040)
  batch : cs.lookup "BATCH_INV_SCRATCH_MPTR" = some (selBase z.s z.a)
  denoms : cs.lookup "LAGRANGE_DENOMS_MPTR" = some (lagBase z.s z.n z.a)
  advice : cs.lookup "ADVICE_COMMS_MPTR_BASE" = some (z.a)
  lookupM : cs.lookup "LOOKUP_M_COMMS_MPTR_BASE" = some (z.mult)
  permZ : cs.lookup "PERM_Z_COMMS_MPTR_BASE" = some (z.perm)
  lookupHelper : cs.lookup "LOOKUP_HELPER_COMMS_MPTR_BASE" = some (z.helper)
  lookupZ : cs.lookup "LOOKUP_Z_COMMS_MPTR_BASE" = some (z.prod)
  trashcan : cs.lookup "TRASHCAN_COMMS_MPTR_BASE" = some (z.trash)
  quotientLimb : cs.lookup "QUOTIENT_LIMB_COMMS_MPTR_BASE" = some (z.quotient)
  badShape : cs.lookup "ERR_BAD_CALLDATA_SHAPE" = some (0x1b99e37c)
  badScalar : cs.lookup "ERR_NON_CANONICAL_SCALAR" = some (Parser.scalarErr)
  badPoint : cs.lookup "ERR_BAD_POINT_ENCODING" = some (Parser.encodingErr)
  fr : cs.lookup "FR_MODULUS" = some (r)
  hi : cs.lookup "BLS_P_HI" = some (Parser.hi)
  lo : cs.lookup "BLS_P_MINUS_ONE_LO" = some (Parser.lo)
  precompile : cs.lookup "ERR_PRECOMPILE_FAILED" = some (0x84e81692)
  proofRejected : cs.lookup "ERR_PROOF_REJECTED" = some (0xc3b0d8cd)
  gas : ∃ n, cs.lookup "MODEXP_GAS" = some n

variable {z : Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}
  {pv : PlanView} {m : Model} {ar : Artifact}

set_option maxHeartbeats 1800000 in
theorem hits (h : Origin z l cfg) (hm : pv.memory = l.memory)
    (hl : pv.proofLayout = z.offsets) (hc : Parameters pv m ar.extra)
    (hhead : m.vkHeader = vkHeaderTemplateSlotsDefault) : Hits z (constTableOf m) := by
  have d := h.addresses
  have s := h.scratch
  constructor
  · exact upper hc
  · have g : (constTableOf m).lookup "PROOF_CPTR" = some (pv.proofLayout.proofCptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hl] at g
    exact g
  · have g : (constTableOf m).lookup "NUM_INSTANCE_CPTR" = some (pv.proofLayout.proofEnd) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hl,z.stop_eq] at g
    exact g
  · have g : (constTableOf m).lookup "INSTANCE_CPTR" = some (pv.proofLayout.proofEnd+32) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hl,z.stop_eq] at g
    exact g
  · have g : (constTableOf m).lookup "TRANSCRIPT_MPTR" = some (pv.memory.transcriptMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.transcript] at g
    exact g
  · have g : (constTableOf m).lookup "VK_DIGEST_MPTR" = some (pn (pv.memory.vkMptr.add m.vkHeader.vkDigest)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.vk,hhead,offset_add,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "N_INV_MPTR" = some (pn (pv.memory.vkMptr.add m.vkHeader.nInv)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.vk,hhead,offset_add,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "OMEGA_MPTR" = some (pn (pv.memory.vkMptr.add m.vkHeader.omega)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.vk,hhead,offset_add,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "OMEGA_INV_TO_L_MPTR" = some (pn (pv.memory.vkMptr.add m.vkHeader.omegaInvToL)) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.vk,hhead,offset_add,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "THETA_MPTR" = some (pn pv.memory.thetaMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.theta,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "BETA_MPTR" = some (pn pv.memory.betaMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.beta,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "GAMMA_MPTR" = some (pn pv.memory.gammaMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.gamma,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "TRASH_CHALLENGE_MPTR" = some (pn pv.memory.trashChallengeMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.trashChallenge,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "Y_MPTR" = some (pn pv.memory.yMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.y,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X_MPTR" = some (pn pv.memory.xMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.x,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X1_MPTR" = some (pn pv.memory.x1Mptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.x1,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X2_MPTR" = some (pn pv.memory.x2Mptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.x2,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X3_MPTR" = some (pn pv.memory.x3Mptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.x3,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X4_MPTR" = some (pn pv.memory.x4Mptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.x4,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "F_COM_MPTR" = some (pn pv.memory.fComMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.fCom,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "PI_MPTR" = some (pn pv.memory.piMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.pi,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X_N_MPTR" = some (pn pv.memory.xNMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.xN,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "X_N_MINUS_1_INV_MPTR" = some (pn pv.memory.xNMinus1InvMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.xNMinus1Inv,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "L_LAST_MPTR" = some (pn pv.memory.lLastMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.lLast,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "L_BLIND_MPTR" = some (pn pv.memory.lBlindMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.lBlind,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "L_0_MPTR" = some (pn pv.memory.l0Mptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.l0,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "INSTANCE_EVAL_MPTR" = some (pn pv.memory.instanceEvalMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.instanceEval,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "Q_EVAL_CPTR_MPTR" = some (pn pv.memory.qEvalCptrMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.qEvalCptr,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "REVERSED_EVALS_MPTR" = some (pn pv.memory.reversedEvalsMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.reversedEvals,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "BATCH_INV_SCRATCH_MPTR" = some (pv.memory.batchInvertScratchMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,s.batch] at g
    exact g
  · have g : (constTableOf m).lookup "LAGRANGE_DENOMS_MPTR" = some (pv.memory.lagrangeDenomsMptr) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,s.denoms] at g
    exact g
  · have g : (constTableOf m).lookup "ADVICE_COMMS_MPTR_BASE" = some (pn pv.memory.adviceCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.adviceComms,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "LOOKUP_M_COMMS_MPTR_BASE" = some (pn pv.memory.lookupMCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.lookupMComms,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "PERM_Z_COMMS_MPTR_BASE" = some (pn pv.memory.permZCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.permZComms,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "LOOKUP_HELPER_COMMS_MPTR_BASE" = some (pn pv.memory.lookupHelperCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.lookupHelperComms,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "LOOKUP_Z_COMMS_MPTR_BASE" = some (pn pv.memory.lookupZCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.lookupZComms,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "TRASHCAN_COMMS_MPTR_BASE" = some (pn pv.memory.trashcanCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.trashcanComms,pn_offset] at g
    exact g
  · have g : (constTableOf m).lookup "QUOTIENT_LIMB_COMMS_MPTR_BASE" = some (pn pv.memory.quotientLimbCommsMptrBase) :=
      get_shared hc (by decide +kernel) (by kernel_rfl)
    rw [hm,d.quotientLimbComms,pn_offset] at g
    exact g
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact get_shared hc (by decide +kernel) (by kernel_rfl)
  · exact ⟨m.templateConstants.gas.modexp,get_shared hc (by decide +kernel) (by kernel_rfl)⟩

#assert_axioms hits [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
