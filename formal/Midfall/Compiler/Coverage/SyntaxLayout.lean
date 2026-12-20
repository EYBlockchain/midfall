import Midfall.Compiler.Coverage.SyntaxPrefix

/-! Constant expressions and their source declarations for the verifier.
The required range facts concern original numeric positions and costs.
Each printed pointer is a nonnegative integer that fits in 128 bits. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

structure Fits (ctx : PartialCtx) : Prop where
  proofLenCptr : Offset (Ptr.sub ctx.proofCptr 1)
  proofCptr : Offset ctx.proofCptr
  numInstanceCptr : ctx.numInstanceCptr < 2^128
  instanceCptr : ctx.instanceCptr < 2^128
  transcriptMptr : ctx.memory.transcriptMptr < 2^128
  returnMptr : ctx.memory.verifierReturnMptr < 2^128
  vkMptr : Offset ctx.memory.vkMptr
  vkDigestMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.vkDigest)
  numInstancesMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.numInstances)
  kMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.k)
  nInvMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.nInv)
  omegaMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.omega)
  omegaInvMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.omegaInv)
  omegaInvToLMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.omegaInvToL)
  hasAccumulatorMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.hasAccumulator)
  accOffsetMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.accOffset)
  numAccLimbsMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.numAccLimbs)
  numAccLimbBitsMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.numAccLimbBits)
  g1BaseMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.g1Base)
  g2BaseMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.g2Base)
  negSG2BaseMptr : Offset (Ptr.add ctx.memory.vkMptr ctx.vkHeader.negSG2Base)
  challengeMptr : Offset ctx.memory.challengeMptr
  thetaMptr : Offset ctx.memory.thetaMptr
  betaMptr : Offset ctx.memory.betaMptr
  gammaMptr : Offset ctx.memory.gammaMptr
  trashChallengeMptr : Offset ctx.memory.trashChallengeMptr
  yMptr : Offset ctx.memory.yMptr
  xMptr : Offset ctx.memory.xMptr
  x1Mptr : Offset ctx.memory.x1Mptr
  x2Mptr : Offset ctx.memory.x2Mptr
  x3Mptr : Offset ctx.memory.x3Mptr
  x4Mptr : Offset ctx.memory.x4Mptr
  fComMptr : Offset ctx.memory.fComMptr
  piMptr : Offset ctx.memory.piMptr
  accLhsMptr : Offset ctx.memory.accLhsMptr
  accRhsMptr : Offset ctx.memory.accRhsMptr
  xNMptr : Offset ctx.memory.xNMptr
  xNMinus1InvMptr : Offset ctx.memory.xNMinus1InvMptr
  lLastMptr : Offset ctx.memory.lLastMptr
  lBlindMptr : Offset ctx.memory.lBlindMptr
  l0Mptr : Offset ctx.memory.l0Mptr
  instanceEvalMptr : Offset ctx.memory.instanceEvalMptr
  quotientEvalMptr : Offset ctx.memory.quotientEvalMptr
  quotientMptr : Offset ctx.memory.quotientMptr
  fEvalMptr : Offset ctx.memory.fEvalMptr
  vMptr : Offset ctx.memory.vMptr
  finalComMptr : Offset ctx.memory.finalComMptr
  pairingLhsMptr : Offset ctx.memory.pairingLhsMptr
  pairingRhsMptr : Offset ctx.memory.pairingRhsMptr
  rotPointsMptr : Offset ctx.memory.rotPointsMptr
  x1PowersMptr : Offset ctx.memory.x1PowersMptr
  qComMptr : Offset ctx.memory.qComMptr
  qEvalSetMptr : Offset ctx.memory.qEvalSetMptr
  qEvalCptrMptr : Offset ctx.memory.qEvalCptrMptr
  g1IdentityMptr : Offset ctx.memory.g1IdentityMptr
  reversedEvalsMptr : Offset ctx.memory.reversedEvalsMptr
  selectorAccMptr : ctx.memory.selectorAccMptr < 2^128
  quotientReturnMptr : ctx.memory.quotientReturnMptr < 2^128
  batchInvScratchMptr : ctx.memory.batchInvertScratchMptr < 2^128
  lagrangeDenomsMptr : ctx.memory.lagrangeDenomsMptr < 2^128
  traceU256Mptr : ctx.memory.traceU256Mptr < 2^128
  adviceCommsMptrBase : Offset ctx.memory.adviceCommsMptrBase
  lookupMCommsMptrBase : Offset ctx.memory.lookupMCommsMptrBase
  permZCommsMptrBase : Offset ctx.memory.permZCommsMptrBase
  lookupHelperCommsMptrBase : Offset ctx.memory.lookupHelperCommsMptrBase
  lookupZCommsMptrBase : Offset ctx.memory.lookupZCommsMptrBase
  trashcanCommsMptrBase : Offset ctx.memory.trashcanCommsMptrBase
  quotientLimbCommsMptrBase : Offset ctx.memory.quotientLimbCommsMptrBase
  g1addGas : ctx.templateConstants.gas.g1add < 2^256
  g1msmGas1pair : ctx.templateConstants.gas.g1msmOnePair < 2^256
  pairingGas2pair : ctx.templateConstants.gas.pairingTwoPair < 2^256
  modexpGas : ctx.templateConstants.gas.modexp < 2^256
  g1msmGasSmoke : ctx.constructorG1msmSmokeGas < 2^256
  accRhsMsmGas : ctx.accRhsMsmGas < 2^256

def comment2005 := "\n    // Solidity ABI calldata cursors. The generated verifier accepts exactly\n    // verifyProof(bytes proof, uint256[] instances), then parses the `proof`\n    // bytes itself in the same order as the Rust verifier transcript."

def comment2013 := "    // First general-purpose memory words reserved by the generated verifier.\n    // RETURN_MPTR is a single word set to 1 on success."

theorem comment2005_read : Section comment2005.toList [] [] := by
  simp only [comment2005,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2013_read : Section comment2013.toList [] [] := by
  simp only [comment2013,Text.literalChars]
  exact Section.checked (by decide +kernel)

def calldataText (ctx : PartialCtx) : String :=
  lf comment2005 <|
  lf (row "PROOF_LEN_CPTR" 3 0 (printPtr ((Ptr.sub ctx.proofCptr 1).value))) <|
  lf (row "PROOF_CPTR" 7 0 (printPtr (ctx.proofCptr.value))) <|
  lf (row "NUM_INSTANCE_CPTR" 0 0 (hexPaddedFilter 2 (ctx.numInstanceCptr))) <|
  lf (row "INSTANCE_CPTR" 4 0 (hexPaddedFilter 2 (ctx.instanceCptr))) <|
  lf comment2013 <|
  lf (row "TRANSCRIPT_MPTR" 3 0 (hexFilter (ctx.memory.transcriptMptr))) <|
  (row "RETURN_MPTR" 7 0 (hexFilter (ctx.memory.verifierReturnMptr)))

def calldataTable (ctx : PartialCtx) : Table :=
  [("PROOF_LEN_CPTR",cAddr (Ptr.sub ctx.proofCptr 1)),
   ("PROOF_CPTR",cAddr ctx.proofCptr),
   ("NUM_INSTANCE_CPTR",ctx.numInstanceCptr),
   ("INSTANCE_CPTR",ctx.instanceCptr),
   ("TRANSCRIPT_MPTR",ctx.memory.transcriptMptr),
   ("RETURN_MPTR",ctx.memory.verifierReturnMptr)]

theorem calldata (ctx : PartialCtx) (h : Fits ctx) :
    Section (calldataText ctx).toList ((calldataTable ctx).flatMap declaration) (calldataTable ctx) := by
  exact comment2005_read.lf <|
    (Section.row (x := "PROOF_LEN_CPTR") 3 0 (by decide +kernel) h.proofLenCptr.printed).lf <|
    (Section.row (x := "PROOF_CPTR") 7 0 (by decide +kernel) h.proofCptr.printed).lf <|
    (Section.row (x := "NUM_INSTANCE_CPTR") 0 0 (by decide +kernel) (Printed.two h.numInstanceCptr)).lf <|
    (Section.row (x := "INSTANCE_CPTR") 4 0 (by decide +kernel) (Printed.two h.instanceCptr)).lf <|
    comment2013_read.lf <|
    (Section.row (x := "TRANSCRIPT_MPTR") 3 0 (by decide +kernel) (Printed.hex h.transcriptMptr)).lf <|
    (Section.row (x := "RETURN_MPTR") 7 0 (by decide +kernel) (Printed.hex h.returnMptr))

#assert_axioms calldata [propext, Classical.choice, Quot.sound] native []

def comment2017_0 := "\n    // ----------------------------------------------------------------------\n    // Verifying-key memory map. The VK header lives at VK_MPTR, followed\n    // by the quotient VM payload and commitments. After the full VK\n    // runtime comes the challenge slots (challenge_mptr..) and the\n    // per-stage scratch (theta_mptr..)."

def comment2017_1 := "    // ----------------------------------------------------------------------"

def comment2047 := ""

theorem comment2017_0_read : Section comment2017_0.toList [] [] := by
  simp only [comment2017_0,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2017_1_read : Section comment2017_1.toList [] [] := by
  simp only [comment2017_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2047_read : Section comment2047.toList [] [] := by
  simp only [comment2047,Text.literalChars]
  exact Section.checked (by decide +kernel)

def keyMemoryText (ctx : PartialCtx) : String :=
  lf comment2017_0 <|
  lf comment2017_1 <|
  lf (row "VK_MPTR" 15 0 (printPtr (ctx.memory.vkMptr.value))) <|
  lf (row "VK_DIGEST_MPTR" 8 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.vkDigest).value))) <|
  lf (row "NUM_INSTANCES_MPTR" 4 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.numInstances).value))) <|
  lf (row "K_MPTR" 16 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.k).value))) <|
  lf (row "N_INV_MPTR" 12 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.nInv).value))) <|
  lf (row "OMEGA_MPTR" 12 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.omega).value))) <|
  lf (row "OMEGA_INV_MPTR" 8 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.omegaInv).value))) <|
  lf (row "OMEGA_INV_TO_L_MPTR" 3 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.omegaInvToL).value))) <|
  lf (row "HAS_ACCUMULATOR_MPTR" 2 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.hasAccumulator).value))) <|
  lf (row "ACC_OFFSET_MPTR" 7 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.accOffset).value))) <|
  lf (row "NUM_ACC_LIMBS_MPTR" 4 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.numAccLimbs).value))) <|
  lf (row "NUM_ACC_LIMB_BITS_MPTR" 0 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.numAccLimbBits).value))) <|
  lf (row "G1_BASE_MPTR" 11 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.g1Base).value))) <|
  lf (row "G2_BASE_MPTR" 11 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.g2Base).value))) <|
  lf (row "NEG_S_G2_BASE_MPTR" 5 0 (printPtr ((Ptr.add ctx.memory.vkMptr ctx.vkHeader.negSG2Base).value))) <|
  lf comment2047 <|
  (row "CHALLENGE_MPTR" 0 0 (printPtr (ctx.memory.challengeMptr.value)))

def keyMemoryTable (ctx : PartialCtx) : Table :=
  [("VK_MPTR",cAddr ctx.memory.vkMptr),
   ("VK_DIGEST_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.vkDigest)),
   ("NUM_INSTANCES_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.numInstances)),
   ("K_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.k)),
   ("N_INV_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.nInv)),
   ("OMEGA_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.omega)),
   ("OMEGA_INV_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.omegaInv)),
   ("OMEGA_INV_TO_L_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.omegaInvToL)),
   ("HAS_ACCUMULATOR_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.hasAccumulator)),
   ("ACC_OFFSET_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.accOffset)),
   ("NUM_ACC_LIMBS_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.numAccLimbs)),
   ("NUM_ACC_LIMB_BITS_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.numAccLimbBits)),
   ("G1_BASE_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.g1Base)),
   ("G2_BASE_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.g2Base)),
   ("NEG_S_G2_BASE_MPTR",cAddr (Ptr.add ctx.memory.vkMptr ctx.vkHeader.negSG2Base)),
   ("CHALLENGE_MPTR",cAddr ctx.memory.challengeMptr)]

theorem keyMemory (ctx : PartialCtx) (h : Fits ctx) :
    Section (keyMemoryText ctx).toList ((keyMemoryTable ctx).flatMap declaration) (keyMemoryTable ctx) := by
  exact comment2017_0_read.lf <|
    comment2017_1_read.lf <|
    (Section.row (x := "VK_MPTR") 15 0 (by decide +kernel) h.vkMptr.printed).lf <|
    (Section.row (x := "VK_DIGEST_MPTR") 8 0 (by decide +kernel) h.vkDigestMptr.printed).lf <|
    (Section.row (x := "NUM_INSTANCES_MPTR") 4 0 (by decide +kernel) h.numInstancesMptr.printed).lf <|
    (Section.row (x := "K_MPTR") 16 0 (by decide +kernel) h.kMptr.printed).lf <|
    (Section.row (x := "N_INV_MPTR") 12 0 (by decide +kernel) h.nInvMptr.printed).lf <|
    (Section.row (x := "OMEGA_MPTR") 12 0 (by decide +kernel) h.omegaMptr.printed).lf <|
    (Section.row (x := "OMEGA_INV_MPTR") 8 0 (by decide +kernel) h.omegaInvMptr.printed).lf <|
    (Section.row (x := "OMEGA_INV_TO_L_MPTR") 3 0 (by decide +kernel) h.omegaInvToLMptr.printed).lf <|
    (Section.row (x := "HAS_ACCUMULATOR_MPTR") 2 0 (by decide +kernel) h.hasAccumulatorMptr.printed).lf <|
    (Section.row (x := "ACC_OFFSET_MPTR") 7 0 (by decide +kernel) h.accOffsetMptr.printed).lf <|
    (Section.row (x := "NUM_ACC_LIMBS_MPTR") 4 0 (by decide +kernel) h.numAccLimbsMptr.printed).lf <|
    (Section.row (x := "NUM_ACC_LIMB_BITS_MPTR") 0 0 (by decide +kernel) h.numAccLimbBitsMptr.printed).lf <|
    (Section.row (x := "G1_BASE_MPTR") 11 0 (by decide +kernel) h.g1BaseMptr.printed).lf <|
    (Section.row (x := "G2_BASE_MPTR") 11 0 (by decide +kernel) h.g2BaseMptr.printed).lf <|
    (Section.row (x := "NEG_S_G2_BASE_MPTR") 5 0 (by decide +kernel) h.negSG2BaseMptr.printed).lf <|
    comment2047_read.lf <|
    (Section.row (x := "CHALLENGE_MPTR") 0 0 (by decide +kernel) h.challengeMptr.printed)

#assert_axioms keyMemory [propext, Classical.choice, Quot.sound] native []

def comment2049 := "\n    // Challenge layout. Squeeze order in midnight-proofs:\n    //   user_phase challenges (variable count)\n    //   theta -> beta, gamma -> trash_challenge -> y -> x ->\n    //   x1, x2 -> x3 -> x4"

def comment2069 := "\n    // Batch-open commitments live in 4-word EIP-2537 padded slots."

def comment2073 := "\n    // Accumulator (KZG IVC)."

theorem comment2049_read : Section comment2049.toList [] [] := by
  simp only [comment2049,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2069_read : Section comment2069.toList [] [] := by
  simp only [comment2069,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2073_read : Section comment2073.toList [] [] := by
  simp only [comment2073,Text.literalChars]
  exact Section.checked (by decide +kernel)

def challengesText (ctx : PartialCtx) : String :=
  lf comment2049 <|
  lf (row "THETA_MPTR" 11 0 (printPtr (ctx.memory.thetaMptr.value))) <|
  lf (row "BETA_MPTR" 12 0 (printPtr (ctx.memory.betaMptr.value))) <|
  lf (row "GAMMA_MPTR" 11 0 (printPtr (ctx.memory.gammaMptr.value))) <|
  lf (row "TRASH_CHALLENGE_MPTR" 0 0 (printPtr (ctx.memory.trashChallengeMptr.value))) <|
  lf (row "Y_MPTR" 15 0 (printPtr (ctx.memory.yMptr.value))) <|
  lf (row "X_MPTR" 15 0 (printPtr (ctx.memory.xMptr.value))) <|
  lf (row "X1_MPTR" 14 0 (printPtr (ctx.memory.x1Mptr.value))) <|
  lf (row "X2_MPTR" 14 0 (printPtr (ctx.memory.x2Mptr.value))) <|
  lf (row "X3_MPTR" 14 0 (printPtr (ctx.memory.x3Mptr.value))) <|
  lf (row "X4_MPTR" 14 0 (printPtr (ctx.memory.x4Mptr.value))) <|
  lf comment2069 <|
  lf (row "F_COM_MPTR" 12 0 (printPtr (ctx.memory.fComMptr.value))) <|
  lf (row "PI_MPTR" 15 0 (printPtr (ctx.memory.piMptr.value))) <|
  lf comment2073 <|
  lf (row "ACC_LHS_MPTR" 9 0 (printPtr (ctx.memory.accLhsMptr.value))) <|
  (row "ACC_RHS_MPTR" 9 0 (printPtr (ctx.memory.accRhsMptr.value)))

def challengesTable (ctx : PartialCtx) : Table :=
  [("THETA_MPTR",cAddr ctx.memory.thetaMptr),
   ("BETA_MPTR",cAddr ctx.memory.betaMptr),
   ("GAMMA_MPTR",cAddr ctx.memory.gammaMptr),
   ("TRASH_CHALLENGE_MPTR",cAddr ctx.memory.trashChallengeMptr),
   ("Y_MPTR",cAddr ctx.memory.yMptr),
   ("X_MPTR",cAddr ctx.memory.xMptr),
   ("X1_MPTR",cAddr ctx.memory.x1Mptr),
   ("X2_MPTR",cAddr ctx.memory.x2Mptr),
   ("X3_MPTR",cAddr ctx.memory.x3Mptr),
   ("X4_MPTR",cAddr ctx.memory.x4Mptr),
   ("F_COM_MPTR",cAddr ctx.memory.fComMptr),
   ("PI_MPTR",cAddr ctx.memory.piMptr),
   ("ACC_LHS_MPTR",cAddr ctx.memory.accLhsMptr),
   ("ACC_RHS_MPTR",cAddr ctx.memory.accRhsMptr)]

theorem challenges (ctx : PartialCtx) (h : Fits ctx) :
    Section (challengesText ctx).toList ((challengesTable ctx).flatMap declaration) (challengesTable ctx) := by
  exact comment2049_read.lf <|
    (Section.row (x := "THETA_MPTR") 11 0 (by decide +kernel) h.thetaMptr.printed).lf <|
    (Section.row (x := "BETA_MPTR") 12 0 (by decide +kernel) h.betaMptr.printed).lf <|
    (Section.row (x := "GAMMA_MPTR") 11 0 (by decide +kernel) h.gammaMptr.printed).lf <|
    (Section.row (x := "TRASH_CHALLENGE_MPTR") 0 0 (by decide +kernel) h.trashChallengeMptr.printed).lf <|
    (Section.row (x := "Y_MPTR") 15 0 (by decide +kernel) h.yMptr.printed).lf <|
    (Section.row (x := "X_MPTR") 15 0 (by decide +kernel) h.xMptr.printed).lf <|
    (Section.row (x := "X1_MPTR") 14 0 (by decide +kernel) h.x1Mptr.printed).lf <|
    (Section.row (x := "X2_MPTR") 14 0 (by decide +kernel) h.x2Mptr.printed).lf <|
    (Section.row (x := "X3_MPTR") 14 0 (by decide +kernel) h.x3Mptr.printed).lf <|
    (Section.row (x := "X4_MPTR") 14 0 (by decide +kernel) h.x4Mptr.printed).lf <|
    comment2069_read.lf <|
    (Section.row (x := "F_COM_MPTR") 12 0 (by decide +kernel) h.fComMptr.printed).lf <|
    (Section.row (x := "PI_MPTR") 15 0 (by decide +kernel) h.piMptr.printed).lf <|
    comment2073_read.lf <|
    (Section.row (x := "ACC_LHS_MPTR") 9 0 (by decide +kernel) h.accLhsMptr.printed).lf <|
    (Section.row (x := "ACC_RHS_MPTR") 9 0 (by decide +kernel) h.accRhsMptr.printed)

#assert_axioms challenges [propext, Classical.choice, Quot.sound] native []

def comment2077 := "\n    // Lagrange / linearization scratch."

def comment2089 := "    // Legacy name: this is not h(x). It stores the expected opening\n    // scalar for the linearized commitment, i.e. the negated y-batched\n    // identity numerator reconstructed from the alleged evals at x."

theorem comment2077_read : Section comment2077.toList [] [] := by
  simp only [comment2077,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2089_read : Section comment2089.toList [] [] := by
  simp only [comment2089,Text.literalChars]
  exact Section.checked (by decide +kernel)

def evaluationsText (ctx : PartialCtx) : String :=
  lf comment2077 <|
  lf (row "X_N_MPTR" 13 0 (printPtr (ctx.memory.xNMptr.value))) <|
  lf (row "X_N_MINUS_1_INV_MPTR" 1 0 (printPtr (ctx.memory.xNMinus1InvMptr.value))) <|
  lf (row "L_LAST_MPTR" 10 0 (printPtr (ctx.memory.lLastMptr.value))) <|
  lf (row "L_BLIND_MPTR" 9 0 (printPtr (ctx.memory.lBlindMptr.value))) <|
  lf (row "L_0_MPTR" 13 0 (printPtr (ctx.memory.l0Mptr.value))) <|
  lf (row "INSTANCE_EVAL_MPTR" 4 0 (printPtr (ctx.memory.instanceEvalMptr.value))) <|
  lf comment2089 <|
  lf (row "QUOTIENT_EVAL_MPTR" 4 0 (printPtr (ctx.memory.quotientEvalMptr.value))) <|
  lf (row "QUOTIENT_MPTR" 8 0 (printPtr (ctx.memory.quotientMptr.value)) true) <|
  lf (row "F_EVAL_MPTR" 11 0 (printPtr (ctx.memory.fEvalMptr.value))) <|
  lf (row "V_MPTR" 16 0 (printPtr (ctx.memory.vMptr.value))) <|
  lf (row "FINAL_COM_MPTR" 8 0 (printPtr (ctx.memory.finalComMptr.value)) true) <|
  lf (row "PAIRING_LHS_MPTR" 5 0 (printPtr (ctx.memory.pairingLhsMptr.value)) true) <|
  (row "PAIRING_RHS_MPTR" 5 0 (printPtr (ctx.memory.pairingRhsMptr.value)) true)

def evaluationsTable (ctx : PartialCtx) : Table :=
  [("X_N_MPTR",cAddr ctx.memory.xNMptr),
   ("X_N_MINUS_1_INV_MPTR",cAddr ctx.memory.xNMinus1InvMptr),
   ("L_LAST_MPTR",cAddr ctx.memory.lLastMptr),
   ("L_BLIND_MPTR",cAddr ctx.memory.lBlindMptr),
   ("L_0_MPTR",cAddr ctx.memory.l0Mptr),
   ("INSTANCE_EVAL_MPTR",cAddr ctx.memory.instanceEvalMptr),
   ("QUOTIENT_EVAL_MPTR",cAddr ctx.memory.quotientEvalMptr),
   ("QUOTIENT_MPTR",cAddr ctx.memory.quotientMptr),
   ("F_EVAL_MPTR",cAddr ctx.memory.fEvalMptr),
   ("V_MPTR",cAddr ctx.memory.vMptr),
   ("FINAL_COM_MPTR",cAddr ctx.memory.finalComMptr),
   ("PAIRING_LHS_MPTR",cAddr ctx.memory.pairingLhsMptr),
   ("PAIRING_RHS_MPTR",cAddr ctx.memory.pairingRhsMptr)]

theorem evaluations (ctx : PartialCtx) (h : Fits ctx) :
    Section (evaluationsText ctx).toList ((evaluationsTable ctx).flatMap declaration) (evaluationsTable ctx) := by
  exact comment2077_read.lf <|
    (Section.row (x := "X_N_MPTR") 13 0 (by decide +kernel) h.xNMptr.printed).lf <|
    (Section.row (x := "X_N_MINUS_1_INV_MPTR") 1 0 (by decide +kernel) h.xNMinus1InvMptr.printed).lf <|
    (Section.row (x := "L_LAST_MPTR") 10 0 (by decide +kernel) h.lLastMptr.printed).lf <|
    (Section.row (x := "L_BLIND_MPTR") 9 0 (by decide +kernel) h.lBlindMptr.printed).lf <|
    (Section.row (x := "L_0_MPTR") 13 0 (by decide +kernel) h.l0Mptr.printed).lf <|
    (Section.row (x := "INSTANCE_EVAL_MPTR") 4 0 (by decide +kernel) h.instanceEvalMptr.printed).lf <|
    comment2089_read.lf <|
    (Section.row (x := "QUOTIENT_EVAL_MPTR") 4 0 (by decide +kernel) h.quotientEvalMptr.printed).lf <|
    (Section.row (x := "QUOTIENT_MPTR") 8 0 (by decide +kernel) h.quotientMptr.printed true).lf <|
    (Section.row (x := "F_EVAL_MPTR") 11 0 (by decide +kernel) h.fEvalMptr.printed).lf <|
    (Section.row (x := "V_MPTR") 16 0 (by decide +kernel) h.vMptr.printed).lf <|
    (Section.row (x := "FINAL_COM_MPTR") 8 0 (by decide +kernel) h.finalComMptr.printed true).lf <|
    (Section.row (x := "PAIRING_LHS_MPTR") 5 0 (by decide +kernel) h.pairingLhsMptr.printed true).lf <|
    (Section.row (x := "PAIRING_RHS_MPTR") 5 0 (by decide +kernel) h.pairingRhsMptr.printed true)

#assert_axioms evaluations [propext, Classical.choice, Quot.sound] native []

def comment2103 := "\n    // Multi-prepare scratch (sized at codegen time)."

def comment2107 := "    // Q_COM materialization is currently fused into the final MSM scratch,\n    // so this marker intentionally aliases Q_EVAL_SET_MPTR and has zero\n    // reserved capacity until a future emitter starts writing Q_COM_MPTR."

def comment2111 := "\n    // Q_EVAL_CPTR is set at runtime once the verifier reaches the q_evals\n    // block of the proof; we keep it as a memory slot for symmetry."

def comment2113_0 := "\n    // Reserved 4-word slot for the G1 identity (point at infinity) in\n    // EIP-2537 padded form. EVM memory is zero-initialised, and the verifier\n    // never writes to this region, so any read of this slot (the PCS\n    // emitters `mcopy` from it when staging identity commitments) yields\n    // 0,0,0,0 -- exactly the identity encoding the EIP-2537 precompiles"

def comment2113_1 := "    // accept. Artifacts whose PCS plan never stages an identity commitment\n    // still emit the constant; it costs no runtime bytes beyond the\n    // declaration and keeps the emitters' pointer model uniform."

def comment2115_0 := "\n    // Decoded polynomial-eval buffer (Optimisation H3). The off-chain\n    // Solidity proof shim rewrites proof scalars into canonical BE words,\n    // so `calldataload` gives the field element directly. The transcript-\n    // side `evaluations` loop range-checks and spills that value here so\n    // downstream eval references (gate evaluator + PCS q_eval Horner)"

def comment2115_1 := "    // become 3-gas `mload(...)` instead of calldata reads."

theorem comment2103_read : Section comment2103.toList [] [] := by
  simp only [comment2103,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2107_read : Section comment2107.toList [] [] := by
  simp only [comment2107,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2111_read : Section comment2111.toList [] [] := by
  simp only [comment2111,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2113_0_read : Section comment2113_0.toList [] [] := by
  simp only [comment2113_0,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2113_1_read : Section comment2113_1.toList [] [] := by
  simp only [comment2113_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2115_0_read : Section comment2115_0.toList [] [] := by
  simp only [comment2115_0,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2115_1_read : Section comment2115_1.toList [] [] := by
  simp only [comment2115_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

def scratchText (ctx : PartialCtx) : String :=
  lf comment2103 <|
  lf (row "ROT_POINTS_MPTR" 6 0 (printPtr (ctx.memory.rotPointsMptr.value))) <|
  lf (row "X1_POWERS_MPTR" 6 0 (printPtr (ctx.memory.x1PowersMptr.value))) <|
  lf comment2107 <|
  lf (row "Q_COM_MPTR" 11 0 (printPtr (ctx.memory.qComMptr.value))) <|
  lf (row "Q_EVAL_SET_MPTR" 5 0 (printPtr (ctx.memory.qEvalSetMptr.value))) <|
  lf comment2111 <|
  lf (row "Q_EVAL_CPTR_MPTR" 8 0 (printPtr (ctx.memory.qEvalCptrMptr.value))) <|
  lf comment2113_0 <|
  lf comment2113_1 <|
  lf (row "G1_IDENTITY_MPTR" 6 0 (printPtr (ctx.memory.g1IdentityMptr.value))) <|
  lf comment2115_0 <|
  lf comment2115_1 <|
  lf (row "REVERSED_EVALS_MPTR" 4 0 (printPtr (ctx.memory.reversedEvalsMptr.value))) <|
  lf (row "SELECTOR_ACC_MPTR" 5 0 (hexFilter (ctx.memory.selectorAccMptr))) <|
  lf (row "QUOTIENT_RETURN_MPTR" 2 0 (hexFilter (ctx.memory.quotientReturnMptr))) <|
  lf (row "BATCH_INV_SCRATCH_MPTR" 1 0 (hexFilter (ctx.memory.batchInvertScratchMptr))) <|
  lf (row "LAGRANGE_DENOMS_MPTR" 2 0 (hexFilter (ctx.memory.lagrangeDenomsMptr))) <|
  (row "TRACE_U256_MPTR" 7 0 (hexFilter (ctx.memory.traceU256Mptr)))

def scratchTable (ctx : PartialCtx) : Table :=
  [("ROT_POINTS_MPTR",cAddr ctx.memory.rotPointsMptr),
   ("X1_POWERS_MPTR",cAddr ctx.memory.x1PowersMptr),
   ("Q_COM_MPTR",cAddr ctx.memory.qComMptr),
   ("Q_EVAL_SET_MPTR",cAddr ctx.memory.qEvalSetMptr),
   ("Q_EVAL_CPTR_MPTR",cAddr ctx.memory.qEvalCptrMptr),
   ("G1_IDENTITY_MPTR",cAddr ctx.memory.g1IdentityMptr),
   ("REVERSED_EVALS_MPTR",cAddr ctx.memory.reversedEvalsMptr),
   ("SELECTOR_ACC_MPTR",ctx.memory.selectorAccMptr),
   ("QUOTIENT_RETURN_MPTR",ctx.memory.quotientReturnMptr),
   ("BATCH_INV_SCRATCH_MPTR",ctx.memory.batchInvertScratchMptr),
   ("LAGRANGE_DENOMS_MPTR",ctx.memory.lagrangeDenomsMptr),
   ("TRACE_U256_MPTR",ctx.memory.traceU256Mptr)]

theorem scratch (ctx : PartialCtx) (h : Fits ctx) :
    Section (scratchText ctx).toList ((scratchTable ctx).flatMap declaration) (scratchTable ctx) := by
  exact comment2103_read.lf <|
    (Section.row (x := "ROT_POINTS_MPTR") 6 0 (by decide +kernel) h.rotPointsMptr.printed).lf <|
    (Section.row (x := "X1_POWERS_MPTR") 6 0 (by decide +kernel) h.x1PowersMptr.printed).lf <|
    comment2107_read.lf <|
    (Section.row (x := "Q_COM_MPTR") 11 0 (by decide +kernel) h.qComMptr.printed).lf <|
    (Section.row (x := "Q_EVAL_SET_MPTR") 5 0 (by decide +kernel) h.qEvalSetMptr.printed).lf <|
    comment2111_read.lf <|
    (Section.row (x := "Q_EVAL_CPTR_MPTR") 8 0 (by decide +kernel) h.qEvalCptrMptr.printed).lf <|
    comment2113_0_read.lf <|
    comment2113_1_read.lf <|
    (Section.row (x := "G1_IDENTITY_MPTR") 6 0 (by decide +kernel) h.g1IdentityMptr.printed).lf <|
    comment2115_0_read.lf <|
    comment2115_1_read.lf <|
    (Section.row (x := "REVERSED_EVALS_MPTR") 4 0 (by decide +kernel) h.reversedEvalsMptr.printed).lf <|
    (Section.row (x := "SELECTOR_ACC_MPTR") 5 0 (by decide +kernel) (Printed.hex h.selectorAccMptr)).lf <|
    (Section.row (x := "QUOTIENT_RETURN_MPTR") 2 0 (by decide +kernel) (Printed.hex h.quotientReturnMptr)).lf <|
    (Section.row (x := "BATCH_INV_SCRATCH_MPTR") 1 0 (by decide +kernel) (Printed.hex h.batchInvScratchMptr)).lf <|
    (Section.row (x := "LAGRANGE_DENOMS_MPTR") 2 0 (by decide +kernel) (Printed.hex h.lagrangeDenomsMptr)).lf <|
    (Section.row (x := "TRACE_U256_MPTR") 7 0 (by decide +kernel) (Printed.hex h.traceU256Mptr))

#assert_axioms scratch [propext, Classical.choice, Quot.sound] native []

def comment2127_0 := "\n    // ----------------------------------------------------------------------\n    // Per-category bases for EIP-2537 padded G1 commitments. The proof\n    // calldata carries 128-byte uncompressed/padded G1s after the off-chain\n    // proof shim repacks midnight-proofs' native compressed stream; this\n    // region stores the 4-word slots used by PCS / quotient-fold sections.\n    //"

def comment2127_1 := "    // Cumulative offsets (in words from `comms_mptr_base`):\n    //   ADVICE_COMMS_MPTR_BASE          + 0\n    //   LOOKUP_M_COMMS_MPTR_BASE        + 4*total_advices\n    //   PERM_Z_COMMS_MPTR_BASE          + 4*total_advices + 4*num_lookups\n    //   LOOKUP_HELPER_COMMS_MPTR_BASE   + ... + 4*num_permutation_zs\n    //   LOOKUP_Z_COMMS_MPTR_BASE        + ... + 4*lookup_helper_chunks_total"

def comment2127_2 := "    //   TRASHCAN_COMMS_MPTR_BASE        + ... + 4*num_lookups\n    //   QUOTIENT_LIMB_COMMS_MPTR_BASE   + ... + 4*num_trashcans\n    // ----------------------------------------------------------------------"

theorem comment2127_0_read : Section comment2127_0.toList [] [] := by
  simp only [comment2127_0,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2127_1_read : Section comment2127_1.toList [] [] := by
  simp only [comment2127_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2127_2_read : Section comment2127_2.toList [] [] := by
  simp only [comment2127_2,Text.literalChars]
  exact Section.checked (by decide +kernel)

def commitmentsText (ctx : PartialCtx) : String :=
  lf comment2127_0 <|
  lf comment2127_1 <|
  lf comment2127_2 <|
  lf (row "ADVICE_COMMS_MPTR_BASE" 8 0 (printPtr (ctx.memory.adviceCommsMptrBase.value))) <|
  lf (row "LOOKUP_M_COMMS_MPTR_BASE" 6 0 (printPtr (ctx.memory.lookupMCommsMptrBase.value))) <|
  lf (row "PERM_Z_COMMS_MPTR_BASE" 8 0 (printPtr (ctx.memory.permZCommsMptrBase.value))) <|
  lf (row "LOOKUP_HELPER_COMMS_MPTR_BASE" 1 0 (printPtr (ctx.memory.lookupHelperCommsMptrBase.value))) <|
  lf (row "LOOKUP_Z_COMMS_MPTR_BASE" 6 0 (printPtr (ctx.memory.lookupZCommsMptrBase.value))) <|
  lf (row "TRASHCAN_COMMS_MPTR_BASE" 4 0 (printPtr (ctx.memory.trashcanCommsMptrBase.value))) <|
  (row "QUOTIENT_LIMB_COMMS_MPTR_BASE" 0 0 (printPtr (ctx.memory.quotientLimbCommsMptrBase.value)))

def commitmentsTable (ctx : PartialCtx) : Table :=
  [("ADVICE_COMMS_MPTR_BASE",cAddr ctx.memory.adviceCommsMptrBase),
   ("LOOKUP_M_COMMS_MPTR_BASE",cAddr ctx.memory.lookupMCommsMptrBase),
   ("PERM_Z_COMMS_MPTR_BASE",cAddr ctx.memory.permZCommsMptrBase),
   ("LOOKUP_HELPER_COMMS_MPTR_BASE",cAddr ctx.memory.lookupHelperCommsMptrBase),
   ("LOOKUP_Z_COMMS_MPTR_BASE",cAddr ctx.memory.lookupZCommsMptrBase),
   ("TRASHCAN_COMMS_MPTR_BASE",cAddr ctx.memory.trashcanCommsMptrBase),
   ("QUOTIENT_LIMB_COMMS_MPTR_BASE",cAddr ctx.memory.quotientLimbCommsMptrBase)]

theorem commitments (ctx : PartialCtx) (h : Fits ctx) :
    Section (commitmentsText ctx).toList ((commitmentsTable ctx).flatMap declaration) (commitmentsTable ctx) := by
  exact comment2127_0_read.lf <|
    comment2127_1_read.lf <|
    comment2127_2_read.lf <|
    (Section.row (x := "ADVICE_COMMS_MPTR_BASE") 8 0 (by decide +kernel) h.adviceCommsMptrBase.printed).lf <|
    (Section.row (x := "LOOKUP_M_COMMS_MPTR_BASE") 6 0 (by decide +kernel) h.lookupMCommsMptrBase.printed).lf <|
    (Section.row (x := "PERM_Z_COMMS_MPTR_BASE") 8 0 (by decide +kernel) h.permZCommsMptrBase.printed).lf <|
    (Section.row (x := "LOOKUP_HELPER_COMMS_MPTR_BASE") 1 0 (by decide +kernel) h.lookupHelperCommsMptrBase.printed).lf <|
    (Section.row (x := "LOOKUP_Z_COMMS_MPTR_BASE") 6 0 (by decide +kernel) h.lookupZCommsMptrBase.printed).lf <|
    (Section.row (x := "TRASHCAN_COMMS_MPTR_BASE") 4 0 (by decide +kernel) h.trashcanCommsMptrBase.printed).lf <|
    (Section.row (x := "QUOTIENT_LIMB_COMMS_MPTR_BASE") 0 0 (by decide +kernel) h.quotientLimbCommsMptrBase.printed)

#assert_axioms commitments [propext, Classical.choice, Quot.sound] native []

def comment2141_0 := "\n    // ----------------------------------------------------------------------\n    // Precompile gas bounds: the scheduled EIP-2537 costs, and for modexp the\n    // maximum over the EIP-2565 and EIP-7883 schedules.\n    //\n    // A failing EIP-2537 or modexp call consumes ALL gas supplied to the\n    // STATICCALL, so every generated call site forwards the exact scheduled"

def comment2141_1 := "    // cost instead of gas(). A malformed proof point then burns at most the\n    // scheduled cost of the single failing call instead of 63/64 of the\n    // transaction budget. The schedule is the spec-guaranteed worst case\n    // (EIP-2537 \"DDoS protection\" rationale), so these bounds are sufficient\n    // by construction on any conformant chain.\n    //"

def comment2141_2 := "    // MODEXP_GAS covers both live modexp schedules: EIP-2565 prices this\n    // frame at 1360, EIP-7883 (Osaka/Fusaka) removes the /3 divisor and\n    // prices it at 4080, so the larger bound is rendered. Forwarding the\n    // EIP-7883 bound on a pre-Osaka chain is free on success -- unused gas is\n    // returned -- while forwarding the EIP-2565 bound on a repriced chain"

def comment2141_3 := "    // reverts every proof.\n    //\n    // Liveness caveat: if a future fork reprices these precompiles above the\n    // bounds below, this verifier must be regenerated and redeployed. The\n    // constructor smoke probes forward the same bounds for EVERY precompile\n    // the runtime calls, modexp included, so deployment onto an"

def comment2141_4 := "    // already-repriced chain fails fast instead of bricking at proof time.\n    // ----------------------------------------------------------------------"

def comment2149 := "    // Exact cost of the deployment-time worst-case G1MSM smoke probe."

theorem comment2141_0_read : Section comment2141_0.toList [] [] := by
  simp only [comment2141_0,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2141_1_read : Section comment2141_1.toList [] [] := by
  simp only [comment2141_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2141_2_read : Section comment2141_2.toList [] [] := by
  simp only [comment2141_2,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2141_3_read : Section comment2141_3.toList [] [] := by
  simp only [comment2141_3,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2141_4_read : Section comment2141_4.toList [] [] := by
  simp only [comment2141_4,Text.literalChars]
  exact Section.checked (by decide +kernel)

theorem comment2149_read : Section comment2149.toList [] [] := by
  simp only [comment2149,Text.literalChars]
  exact Section.checked (by decide +kernel)

def gasText (ctx : PartialCtx) : String :=
  lf comment2141_0 <|
  lf comment2141_1 <|
  lf comment2141_2 <|
  lf comment2141_3 <|
  lf comment2141_4 <|
  lf (row "G1ADD_GAS" 9 0 (toString (ctx.templateConstants.gas.g1add))) <|
  lf (row "G1MSM_GAS_1PAIR" 2 0 (toString (ctx.templateConstants.gas.g1msmOnePair))) <|
  lf (row "PAIRING_GAS_2PAIR" 0 0 (toString (ctx.templateConstants.gas.pairingTwoPair))) <|
  lf (row "MODEXP_GAS" 7 0 (toString (ctx.templateConstants.gas.modexp))) <|
  lf comment2149 <|
  (row "G1MSM_GAS_SMOKE" 0 0 (toString (ctx.constructorG1msmSmokeGas)))

def gasTable (ctx : PartialCtx) : Table :=
  [("G1ADD_GAS",ctx.templateConstants.gas.g1add),
   ("G1MSM_GAS_1PAIR",ctx.templateConstants.gas.g1msmOnePair),
   ("PAIRING_GAS_2PAIR",ctx.templateConstants.gas.pairingTwoPair),
   ("MODEXP_GAS",ctx.templateConstants.gas.modexp),
   ("G1MSM_GAS_SMOKE",ctx.constructorG1msmSmokeGas)]

theorem gas (ctx : PartialCtx) (h : Fits ctx) :
    Section (gasText ctx).toList ((gasTable ctx).flatMap declaration) (gasTable ctx) := by
  exact comment2141_0_read.lf <|
    comment2141_1_read.lf <|
    comment2141_2_read.lf <|
    comment2141_3_read.lf <|
    comment2141_4_read.lf <|
    (Section.row (x := "G1ADD_GAS") 9 0 (by decide +kernel) (Printed.nat h.g1addGas)).lf <|
    (Section.row (x := "G1MSM_GAS_1PAIR") 2 0 (by decide +kernel) (Printed.nat h.g1msmGas1pair)).lf <|
    (Section.row (x := "PAIRING_GAS_2PAIR") 0 0 (by decide +kernel) (Printed.nat h.pairingGas2pair)).lf <|
    (Section.row (x := "MODEXP_GAS") 7 0 (by decide +kernel) (Printed.nat h.modexpGas)).lf <|
    comment2149_read.lf <|
    (Section.row (x := "G1MSM_GAS_SMOKE") 0 0 (by decide +kernel) (Printed.nat h.g1msmGasSmoke))

#assert_axioms gas [propext, Classical.choice, Quot.sound] native []

def comment2152 := "    // Worst-case accumulator RHS MSM: carried RHS point plus every generated\n    // fixed-base tail scalar nonzero. Zero tail scalars are omitted at\n    // runtime, which only lowers the actual cost below this bound."

theorem comment2152_read : Section comment2152.toList [] [] := by
  simp only [comment2152,Text.literalChars]
  exact Section.checked (by decide +kernel)

def carryText (ctx : PartialCtx) : String :=
  lf comment2152 <|
  (row "ACC_RHS_MSM_GAS" 0 0 (toString (ctx.accRhsMsmGas)))

def carryTable (ctx : PartialCtx) : Table :=
  [("ACC_RHS_MSM_GAS",ctx.accRhsMsmGas)]

theorem carry (ctx : PartialCtx) (h : Fits ctx) :
    Section (carryText ctx).toList ((carryTable ctx).flatMap declaration) (carryTable ctx) := by
  exact comment2152_read.lf <|
    (Section.row (x := "ACC_RHS_MSM_GAS") 0 0 (by decide +kernel) (Printed.nat h.accRhsMsmGas))

#assert_axioms carry [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Constants
