import Midfall.Compiler.Coverage.SyntaxCarry
import Midfall.Compiler.Coverage.SyntaxTyping
import Midfall.Compiler.Coverage.SyntaxHelpers
import Midfall.Compiler.Coverage.SyntaxColumns

/-! The shared names and arities available in each verifier body. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

def common : Names :=
  ["EXPECTED_VK_PAYLOAD_LENGTH","EXPECTED_VK_LENGTH","EXPECTED_VK_CODEHASH_WORD"] ++
    Constants.fixedNames.val ++ Constants.errorsTable.map Prod.fst

def base : Prototypes :=
  [("fail",1,0),("scalar_inv",1,1),("transcript_init",0,1),("common_word",2,1),
   ("common_uncompressed_g1",2,1),("squeeze_to",2,1),("batch_invert",5,2),("ec_pairing",3,1)]

def acc : Prototypes :=
  [("load_acc_coord_shifted",5,2),("is_bls_p_minus_one",2,1),("check_acc_coord_packing",4,1),
   ("load_acc_coord",5,3),("load_acc_point",5,2),("validate_public_accumulator",2,2)]

def walked : Names :=
  ["acc_precompile_failed","buf_len","proof_cptr","advice_walk","lookup_m_walk",
    "perm_z_walk","lookup_helper_walk","lookup_z_walk","trashcan_walk","quotient_walk",
    "lagrange_precompile_failed"]

def main : Ctx :=
  ⟨[],base,["success","r","vk"],
    walked ++ ["quotientEvaluator","q_program_fail","q_pow5","q_limb7","q_limb7_wide"] ++ acc.map Prod.fst,false,false,false⟩

theorem base_prototypes (n : Nat) : prototypes (Helpers.code n) = base := by kernel_rfl

theorem acc_prototypes (n p : Nat) : prototypes (Carry.code n p) = acc := by kernel_rfl

#assert_axioms base_prototypes [propext] native []
#assert_axioms acc_prototypes [propext] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
