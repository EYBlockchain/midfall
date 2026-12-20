import Midfall.Compiler.Coverage.SyntaxLayout

/-! The build ID separates the layout constants from fixed error selectors,
field constants and the optional Direct declarations. -/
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

def notice_1 := "\n    /// @notice Build identity for this generated artifact (P10/L-8).\n    /// @dev keccak256 over: the domain tag \"halo2-solidity-verifier-build-v1\",\n    ///      the u64-length-prefixed generator feature profile, the vk_digest,\n    ///      the expected VK runtime codehash (zero when the VK is embedded),"

theorem notice_1_read : Section notice_1.toList [] [] := by
  simp only [notice_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

def notice_2 := "    ///      the SRS fingerprint keccak(\"halo2-solidity-verifier-srs-v1\" || n\n    ///      || G2 || s_g2 || [tau]G1), and an optional 32-byte deployment\n    ///      provenance tag (0x00 marker when absent, 0x01 || tag when set).\n    ///      The deployment record must publish these preimage components so"

theorem notice_2_read : Section notice_2.toList [] [] := by
  simp only [notice_2,Text.literalChars]
  exact Section.checked (by decide +kernel)

def notice_3 := "    ///      third parties can recompute the id; see\n    ///      docs/reference/DEPLOYMENT_AND_INCIDENT_RESPONSE.md."

theorem notice_3_read : Section notice_3.toList [] [] := by
  simp only [notice_3,Text.literalChars]
  exact Section.checked (by decide +kernel)

def noticeText := lf notice_1 <| lf notice_2 <| notice_3

theorem notice_read : Section noticeText.toList [] [] :=
  notice_1_read.lf <|
  notice_2_read.lf <|
  notice_3_read

def errors_1 := "\n    // ----------------------------------------------------------------------\n    // Typed-error selectors (P4/L-3): bytes4(keccak256(\"Name()\")) of the\n    // errors declared on the contract, as Yul-readable constants. The\n    // `fail(sel)` helper in AssemblyHelpers.yul writes the selector to"

theorem errors_1_read : Section errors_1.toList [] [] := by
  simp only [errors_1,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_2 := "    // scratch 0x00 and reverts with 4 bytes. Pinned by\n    // `p4_error_selectors_match_declared_errors` in src/lowering/tests.rs.\n    // ----------------------------------------------------------------------\n    uint256 internal constant ERR_BAD_CALLDATA_SHAPE      = 0x1b99e37c;"

def errors_2Rows : Table := [("ERR_BAD_CALLDATA_SHAPE",0x1b99e37c)]

theorem errors_2_read : Section errors_2.toList (errors_2Rows.flatMap declaration) errors_2Rows := by
  simp only [errors_2,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_3 := "    uint256 internal constant ERR_VK_MISMATCH             = 0xa447d73e;\n    uint256 internal constant ERR_NON_CANONICAL_SCALAR    = 0x77530042;\n    uint256 internal constant ERR_BAD_POINT_ENCODING      = 0xf27905ec;\n    uint256 internal constant ERR_PRECOMPILE_FAILED       = 0x84e81692;"

def errors_3Rows : Table := [("ERR_VK_MISMATCH",0xa447d73e),
       ("ERR_NON_CANONICAL_SCALAR",0x77530042),
       ("ERR_BAD_POINT_ENCODING",0xf27905ec),
       ("ERR_PRECOMPILE_FAILED",0x84e81692)]

theorem errors_3_read : Section errors_3.toList (errors_3Rows.flatMap declaration) errors_3Rows := by
  simp only [errors_3,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_4 := "    uint256 internal constant ERR_PROOF_REJECTED          = 0xc3b0d8cd;\n    uint256 internal constant ERR_QUOTIENT_PROGRAM_INVALID = 0x3cc81b89;\n    uint256 internal constant ERR_MEMORY_LAYOUT_VIOLATED   = 0xc9888d23;\n\n    // BLS12-381 scalar-field modulus, used for transcript challenges and all\n    // Halo2 verifier arithmetic."

def errors_4Rows : Table := [("ERR_PROOF_REJECTED",0xc3b0d8cd),
       ("ERR_QUOTIENT_PROGRAM_INVALID",0x3cc81b89),
       ("ERR_MEMORY_LAYOUT_VIOLATED",0xc9888d23)]

theorem errors_4_read : Section errors_4.toList (errors_4Rows.flatMap declaration) errors_4Rows := by
  simp only [errors_4,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_5 := "    uint256 internal constant FR_MODULUS        = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;\n\n    // BLS12-381 Fp modulus minus one, split like an EIP-2537 coordinate:\n    // high word = 16 zero bytes || top 16 coordinate bytes, low word =\n    // bottom 32 coordinate bytes."

def errors_5Rows : Table := [("FR_MODULUS",0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001)]

theorem errors_5_read : Section errors_5.toList (errors_5Rows.flatMap declaration) errors_5Rows := by
  simp only [errors_5,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_6 := "    uint256 internal constant BLS_P_HI             = 0x000000000000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd7;\n    uint256 internal constant BLS_P_MINUS_ONE_LO   = 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa;\n    // Packed public-accumulator sentinels for the shifted coordinate codec."

def errors_6Rows : Table := [("BLS_P_HI",0x000000000000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd7),
       ("BLS_P_MINUS_ONE_LO",0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)]

theorem errors_6_read : Section errors_6.toList (errors_6Rows.flatMap declaration) errors_6Rows := by
  simp only [errors_6,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_7 := "    // The `_WITH_ID_FLAG` variant is used only for the first x-coordinate word.\n    uint256 internal constant BLS_P_MINUS_ONE_PACKED_0 = 0x00000000f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa;"

def errors_7Rows : Table := [("BLS_P_MINUS_ONE_PACKED_0",0x00000000f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa)]

theorem errors_7_read : Section errors_7.toList (errors_7Rows.flatMap declaration) errors_7Rows := by
  simp only [errors_7,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errors_8 := "    uint256 internal constant BLS_P_MINUS_ONE_PACKED_0_WITH_ID_FLAG = 0x00000000f38512bf6730d2a0f6b0f6241eabfffeb153ffffbafeffffffffaaaa;\n    uint256 internal constant BLS_P_MINUS_ONE_PACKED_1 = 0x0000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd764774b84;"

def errors_8Rows : Table := [("BLS_P_MINUS_ONE_PACKED_0_WITH_ID_FLAG",0x00000000f38512bf6730d2a0f6b0f6241eabfffeb153ffffbafeffffffffaaaa),
       ("BLS_P_MINUS_ONE_PACKED_1",0x0000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd764774b84)]

theorem errors_8_read : Section errors_8.toList (errors_8Rows.flatMap declaration) errors_8Rows := by
  simp only [errors_8,Text.literalChars]
  exact Section.checked (by decide +kernel)

def errorsText := lf errors_1 <| lf errors_2 <| lf errors_3 <| lf errors_4 <| lf errors_5 <| lf errors_6 <| lf errors_7 <| errors_8

def errorsTable : Table :=
  [("ERR_BAD_CALLDATA_SHAPE",0x1b99e37c),
   ("ERR_VK_MISMATCH",0xa447d73e),
   ("ERR_NON_CANONICAL_SCALAR",0x77530042),
   ("ERR_BAD_POINT_ENCODING",0xf27905ec),
   ("ERR_PRECOMPILE_FAILED",0x84e81692),
   ("ERR_PROOF_REJECTED",0xc3b0d8cd),
   ("ERR_QUOTIENT_PROGRAM_INVALID",0x3cc81b89),
   ("ERR_MEMORY_LAYOUT_VIOLATED",0xc9888d23),
   ("FR_MODULUS",0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001),
   ("BLS_P_HI",0x000000000000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd7),
   ("BLS_P_MINUS_ONE_LO",0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa),
   ("BLS_P_MINUS_ONE_PACKED_0",0x00000000f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa),
   ("BLS_P_MINUS_ONE_PACKED_0_WITH_ID_FLAG",0x00000000f38512bf6730d2a0f6b0f6241eabfffeb153ffffbafeffffffffaaaa),
   ("BLS_P_MINUS_ONE_PACKED_1",0x0000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd764774b84)]

theorem errors_read : Section errorsText.toList (errorsTable.flatMap declaration) errorsTable :=
  errors_1_read.lf <|
  errors_2_read.lf <|
  errors_3_read.lf <|
  errors_4_read.lf <|
  errors_5_read.lf <|
  errors_6_read.lf <|
  errors_7_read.lf <|
  errors_8_read

#assert_axioms notice_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms errors_read [propext, Classical.choice, Quot.sound] native []

structure Late (hd : Header) (cs : Chars) (ts : Toks) (xs : Table) : Prop where
  tokens : Lex.Rich (Lex.Last hd) cs ts
  fields : Rows.fields cs = xs

variable {x y : String} {cs ds : Chars} {ts us : Toks} {xs ys : Table} {hd : Header}

theorem Late.left (a : Section cs ts xs) (b : Late hd ds us ys) :
    Late hd (Lex.join cs ds) (ts ++ us) (xs ++ ys) := by
  obtain ⟨_,hx,hp,ha⟩ := a.tokens
  obtain ⟨_,hy,hq,hb⟩ := b.tokens
  exact ⟨⟨_,hx.join hy,fun t ht => (List.mem_append.mp ht).elim (hp _) (hq _),
    Lex.last_append ha hb⟩,by rw [Rows.join,a.fields,b.fields]⟩

theorem Late.right (a : Late hd cs ts xs) (b : Section ds us ys) :
    Late hd (Lex.join cs ds) (ts ++ us) (xs ++ ys) := by
  obtain ⟨_,hx,hp,ha⟩ := a.tokens
  obtain ⟨_,hy,hq,hb⟩ := b.tokens
  exact ⟨⟨_,hx.join hy,fun t ht => (List.mem_append.mp ht).elim (hp _) (hq _),
    ⟨Lex.clear_append ha.1 hb.1,ha.2.1,(Lex.last_more ha hb.1).2.1⟩⟩,
    by rw [Rows.join,a.fields,b.fields]⟩

def build (n : Nat) := "    bytes32 public constant BUILD_ID = " ++ hexPaddedFilter 64 n ++ ";"

def lastText (n : Nat) := lf (lf noticeText (build n)) errorsText

theorem late (h : hd.buildId < 2^256) :
    Late hd (lastText hd.buildId).toList
      (Section.buildWords hd.buildId ++ errorsTable.flatMap declaration) errorsTable := by
  have u : Late hd (Section.buildText hd.buildId) (Section.buildWords hd.buildId) [] :=
    ⟨Section.build h,Section.build_fields h⟩
  have e : (build hd.buildId).toList = Section.buildText hd.buildId := by
    simp only [build,Section.buildText,String.toList_append,Text.literalChars]
  rw [lastText,lf_chars,lf_chars,e]
  exact (Late.left notice_read u).right errors_read

#assert_axioms Late.left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Late.right [propext, Classical.choice, Quot.sound] native []
#assert_axioms late [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Constants
