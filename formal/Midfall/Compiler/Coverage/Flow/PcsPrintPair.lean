import Midfall.Compiler.Coverage.Flow.PcsCodeBlocks

/-! The two-point pairing inputs are built by two atomic multiplications and two additions. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsText

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open PcsCode (invoke call checkSize)

def checkLine := "    success := and(success, eq(returndatasize(), " ++ hashHex g1Bytes ++ "))"

theorem invokeRows {gas out : E} {op input len : Nat}
    (hs : Printed [s] [call gas op input len out]) :
    Printed ["if success {",s,checkLine,"}"] [invoke gas op input len out] := by
  exact cond (xs := [s,checkLine]) (e := yvar "success")
    (Syntax.literal (by decide +kernel)) (cons hs (literal (by decide +kernel)))

theorem mulCall (hp : p < 2^256) :
    Printed ["if success {",
      "    success := staticcall(G1MSM_GAS_1PAIR, 0x0c, " ++ hashHex p ++ ", "
       ++ hashHex g1MsmPairBytes ++ ", " ++ hashHex p ++ ", " ++ hashHex g1Bytes ++ ")",
      checkLine,"}"] [invoke (yvar "G1MSM_GAS_1PAIR") 0x0c p g1MsmPairBytes (ylit p)] := by
  apply invokeRows
  exact ((((hashed hp).pre "    success := staticcall(G1MSM_GAS_1PAIR, 0x0c, " (by decide +kernel)).join ", 0xa0, "
    (by decide +kernel) (hashed hp)).post ", 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem addCall (hp : p < 2^256) :
    Printed ["if success {",
      "    success := staticcall(G1ADD_GAS, 0x0b, " ++ hashHex p ++ ", "
       ++ hashHex g1AddInputBytes ++ ", " ++ hashHex p ++ ", " ++ hashHex g1Bytes ++ ")",
      checkLine,"}"] [invoke (yvar "G1ADD_GAS") 0x0b p g1AddInputBytes (ylit p)] := by
  apply invokeRows
  exact ((((hashed hp).pre "    success := staticcall(G1ADD_GAS, 0x0b, " (by decide +kernel)).join ", 0x100, "
    (by decide +kernel) (hashed hp)).post ", 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem pair (w : VerifierMemoryLayout) (hp : w.pcsPairingScratchMptr ≤ 2^240) :
    Printed (Pcs.Render.pair w) (pcsBlock6Ast w.pcsPairingScratchMptr) := by
  have h : w.pcsPairingScratchMptr < 2^256 := by omega
  have hb : w.pcsPairingScratchMptr + g1Bytes < 2^256 :=
    by change _ + 128 < _; omega
  have ha : w.pcsPairingScratchMptr + g1AddInputBytes < 2^256 :=
    by change _ + 256 < _; omega
  simp only [Pcs.Render.pair,pcsBlock6Ast]
  refine skip (literal (by decide +kernel)) (skip (literal (by decide +kernel))
    (consOf (by decide +kernel) (cons ?_ (cons ?_ ?_))))
  · exact (((hashed h).pre "mcopy(" (by decide +kernel)).post ", G1_BASE_MPTR, 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · exact (((hashed hb).pre "mstore(" (by decide +kernel)).post ", addmod(0, sub(r, mload(V_MPTR)), r))" (by decide +kernel)).line rfl (by kernel_rfl)
  refine Printed.append (mulCall h) (cons ?_ (Printed.append (addCall h)
    (cons ?_ (cons ?_ (Printed.append (mulCall hb) (Printed.append (addCall h) ?_))))))
  · exact (((hashed hb).pre "mcopy(" (by decide +kernel)).post ", FINAL_COM_MPTR, 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · exact (((hashed hb).pre "mcopy(" (by decide +kernel)).post ", PI_MPTR, 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)
  · exact (((hashed ha).pre "mstore(" (by decide +kernel)).post ", mload(X3_MPTR))" (by decide +kernel)).line rfl (by kernel_rfl)
  · exact (((hashed h).pre "mcopy(PAIRING_RHS_MPTR, " (by decide +kernel)).post ", 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

#assert_axioms pair [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
