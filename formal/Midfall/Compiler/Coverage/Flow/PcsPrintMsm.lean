import Midfall.Compiler.Coverage.Flow.PcsPrintPair
import Midfall.Compiler.Coverage.SyntaxFits

/-! Expressions and pair writes in the fused final multiscalar multiplication. -/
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

variable {m : ConstraintSystemMeta} {d : Data} {w : VerifierMemoryLayout}
   {q cur : String} {tr : Bool} {x y : E} {es : List CommitmentEntry}
   {c : CommitmentEntry}

open Pcs.Render (finalPass)
open PcsCode (addr)

theorem xpower (hi : i * wordBytes < 2^256) :
    Span ("mload(add(X1_POWERS_MPTR, " ++ hashHex (i * wordBytes) ++ "))")
      (expression (x1Pow i)) :=
  (((hashed hi).pre "mload(add(X1_POWERS_MPTR, " (by decide +kernel)).post
      "))" (by decide +kernel)).eq rfl (by kernel_rfl)

theorem scalar (w : VerifierMemoryLayout) (j : Nat) (hi : i * wordBytes < 2^256) :
    Span ((finalPass w).scalar j i) (expression (pcsFinalMsmScalar j i)) := by
  simp only [finalPass,pcsFinalMsmScalar]
  split <;> split
  · exact decimal (n := 1) (by decide)
  · exact xpower hi
  · exact suffix "x4_pow_" (by decide +kernel) _
  · exact ((((xpower hi).pre "mulmod(" (by decide +kernel)).join ", "
    (by decide +kernel) (suffix "x4_pow_" (by decide +kernel) j)).post ", r)" (by decide +kernel)).eq (by apply String.toList_inj.mp; simp only [String.toList_append,List.append_assoc]; kernel_rfl) (by kernel_rfl)

theorem msmPair (hp : p + g1Bytes < 2^256)
    (hs : Span s (expression x)) (ht : Span t (expression y)) :
    Printed ["mcopy(" ++ hashHex p ++ ", " ++ s ++ ", " ++ hashHex g1Bytes ++ ")",
      "mstore(" ++ hashHex (p + g1Bytes) ++ ", " ++ t ++ ")"] (pcsMsmPair p x y) := by
  refine cons ?_ ?_
  · exact ((((hashed (n := p) (by omega)).pre "mcopy(" (by decide +kernel)).join ", "
    (by decide +kernel) (hs)).post ", 0x80)" (by decide +kernel)).line (by
    simp only [String.toList_append,List.append_assoc]
    kernel_rfl) (by
      simp only [body,statement,yexpr,yop,expression,Scope.Grammar.arguments,List.cons_append,
        List.nil_append,List.isEmpty_cons,List.isEmpty_nil,ite_false,Bool.false_eq_true,ite_true,
        List.append_nil,List.append_assoc]
      kernel_rfl)
  · exact ((((hashed hp).pre "mstore(" (by decide +kernel)).join ", "
    (by decide +kernel) (ht)).post ")" (by decide +kernel)).line rfl (by
      simp only [body,statement,yexpr,yop,expression,Scope.Grammar.arguments,
        List.isEmpty_cons,List.isEmpty_nil,ite_false,Bool.false_eq_true,ite_true,
        List.append_nil,List.append_assoc]
      kernel_rfl)

theorem binder (h : Span q [q]) (ht : Span t (expression y)) :
    Printed ["let " ++ q ++ " := " ++ t] [ylet q y] := by
  exact (((h).pre "let " (by decide +kernel)).join " := "
    (by decide +kernel) (ht)).line rfl (by
      simp only [body,statement,ylet,Scope.Grammar.assign,List.append_nil]
      kernel_rfl)

theorem limbSource (hi : i * g1Bytes < 2^256) :
    Span ("add(QUOTIENT_LIMB_COMMS_MPTR_BASE, " ++ hashHex (i*g1Bytes) ++ ")")
      (expression (yop Op.add [yvar "QUOTIENT_LIMB_COMMS_MPTR_BASE",ylit (i*g1Bytes)])) :=
  (((hashed hi).pre "add(QUOTIENT_LIMB_COMMS_MPTR_BASE, " (by decide +kernel)).post
      ")" (by decide +kernel)).eq rfl (by kernel_rfl)

theorem selectorScalar (hq : Span q [q]) (hi : i * wordBytes < 2^256) :
    Span ("mulmod(" ++ q ++ ", " ++
      ("mload(add(SELECTOR_ACC_MPTR, " ++ hashHex (i * wordBytes) ++ "))") ++ ", r)")
      (expression (yop Op.mulmod [yvar q,yop Op.mload [yop Op.add
        [yvar "SELECTOR_ACC_MPTR", ylit (i * wordBytes)]],yvar "r"])) := by
  exact ((((hq).pre "mulmod(" (by decide +kernel)).join ", mload(add(SELECTOR_ACC_MPTR, "
    (by decide +kernel) (hashed hi)).post ")), r)" (by decide +kernel)).eq (by apply String.toList_inj.mp; simp only [String.toList_append,List.append_assoc]; kernel_rfl) (by kernel_rfl)

theorem addrFits (hw : w.pcsFinalMsmScratchMptr ≤ 2^240) (hk : k ≤ 2^64) :
    addr w.pcsFinalMsmScratchMptr k + g1Bytes < 2^256 := by
  change w.pcsFinalMsmScratchMptr + k * 160 + 128 < _
  omega

#assert_axioms scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms msmPair [propext, Classical.choice, Quot.sound] native []
#assert_axioms selectorScalar [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
