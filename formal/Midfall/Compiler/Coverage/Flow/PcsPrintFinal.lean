import Midfall.Compiler.Coverage.Flow.PcsPrintX4

/-! Complete the fused MSM with the final commitment, gas calculation and return-width guard. -/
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
set_option maxHeartbeats 390000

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
variable {a : Pcs.Render.Cursor} {b' : PcsCode.Cursor}

def gasComment (n : Nat) := "    // exact EIP-2537 G1MSM cost for " ++ toString n ++ " pair(s)"

theorem gasComment_ok (n : Nat) : Printed [gasComment n] [] := by
  have hn := ((show Comment " exact EIP-2537 G1MSM cost for ".toList by decide).append
    (Comment.decimal n)).append (show Comment " pair(s)".toList by decide)
  have ht := (Piece.replicate 20).append ((Piece.replicate 4).append (Comment.line hn))
  apply Printed.single
  simp only [row,gasComment,String.toList_append,List.append_assoc] at ht ⊢
  exact ht

def staticLine (n p len : Nat) :=
  "    success := staticcall(" ++ toString (Midfall.Yul.g1MsmGasPairs n) ++ ", 0x0c, "
    ++ hashHex p ++ ", " ++ hashHex len ++ ", FINAL_COM_MPTR, " ++ hashHex g1Bytes ++ ")"

theorem invokeFinal (hn : n ≤ 2^64) (hp : p ≤ 2^240) (hl : k ≤ 2^64) :
    Printed ["if success {",gasComment n,staticLine n p k,checkLine,"}","mstore(V_MPTR, v)"]
      [PcsCode.invoke (ylit (Midfall.Yul.g1MsmGasPairs n)) 0x0c p k
        (yvar "FINAL_COM_MPTR"),PcsCode.storeV] := by
  refine Printed.append (xs := ["if success {",gasComment n,staticLine n p k,checkLine,"}"])
    (a := [PcsCode.invoke (ylit (Midfall.Yul.g1MsmGasPairs n)) 0x0c p k (yvar "FINAL_COM_MPTR")])
    ?_ (literal (by decide +kernel))
  refine cond (xs := [gasComment n,staticLine n p k,checkLine]) (e := yvar "success")
    (Syntax.literal (by decide +kernel)) (skip (gasComment_ok _) (cons ?_ (literal (by decide +kernel))))
  have hg := Syntax.Limits.gas (n := n) (by omega)
  have hp' : p < 2^256 := by omega
  have hl' : k < 2^256 := by omega
  exact (((((decimal hg).pre "    success := staticcall(" (by decide +kernel)).join ", 0x0c, "
    (by decide +kernel) (hashed hp')).join ", "
    (by decide +kernel) (hashed hl')).post ", FINAL_COM_MPTR, 0x80)" (by decide +kernel)).line (by
    simp only [staticLine,String.toList_append,List.append_assoc]
    kernel_rfl) (by kernel_rfl)

theorem lastMsmPair (hp : p + g1Bytes < 2^256) (n : Nat) :
    Printed ["mcopy(" ++ hashHex p ++ ", F_COM_MPTR, " ++ hashHex g1Bytes ++ ")",
      "mstore(" ++ hashHex (p + g1Bytes) ++ ", x4_pow_" ++ toString n ++ ")"]
      (pcsMsmPair p (yvar "F_COM_MPTR") (yvar ("x4_pow_" ++ toString n))) := by
  refine same (msmPair (x := yvar "F_COM_MPTR") (y := yvar ("x4_pow_" ++ toString n)) hp
    (identifier (s := "F_COM_MPTR") (by decide)) (suffix "x4_pow_" (by decide +kernel) n)) ?_ ?_
  all_goals simp only [String.toList_append,List.append_assoc]; kernel_rfl

theorem result (h : Pcs.Planned m d z bs) (hw : Inputs m d w)
    (hs : Sync a b') (he : b'.1 + 1 = (finalMsmShape m d bs).terms) (tr : Bool) :
    Printed (Pcs.Render.result m d w bs tr bs.length a)
      (PcsCode.result m d w bs tr bs.length b') := by
  have hlen : bs.length ≤ 2000 := h.groups.size ▸ h.indexed.width
  obtain ⟨hn,hl⟩ := smallFinal h
  have hk : b'.1 ≤ 2^64 := by omega
  rcases a with ⟨n,ls⟩
  rcases b' with ⟨k,b⟩
  rcases hs with ⟨rfl,hp⟩
  simp only [Pcs.Render.result,PcsCode.result]
  refine Printed.append (Printed.append (Printed.append (Printed.append
    (Printed.append (head _) (x4_ok _ _)) (vLines_ok hlen)) hp)
    (lastMsmPair (addrFits hw.base hk) _)) (invokeFinal hn hw.base hl)

theorem final (h : Pcs.Planned m d z bs) (hw : Inputs m d w)
    (hr : ∀ es ∈ bs, Bases es) (tr : Bool) :
    Printed (Pcs.Render.final m d w bs tr) (PcsCode.final m d w bs tr) :=
  result h hw (materialize h hw hr) (PcsCode.total ..) tr

#assert_axioms final [propext, Classical.choice, Quot.sound] native []

end PcsText

end Midfall.CheckedGenerator.Coverage.Flow
