import Midfall.Compiler.Coverage.Pcs.RotationMem
import Midfall.Compiler.Coverage.Pcs.Interpolation
import Midfall.Compiler.Coverage.SyntaxCommon
import Midfall.Compiler.Coverage.SyntaxPcs
import Midfall.Compiler.Coverage.SyntaxComment

/-! Disassemble the Yul interpolation loop at its generated binder and inversion boundaries. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E)
open Source (Body Toks)
open Scope.Grammar (body expression statement)
open GenAst GenAstPcs

namespace PcsCode

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

open Coverage.Syntax (Piece Fenced Comment Numeral projected pieceCheck enclosed)
open Coverage.Syntax.Pcs (Printed row rows)
open Backend.Lex (Chars)
open Backend
variable {s t u : String} {ts us : Toks} {b : Body} {xs ys : List String}
    {n i j k p : Nat} {z : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

def numbered (s : String) (j : Nat) := s ++ toString j

def rotRef (rs : List Int) (r : Int) :=
  numbered "rot_pt_" ((rs.findIdx? fun x => x == r).getD 0)

def rotLocal (p : Nat × Int) : S :=
  ylet (numbered "rot_pt_" p.1)
    (yop Op.mload [yop Op.add [yvar "ROT_POINTS_MPTR", ylit (p.1 * wordBytes)]])

def difference (rs : List Int) (p : Nat × Int) : S :=
  ylet (numbered "dx_" p.1) (subFrom (yvar "x3") (yvar (rotRef rs p.2)))

def factor (j : Nat) (pj pk : String) : S :=
  yset (numbered "lbasis_" j)
    (yop Op.mulmod [yvar (numbered "lbasis_" j), subFrom (yvar pj) (yvar pk), yvar "r"])

def basis (rs points : List Int) (p : Nat × Int) : Body :=
  [ylet (numbered "lbasis_" p.1) (ylit 1)] ++
  (Pcs.Render.others points p.1).map fun k => factor p.1 (rotRef rs p.2) (rotRef rs k)

def batch (m : Nat) := (List.range m).map (numbered "dx_") ++
  (List.range m).map (numbered "lbasis_")

def product (p : Nat × String) : S :=
  ylet (numbered "bp_" p.1)
    (yop Op.mulmod [yvar (numbered "bp_" (p.1 - 1)), yvar p.2, yvar "r"])

def prefixProducts (m : Nat) : Body :=
  [ylet "bp_0" (yvar ((batch m).getD 0 ""))] ++
  ((enumIdx (batch m)).drop 1).map product

def invName (m idx : Nat) :=
  if idx < m then numbered "dx_inv_" idx else numbered "lbasis_inv_" (idx-m)

def inverse (m i : Nat) : Body :=
  [ ylet (invName m i) (yop Op.mulmod [yvar "bq", yvar (numbered "bp_" (i - 1)), yvar "r"])
  , yset "bq" (yop Op.mulmod [yvar "bq", yvar ((batch m).getD i ""), yvar "r"]) ]

def denominator (j : Nat) :=
  yset "den_inv" (yop Op.mulmod [yvar "den_inv", yvar (numbered "dx_inv_" j), yvar "r"])

def proofEval (i : Nat) := yop Op.calldataload
  [yop Op.add [yvar "Q_EVAL_CPTR", ylit (i * wordBytes)]]

def term (k j : Nat) : Body :=
  let ev := yop Op.mload [yop Op.add [yvar "Q_EVAL_SET_MPTR", ylit ((k+j) * wordBytes)]]
  [ ylet (numbered "term_" j)
      (yop Op.mulmod [yop Op.mulmod [ev, yvar (numbered "dx_inv_" j), yvar "r"],
        yvar (numbered "lbasis_inv_" j), yvar "r"])
  , yset "eval" (subFrom (yvar "eval") (yvar (numbered "term_" j))) ]

def update := yset "f_eval" (yop Op.addmod
  [yop Op.mulmod [yvar "f_eval", yvar "x2", yvar "r"], yvar "eval", yvar "r"])

def single (i k : Nat) (name : String) : Body :=
  let ev := yop Op.mload [yop Op.add [yvar "Q_EVAL_SET_MPTR", ylit (k * wordBytes)]]
  [ ylet "dx0" (subFrom (yvar "x3") (yvar name))
  , ylet "dx0_inv" (ycall "scalar_inv" [yvar "dx0"])
  , ylet "eval" (yop Op.mulmod [subFrom (proofEval i) ev, yvar "dx0_inv", yvar "r"])
  , update ]

def horner (i k m : Nat) : Body :=
  let n := (batch m).length
  prefixProducts m ++ [ylet "bq" (ycall "scalar_inv" [yvar (numbered "bp_" (n - 1))])] ++
  ((List.range n).drop 1).reverse.flatMap (inverse m) ++ [ylet (invName m 0) (yvar "bq")] ++
  ([ylet "den_inv" (yvar (invName m 0))] ++ ((List.range m).drop 1).map denominator) ++
  [ylet "eval" (yop Op.mulmod [proofEval i, yvar "den_inv", yvar "r"])] ++
  (List.range m).flatMap (term k) ++ [update]

def interpolateSet (i : Nat) (points rs : List Int) (k : Nat) : Body :=
  if points.length == 1 then single i k (rotRef rs (points.getD 0 0))
  else (enumIdx points).map (difference rs) ++
    ((enumIdx points).map (basis rs points)).flatten ++ horner i k points.length

theorem set_eq (i : Nat) (points rs : List Int) (k : Nat) :
    pcsSetBlockAst i points rs k = interpolateSet i points rs k := by
  have h (j : Nat) (r : Int) : basis rs points (j,r) =
      [ylet ("lbasis_" ++ toString j) (ylit 1)] ++
      (enumIdx points).filterMap (fun (b,x) => if b == j then none else
        some (factor j (rotRef rs r) (rotRef rs x))) := by
    rw [basis,Pcs.Render.others,List.map_filterMap]
    congr 1
    apply List.filterMap_congr
    rintro ⟨b,x⟩ _
    dsimp only
    split <;> rfl
  have hs : basis rs points = fun (j,r) =>
      [ylet ("lbasis_" ++ toString j) (ylit 1)] ++
      (enumIdx points).filterMap (fun (b,x) => if b == j then none else
        some (factor j (rotRef rs r) (rotRef rs x))) := by
    funext p; exact h _ _
  simp only [pcsSetBlockAst,interpolateSet,hs,horner,List.append_assoc]
  rfl

#assert_axioms set_eq [propext, Classical.choice, Quot.sound] native []

end PcsCode

end Midfall.CheckedGenerator.Coverage.Flow
