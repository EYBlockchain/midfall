import Midfall.Compiler.Coverage.Flow.Closing

/-! Factor the actual parser template into composable constant-size fragments and lookup rows. -/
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

open Source (Table)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)

variable {z : Site} {cs : Table} {x : String} {a b c d : Block}

def errorRaw (name : String) : Block := [yexpr (ycall "fail" [yvar name])]
def scalarGuard (e : Expr) := yif (yop .iszero [e]) (errorRaw "ERR_NON_CANONICAL_SCALAR")

def headRaw (n : Nat) : Block :=
  [ ylet "buf_len" (ycall "transcript_init" [])
  , common (yop .mload [yvar "VK_DIGEST_MPTR"])
  , yblock committed
  , yblock [ common (ylit n),ylet "instance_cptr" (yvar "INSTANCE_CPTR"),
      publish n,scalarGuard (yvar "success") ]
  , ylet "proof_cptr" (yvar "PROOF_CPTR") ]

def endRaw : Block :=
  [ yif (yop .iszero [yop .eq [yvar "proof_cptr",yvar "NUM_INSTANCE_CPTR"]])
      (errorRaw "ERR_BAD_CALLDATA_SHAPE")
  , scalarGuard (yvar "success") ]

def squeezeRaw (name : String) := yset "buf_len" (ycall "squeeze_to" [yvar "buf_len",yvar name])

def visitRaw (x name : String) (k : Nat) : Block :=
  [ ylet x (yvar name),g1WalkLoop x (k*128) ]

def optionalRaw (x name : String) (k : Nat) : Block := if k != 0 then visitRaw x name k else []

def rowRaw (row : WirePlan.Row) : Block :=
  [g1WalkLoop "lookup_helper_walk" row.helpers.byteLen] ++ g1WalkBody "lookup_z_walk"

def lookRaw (rs : List WirePlan.Row) (p : Nat) : Block :=
  if p != 0 then
    [ ylet "lookup_helper_walk" (yvar "LOOKUP_HELPER_COMMS_MPTR_BASE")
    , ylet "lookup_z_walk" (yvar "LOOKUP_Z_COMMS_MPTR_BASE") ] ++ (rs.map rowRaw).flatten
  else []

def evalRaw (spill : Bool) : Block :=
  [ ylet "eval" (yop .calldataload [yvar "proof_cptr"])
  , scalarGuard (in_range "eval") ] ++
  (if spill then [] else
    [ yexpr (yop .mstore [yvar "eval_buf", yvar "eval"])
    , yset "eval_buf" (yop .add [yvar "eval_buf", ylit 32]) ]) ++
  [ common (yvar "eval")
  , yset "proof_cptr" (yop .add [yvar "proof_cptr", ylit 32]) ]

def fieldRaw (k : Nat) : Block :=
  [ yblock [ylet "eval_buf" (yvar "REVERSED_EVALS_MPTR"),repeatAt (k*32) (evalRaw false)] ]

def cutRaw (k : Nat) : Block :=
  [ squeezeRaw "X3_MPTR"
  , yexpr (yop .mstore [yvar "X3_MPTR",yop .and [yop .mload [yvar "X3_MPTR"],ylit (2^128-1)]])
  , yexpr (yop .mstore [yvar "Q_EVAL_CPTR_MPTR",yvar "proof_cptr"])
  , repeatAt (k*32) (evalRaw true)
  , squeezeRaw "X4_MPTR" ]

namespace Site
variable (z : Site)

def beginRaw : Block :=
  visitRaw "advice_walk" "ADVICE_COMMS_MPTR_BASE" z.s.adv ++
    [squeezeRaw "THETA_MPTR"] ++
    optionalRaw "lookup_m_walk" "LOOKUP_M_COMMS_MPTR_BASE" z.s.chunks.length ++
    [squeezeRaw "BETA_MPTR",squeezeRaw "GAMMA_MPTR"] ++
    optionalRaw "perm_z_walk" "PERM_Z_COMMS_MPTR_BASE" z.s.sets ++
    lookRaw z.offsets.lookups (helpers z.s.chunks) ++
    [squeezeRaw "TRASH_CHALLENGE_MPTR"] ++
    optionalRaw "trashcan_walk" "TRASHCAN_COMMS_MPTR_BASE" z.s.trash ++
    [squeezeRaw "Y_MPTR"]

def secondRaw : Block :=
  visitRaw "quotient_walk" "QUOTIENT_LIMB_COMMS_MPTR_BASE" z.s.quotient ++
    [squeezeRaw "X_MPTR"] ++ fieldRaw z.s.evals.length

def lastRaw : Block :=
  [squeezeRaw "X1_MPTR",squeezeRaw "X2_MPTR"] ++ g1AbsorbCopy "F_COM_MPTR" ++
    cutRaw z.k ++ g1AbsorbCopy "PI_MPTR"

theorem raw_eq :
    z.raw = headRaw z.n ++ ((z.beginRaw ++ (z.secondRaw ++ z.lastRaw)) ++ endRaw) := by
  simp only [raw,emitTranscriptParserAt,beginRaw,secondRaw,lastRaw,List.append_assoc]
  kernel_rfl

end Site

#assert_axioms Site.raw_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
