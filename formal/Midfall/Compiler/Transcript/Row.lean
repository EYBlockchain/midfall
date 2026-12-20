import Midfall.Compiler.Transcript.Safety

/-! Attach the native payload to an address descriptor. The two projections
are the calldata transcript event and the static plan slot. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

open Midfall.Generator.PlanNew (pn)
open NativeSchedule (permCount evalCount)

variable {G : Type} {codec : G1Codec G} {vk : VerifyingKey FrR G} {l : Vm.Plan}
  {x : SnapXcript r G} {s : EvmState} {cd : Bytes} {t u v : Transcript}
  {p q tm n dst : Nat} {mem : Ram}

def bytes (mem : Ram) (p n : Nat) : Bytes :=
  ByteArray.mk (readBytes mem p n).toArray

inductive Row (G : Type) where
  | point (dst : Nat) (Q : G)
  | eval (dst : Nat) (z : FrR)
  | qeval (pos : Nat) (z : FrR)
  | challenge (dst : Nat) (z : FrR)
  | cut (dst slot pos : Nat) (z : FrR)

def Row.slot : Row G → Slot
  | .point dst _ => .point dst
  | .eval dst _ => .eval dst
  | .qeval pos _ => .qeval pos
  | .challenge dst _ => .challenge dst
  | .cut dst slot pos _ => .cut dst slot pos

def Row.event : Row G → Event G
  | .point _ Q => .point Q
  | .eval _ z | .qeval _ z => .scalar z
  | .challenge _ z | .cut _ _ _ z => .squeeze z

def Row.Holds (codec : G1Codec G) (cd : Bytes) (mem : Ram) : Row G → Prop
  | .point dst Q => bytes mem dst 128 = codec.toEip Q
  | .eval dst z | .challenge dst z => loadWord mem dst = frWord z
  | .qeval pos z => cdWord cd pos = frWord z
  | .cut dst slot pos z =>
    loadWord mem dst = frWord (truncate 255 z) ∧ loadWord mem slot = word pos

def Saved (codec : G1Codec G) (cd : Bytes) (mem : Ram) (rs : List (Row G)) : Prop :=
  ∀ a ∈ rs, a.Holds codec cd mem

theorem saved_append {rs ss : List (Row G)} :
    Saved codec cd mem (rs ++ ss) ↔ Saved codec cd mem rs ∧ Saved codec cd mem ss :=
  List.forall_mem_append

theorem saved_cons {a : Row G} {rs : List (Row G)} :
    Saved codec cd mem (a::rs) ↔ a.Holds codec cd mem ∧ Saved codec cd mem rs :=
  List.forall_mem_cons

#assert_axioms saved_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms saved_cons [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
