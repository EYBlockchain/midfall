import Midfall.Compiler.Transcript.Inputs
import Midfall.Compiler.Opening.Expressions

/-! A linear account of the parser's observable memory operations.
Scalar checks carry the exact calldata offsets they cover. Keccak reads
the current bytes, including the previous full digest. -/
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

abbrev Ram := Nat → UInt8

inductive Atom where
  | lit (w : U256)
  | input (p : Nat)
  | flag (ps : List Nat)
  deriving DecidableEq, Repr

def Atom.value (cd : Bytes) : Atom → U256
  | .lit w => w
  | .input p => cdWord cd p
  | .flag ps => if FieldWords cd ps then 1 else 0

/-- Memory-derived values may occur in a store or a helper argument,
but must never be kept as symbolic bindings across writes. -/
inductive Val where
  | atom (a : Atom)
  | read (p : Nat)
  | masked (p : Nat)
  deriving DecidableEq, Repr

def Val.value (cd : Bytes) (mem : Ram) : Val → U256
  | .atom a => a.value cd
  | .read p => loadWord mem p
  | .masked p => loadWord mem p &&& Opening.mask

inductive Effect where
  | store (dst : Nat) (v : Val)
  | point (dst p : Nat)
  | copy (dst p : Nat)
  | squeeze (tm size dst : Nat)
  | check (ps : List Nat)
  deriving DecidableEq, Repr

def digest (mem : Ram) (tm size : Nat) :=
  keccak256 (ByteArray.mk (readBytes mem tm size).toArray)

def roll (mem : Ram) (tm size dst : Nat) : Ram :=
  let h := digest mem tm size
  storeWord (storeWord mem tm h) dst (h % word r)

def write (cd : Bytes) (mem : Ram) : Effect → Ram
  | .store dst v => storeWord mem dst (v.value cd mem)
  | .point dst p | .copy dst p => copyInto mem dst p 128 cd.data.toList
  | .squeeze tm size dst => roll mem tm size dst
  | .check _ => mem

def applyAll (cd : Bytes) (mem : Ram) (xs : List Effect) := xs.foldl (write cd) mem

def guards (xs : List Effect) : List Nat :=
  xs.flatMap fun e => match e with
    | .check ps => ps
    | _ => []

def points (xs : List Effect) : List Nat :=
  xs.filterMap fun e => match e with
    | .point _ p => some p
    | _ => none

def Valid (cd : Bytes) (xs : List Effect) : Prop := ∀ p ∈ points xs, g1WordsOk cd p = true

def Clean (cd : Bytes) (xs : List Effect) : Prop := FieldWords cd (guards xs)

variable {cd : Bytes} {xs ys : List Effect} {s t u : EvmState} {mem m : Ram}

theorem valid_append : Valid cd (xs ++ ys) ↔ Valid cd xs ∧ Valid cd ys := by
  unfold Valid points
  rw [List.filterMap_append]
  exact List.forall_mem_append

theorem clean_append : Clean cd (xs ++ ys) ↔ Clean cd xs ∧ Clean cd ys := by
  unfold Clean guards
  rw [List.flatMap_append]
  exact field_append

theorem apply_append : applyAll cd mem (xs ++ ys) = applyAll cd (applyAll cd mem xs) ys :=
  List.foldl_append

structure Env (cd : Bytes) (s : EvmState) : Prop where
  calldata : s.env.calldata = cd.data.toList
  hash : s.env.keccakOf = fun bs => keccak256 (ByteArray.mk bs.toArray)

def Same (s t : EvmState) (mem : Ram) : Prop :=
  t = {s with memory := mem, activeWords := t.activeWords}

theorem Same.refl (s : EvmState) : Same s s s.memory := rfl

theorem Same.touch (s : EvmState) (p n : Nat) : Same s (touchMemory s p n) s.memory := rfl

theorem Same.memory (h : Same s t mem) : t.memory = mem := by rw [h]

theorem Same.env (h : Same s t mem) : t.env = s.env := by rw [h]

theorem Same.trans (h : Same s t mem) (k : Same t u m) : Same s u m := by
  unfold Same at *
  rw [k, h]

theorem Env.next (e : Env cd s) (h : Same s t mem) : Env cd t :=
  ⟨h.env.symm ▸ e.calldata, h.env.symm ▸ e.hash⟩

#assert_axioms valid_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms clean_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms apply_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Same.trans [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
