import Midfall.Compiler.Transcript.Bindings

/-! Partially evaluate pointer arithmetic, keep scalar range checks symbolic,
and distinguish the mask of a saved challenge from an ordinary word. -/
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

def Val.literal : Val → Option U256
  | .atom (.lit w) => some w
  | _ => none

def Val.local? : Val → Option Atom
  | .atom a => some a
  | _ => none

def pair (op : Opcode) : Val → Val → Option Val
  | .atom (.lit a), .atom (.lit b) =>
    if op = .add then some (.atom (.lit (a + b)))
    else if op = .lt then some (.atom (.lit (b2w (a.ult b))))
    else if op = .eq then some (.atom (.lit (b2w (a = b))))
    else none
  | .atom (.input p), .atom (.lit b) =>
    if op = .lt ∧ b = word r then some (.atom (.flag [p])) else none
  | .atom (.flag ps), .atom (.flag qs) =>
    if op = .and then some (.atom (.flag (ps ++ qs))) else none
  | .read p, .atom (.lit b) =>
    if op = .and ∧ b = Opening.mask then some (.masked p) else none
  | _, _ => none

def operation (op : Opcode) : List Val → Option Val
  | [x] => do
    let a ← x.literal
    if op = .mload then some (.read a.toNat)
    else if op = .calldataload then some (.atom (.input a.toNat))
    else none
  | [x,y] => pair op x y
  | _ => none

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}

variable {v w z : Val} {k : U256} {op : Opcode}

theorem Val.literal_sound (h : v.literal = some k) : v.value cd mem = k := by
  unfold Val.literal at h
  split at h <;> cases h
  rfl

theorem Val.local_sound (h : v.local? = some a) : v.value cd mem = a.value cd := by
  unfold Val.local? at h
  split at h <;> cases h
  rfl

theorem scalar_flag (cd : Bytes) (p : Nat) :
    (Atom.flag [p]).value cd = b2w ((cdWord cd p).ult (word r)) := by
  simp [Atom.value, FieldWords, BitVec.ult, b2w, show (word r).toNat = r by decide]

theorem combine (cd : Bytes) (ps qs : List Nat) :
    (Atom.flag (ps ++ qs)).value cd =
    (Atom.flag ps).value cd &&& (Atom.flag qs).value cd := by
  simp only [Atom.value,field_append]
  split_ifs <;> first | rfl | tauto

theorem pair_sound (h : pair op v w = some z) :
    (Dialect c gas).Builtin op [v.value cd mem,w.value cd mem] s (.ok [z.value cd mem] s) := by
  unfold pair at h
  split at h
  · split at h
    · subst op; cases h; rfl
    split at h
    · subst op; cases h; rfl
    split at h
    · subst op; cases h; rfl
    contradiction
  · split at h
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      cases h
      rw [Val.value,Val.value,Val.value,Atom.value,Atom.value,scalar_flag]
      rfl
    contradiction
  · split at h
    · subst op
      cases h
      rw [Val.value,Val.value,Val.value,combine]
      rfl
    contradiction
  · split at h
    · rename_i he
      obtain ⟨rfl,rfl⟩ := he
      cases h
      rfl
    contradiction
  contradiction

theorem operation_sound {vs : List Val} (env : Env cd s) (h : operation op vs = some v) :
    ∃ t, (Dialect c gas).Builtin op (vs.map (Val.value cd s.memory)) s
      (.ok [v.value cd s.memory] t) ∧ Same s t s.memory := by
  unfold operation at h
  split at h
  · obtain ⟨a,ha,hr⟩ := Option.bind_eq_some_iff.mp h
    simp only [List.map_cons,List.map_nil,Val.literal_sound ha]
    split at hr
    · subst op; cases hr
      exact ⟨_,rfl,Same.touch _ _ _⟩
    split at hr
    · subst op; cases hr
      rw [Val.value,Atom.value, ← wordFrom_cdWord, ← env.calldata]
      exact ⟨s,rfl,.refl s⟩
    contradiction
  · exact ⟨s,pair_sound h,.refl s⟩
  contradiction

#assert_axioms scalar_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms combine [propext, Classical.choice, Quot.sound] native []
#assert_axioms pair_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms operation_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
