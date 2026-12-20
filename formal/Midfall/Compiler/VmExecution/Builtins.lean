import Midfall.Compiler.VmExecution.Memory

/-!
Each successful symbolic operation commits to one particular EVM built-in
and its exact arity. A discarded result or a store is handled at statement
level. No external calls or state-dependent instructions are abstracted.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

abbrev Opcode := YulSemantics.EVM.Op

def unary (fields : Cells) (fixed : Constants) (ws : Cells) (op : Opcode) (x : Value) :
    Option Value := do
  let w ← x.concrete
  if op = .mload then read fields fixed ws w.toNat
  else if op = .iszero then some (.lit (b2w (w = 0)))
  else none

inductive Arithmetic where
  | add | sub | mul | lt | gt | eq | and | or | xor | byte | shl | shr

def arithmetic : Opcode → Option Arithmetic
  | .add => some .add
  | .sub => some .sub
  | .mul => some .mul
  | .lt => some .lt
  | .gt => some .gt
  | .eq => some .eq
  | .and => some .and
  | .or => some .or
  | .xor => some .xor
  | .byte => some .byte
  | .shl => some .shl
  | .shr => some .shr
  | _ => none

def Arithmetic.encode : Arithmetic → Opcode
  | .add => .add
  | .sub => .sub
  | .mul => .mul
  | .lt => .lt
  | .gt => .gt
  | .eq => .eq
  | .and => .and
  | .or => .or
  | .xor => .xor
  | .byte => .byte
  | .shl => .shl
  | .shr => .shr

def Arithmetic.word (a b : U256) : Arithmetic → U256
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .lt => b2w (a.ult b)
  | .gt => b2w (b.ult a)
  | .eq => b2w (a=b)
  | .and => a &&& b
  | .or => a ||| b
  | .xor => a ^^^ b
  | .byte => if 32 ≤ a.toNat then 0 else (b >>> (248 - 8 * a.toNat)) &&& 0xff
  | .shl => b <<< a.toNat
  | .shr => b >>> a.toNat

def binaryWords (op : Opcode) (a b : U256) : Option Value := do
  let k ← arithmetic op
  if op = k.encode then some (.lit (k.word a b)) else none

def binary (op : Opcode) (x y : Value) : Option Value := do
  let a ← x.concrete
  match y with
  | .lit b => binaryWords op a b
  | .field u => if op = .sub ∧ a = modulus then some (.minus u) else none
  | .minus u => if op = .sub ∧ a = modulus then some (.field u) else none

def ternary (op : Opcode) (x y z : Value) : Option Value :=
  if z.concrete = some modulus then
    if op = .addmod then some (.field (plus x.reduce y.reduce))
    else if op = .mulmod then some (.field (times x.reduce y.reduce))
    else none
  else none

def builtin (fields : Cells) (fixed : Constants) (ws : Cells) (op : Opcode) :
    List Value → Option Value
  | [x] => unary fields fixed ws op x
  | [x,y] => binary op x y
  | [x,y,z] => ternary op x y z
  | _ => none

variable {c : ExternalCalls} {gas : ExternalGas} {m : Memory} {s t : EvmState}
  {fields ws : Cells} {fixed : Constants} {op : Opcode} {x y z v : Value}

theorem unary_sound (ready : Ready m s fields fixed) (h : Effects m s t ws)
    (h' : unary fields fixed ws op x = some v) :
    ∃ t', (Dialect c gas).Builtin op [x.eval m] t (.ok [v.eval m] t') ∧ Effects m s t' ws := by
  unfold unary at h'
  obtain ⟨w, hw, hr⟩ := Option.bind_eq_some_iff.mp h'
  clear h'
  rw [Value.concrete_eval hw]
  split at hr
  · subst op
    rw [← read_sound ready h hr]
    exact ⟨_, rfl, h.touch w.toNat⟩
  · split at hr
    · subst op
      cases hr
      exact ⟨_, rfl, h⟩
    · contradiction

theorem binaryWords_sound {a b : U256} (hr : binaryWords op a b = some v) :
    (Dialect c gas).Builtin op [a,b] t (.ok [v.eval m] t) := by
  unfold binaryWords at hr
  obtain ⟨k, _, h⟩ := Option.bind_eq_some_iff.mp hr
  split at h
  · subst op
    cases h
    cases k <;> rfl
  · contradiction

theorem binary_sound (h' : binary op x y = some v) :
    (Dialect c gas).Builtin op [x.eval m,y.eval m] t (.ok [v.eval m] t) := by
  unfold binary at h'
  obtain ⟨a, ha, hr⟩ := Option.bind_eq_some_iff.mp h'
  clear h'
  rw [Value.concrete_eval ha]
  split at hr
  · exact binaryWords_sound hr
  · split at hr
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      cases hr
      rfl
    · contradiction
  · split at hr
    · rename_i h
      obtain ⟨rfl, rfl⟩ := h
      cases hr
      rename_i u
      have eq : modulus - (modulus - frWord (u.eval m)) = frWord (u.eval m) := by simp
      rw [show (Value.field u).eval m = modulus - (modulus - frWord (u.eval m)) from eq.symm]
      rfl
    · contradiction

theorem ternary_sound (hr : ternary op x y z = some v) :
    (Dialect c gas).Builtin op [x.eval m,y.eval m,z.eval m] t (.ok [v.eval m] t) := by
  unfold ternary at hr
  split at hr
  · rename_i hz
    rw [Value.concrete_eval hz]
    split at hr
    · subst op
      cases hr
      rw [Value.eval, plus_word]
      rfl
    · split at hr
      · subst op
        cases hr
        rw [Value.eval, times_word]
        rfl
      · contradiction
  · contradiction

theorem builtin_sound {args : List Value} (ready : Ready m s fields fixed)
    (h : Effects m s t ws) (hr : builtin fields fixed ws op args = some v) :
    ∃ t', (Dialect c gas).Builtin op (args.map (Value.eval m)) t (.ok [v.eval m] t') ∧
      Effects m s t' ws := by
  unfold builtin at hr
  split at hr
  · exact unary_sound ready h hr
  · exact ⟨_, binary_sound hr, h⟩
  · exact ⟨_, ternary_sound hr, h⟩
  · contradiction

#assert_axioms builtin_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
