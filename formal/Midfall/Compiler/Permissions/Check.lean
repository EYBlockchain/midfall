import Midfall.Compiler.Permissions.Analysis
import Midfall.Compiler.Assembly

/-! Validate all three annotated blocks of the actual verifier file. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


open Source (Verifier)
open Solidity (front mainBlock)

/-- Temporary memory used by any of the three annotated blocks must
begin at or beyond this boundary. A lower initial free pointer is safe. -/
def boundary : Nat := 4096

def check (budget : Nat) (runtime src : Bytes) : Bool :=
  match Source.verifier src with
  | none => false
  | some v =>
    analyze none boundary budget [] v.smoke &&
    analyze none boundary budget [] (front v) &&
    analyze (some runtime.data.toList) boundary budget [("vk",.key)] (mainBlock v)

/-- The two blocks of the method have distinct scopes. Only the second
one may use the immutable. The constructor probe does not access the VK.
The key constructor has no memory-safe annotation. -/
structure Blocks (runtime : Bytes) (v : Verifier) : Prop where
  probe : ∀ {c g f s}, f ≤ boundary → Safe c g f [] s v.smoke
  first : ∀ {c g f s}, f ≤ boundary → Safe c g f [] s (front v)
  second : ∀ {c g f} {s : EvmState} {addr : U256}, f ≤ boundary →
    s.env.extCodeOf addr = runtime.data.toList → Safe c g f [("vk",addr)] s (mainBlock v)

def Checked (runtime src : Bytes) : Prop :=
  ∃ v, Source.verifier src = some v ∧ Blocks runtime v

variable {v : Verifier} {src runtime : Bytes} {budget : Nat}

theorem check_sound (ok : check budget runtime src = true) : Checked runtime src := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i v hv
    simp only [Bool.and_eq_true] at ok
    exact ⟨v,hv,fun lt => empty ok.1.1 lt _,fun lt => empty ok.1.2 lt _,
      fun lt hk => immutable ok.2 lt hk⟩

theorem Checked.parsed (h : Checked runtime src) (hv : Source.verifier src = some v) :
    Blocks runtime v := by
  obtain ⟨_,he,ok⟩ := h
  cases Option.some.inj (he.symm.trans hv)
  exact ok


#assert_axioms check_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Checked.parsed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
