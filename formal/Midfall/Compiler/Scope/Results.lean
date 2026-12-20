import Midfall.Compiler.Scope.Environment

/-! The dialect parameter is a type index on results and environments.
All runtime entries, machine state, halts and return values are unchanged. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Scope

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table Verifier Header)

open YulSemantics (Dialect FDecl FScope FunEnv VEnv EResult Code Res Step
  EvalExpr EvalArgs ExecStmt ExecStmts ExecLoop Outcome hoist lookupFun selectSwitch bindZeros restore)
open Midfall.Yul

variable {L R : Interpretation} {c : ExternalCalls} {gas : ExternalGas}
  {cs : Table} {γ : Ctx} {k : Nat} {e t : E} {s u : S} {a b : Body}

def moved (R : Interpretation) : Res (machine L c gas) → Res (machine R c gas)
  | .eres (.vals vs st) => .eres (.vals vs st)
  | .eres (.halt st) => .eres (.halt st)
  | .sres v st o => .sres v st o

theorem moved_back (r : Res (machine L c gas)) :
    moved L (moved R r) = r := by
  cases r with
  | eres e => cases e <;> rfl
  | sres => rfl

theorem zero_eq (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas) :
    (machine L c gas).zero = (machine R c gas).zero := L.zero.trans R.zero.symm

theorem zeros_eq (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas) (xs : Names) :
    bindZeros (machine L c gas) xs = bindZeros (machine R c gas) xs := by
  simp only [bindZeros,machine_zero]

theorem set_eq (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas)
    (v : VEnv (machine L c gas)) (x : String) (y : U256) :
    VEnv.set (D := machine L c gas) v x y = VEnv.set (D := machine R c gas) v x y := by
  induction v with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨a,b⟩ := p
    simp only [VEnv.set,ih]

theorem writes_eq (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas)
    (v : VEnv (machine L c gas)) (xs : Names) (ys : List U256) :
    VEnv.setMany (D := machine L c gas) v xs ys = VEnv.setMany (D := machine R c gas) v xs ys := by
  unfold VEnv.setMany
  simp only [set_eq L R c gas]

theorem return_eq (L R : Interpretation) (c : ExternalCalls) (gas : ExternalGas)
    (v : VEnv (machine L c gas)) (xs : Names) :
    xs.map (fun r => (VEnv.get (D := machine L c gas) v r).getD (machine L c gas).zero) =
    xs.map (fun r => (VEnv.get (D := machine R c gas) v r).getD (machine R c gas).zero) := by
  rw [zero_eq L R c gas]
  rfl

theorem test_true {v : U256} (h : v ≠ (machine L c gas).zero) :
    v ≠ (machine R c gas).zero := (zero_eq L R c gas) ▸ h

theorem test_false {v : U256} (h : v = (machine L c gas).zero) :
    v = (machine R c gas).zero := h.trans (zero_eq L R c gas)

#assert_axioms moved_back [propext, Quot.sound] native []
#assert_axioms zeros_eq [propext, Quot.sound] native []
#assert_axioms set_eq [propext, Quot.sound] native []
#assert_axioms writes_eq [propext, Quot.sound] native []
#assert_axioms return_eq [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Scope

