import Midfall.Compiler.Optimized.Frame

/-! Compare every selector, the main accumulator and its canonical
negation against the native grouped fold. Powers of y are computed
by the actual schedule. The proof also covers y = 0. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Direct (Build Layout Gates Write heap word prime_internal)
open Direct.Structured (Bindings Output Supported Setup Changes modified one_change
  extend extend_eval start covered equivalent equivalent_sound rows Delivered Matches)
open Vm.Execution (nativeRows specialize horner)

variable {b : Build} {B : Bindings} {O : Output} {y : FrR} {m : Memory}
  {fuel : Nat} {body : Block} {s t : EvmState} {ws : Cells}
  {c : ExternalCalls} {gas : ExternalGas}
  {outer : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}


open Direct.Structured (folded)
open Vm.Execution (horner_eval specialize_rows)

theorem slot_correct (h : Effects m s t ws) {p : Nat} {v : Term}
    (hc : checkedSlot ws p v = true) : heap t p = frWord (v.eval m) := by
  unfold checkedSlot at hc
  split at hc
  · rename_i u hu
    rw [← equivalent_sound hc m]
    exact h.written hu
  · contradiction

theorem rows_extended (m : Memory) (y : FrR) (h : covers b B O = true) :
    specialize (extend m y y) (nativeRows B.input b.gs O) = (rows b.gs B O m).toList := by
  have hs : specialize (extend m y y) (nativeRows B.input b.gs O) =
      specialize m (nativeRows B.input b.gs O) := by
    apply List.map_congr_left
    intro x hx
    rw [extend_eval m y y _ (List.all_eq_true.mp h x hx)]
  rw [hs,specialize_rows]
  rfl

theorem horner_correct (m : Memory) (y : FrR) (h : covers b B O = true) (i : Fold.Bucket) :
    (horner i start (nativeRows B.input b.gs O)).eval (extend m y y) =
      folded (rows b.gs B O m) y i := by
  rw [horner_eval,rows_extended m y h]
  rfl

theorem delivered (h : Effects (extend m y y) ((primeWrite b).apply s) t ws)
    (frame : Changes (modified b) s t)
    (hc : covers b B O = true) (ha : matchesAt b B O ws = true) :
    Delivered b s t y (rows b.gs B O m) := by
  obtain ⟨hm,hb⟩ := Bool.and_eq_true_iff.mp ha
  refine ⟨?_,?_,frame⟩
  · rw [slot_correct h hm,Term.eval,horner_correct m y hc]
  · intro i hi
    rw [slot_correct h (List.all_eq_true.mp hb i hi),horner_correct m y hc]

theorem verify_sound (ok : verify fuel b B O body = true) (h : Setup b B m y s)
    (outer : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas)) :
    ∃ t, ExecStmts (Dialect c gas) outer V s (program b body) V t .normal ∧
      Delivered b s t y (rows b.gs B O m) ∧ Setup b B m y t := by
  obtain ⟨_,cert⟩ := verify_iff.mp ok
  obtain ⟨t,he,hf,hw⟩ := simulate_sound h cert.supported cert.executes cert.writes outer V
  exact ⟨t,he,delivered hw hf cert.covered cert.agrees,h.preserved cert.supported hf⟩

#assert_axioms horner_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms delivered [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

