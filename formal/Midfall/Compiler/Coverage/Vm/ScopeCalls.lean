import Midfall.Compiler.Coverage.Vm.ScopeSetup

/-! Calls to all gates and the argument suffix use the exact hoisted names. Only compact gates read the initialized cursor. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Tuned.Lexical
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope (Ctx Names S Prototypes Signature prototypes expressionAllowance)
open Backend
open Syntax.Typing
open Source (Body)
open Direct (Build Layout Write num)
open Optimized.Emit (Stats Generated identityName letOne assign plus mul load put add modulusAt
    eachWord zeroWords powerHelper sumHelper argumentDecl clear powers finish)
open Syntax.Access (OptimizerInput)

variable {db : Build} {k : Bool} {st : Stats} {g : Generated} {es : List Scope.E}
  {l : Vm.Plan} {D : Direct.Structured.Bindings} {O : Direct.Structured.Output}
  {fs pre tail code : Body} {s : S} {γ δ : Ctx} {φ : Prototypes} {op : YulSemantics.EVM.Op}
  {p q r n i j d m : Nat} {e x y z : Scope.E} {w u : String} {ps rs vs xs ys : Names}
  {rows : Direct.Gates} {row : Direct.Identity FrR} {label : Option Nat}

def invoke (k : Bool) (i : Nat) : S :=
  .exprStmt (.call (identityName i) (if k then [.var "qc_base"] else []))

theorem invoke_scope (k : Bool) (st : Stats) (hi : i < n) :
    Step 62 (initialized n k st) (invoke k i) := by
  refine Step.call (gate_name _) ?_ ?_
  · cases k <;> exact resolve_gate _ st hi
  · cases k
    · simp
    · exact List.forall_mem_singleton.mpr rfl

theorem calls_sig (db : Build) (k : Bool) : prototypes (calls db k) = [] := by
  unfold calls
  generalize List.range db.gs.length = js
  induction js with
  | nil => rfl
  | cons j js ih => exact ih

theorem invoke_all (n : Nat) (k : Bool) (st : Stats) {js : List Nat}
    (hj : ∀ i ∈ js, i < n) :
    Stable 62 (initialized n k st) (js.map (invoke k)) := by
  induction js with
  | nil => exact Stable.nil
  | cons j js ih =>
    rw [List.forall_mem_cons] at hj
    exact (Stable.one (invoke_scope k st hj.1) rfl).append (ih hj.2)

theorem calls_scope (db : Build) (k : Bool) (st : Stats) :
    Stable 62 (initialized db.gs.length k st) (calls db k) :=
  invoke_all _ k st (js := List.range db.gs.length) (fun _ hx => List.mem_range.mp hx)

theorem argument_call (n : Nat) (k : Bool) (st : Stats) :
    Step 62 (initialized n k st) (.exprStmt (.call "qo_arguments" [])) :=
  Step.call (by decide +kernel) (resolve_args n k st) (by simp)

theorem finish_scope (ha : OptimizerInput db fs) (k : Bool) (st : Stats) :
    Step 62 (initialized db.gs.length k st) (finish db) := by
  have hd := ha.output.2
  have hs := ha.addresses.main.2
  refine Step.block (by decide) rfl
    (Checked.cons (Step.modulus ?_ ha.addresses.prime) (Checked.one
      (Step.store (typed_num _ _ (by omega) (by decide)) ?_)))
  · exact fresh (n := db.gs.length) (k := k) (st := st) (vs := if k then ["qc_base"] else [])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by cases k <;> decide +kernel)
  · exact modular rfl List.mem_cons_self rfl
      (typed_two rfl rfl (load_val (by omega) (by decide))) (by decide)

#assert_axioms invoke_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms invoke_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms argument_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
