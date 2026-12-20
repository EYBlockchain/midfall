import Midfall.Compiler.Coverage.Vm.ScopeSteps

/-! The zeroing, sum and fifth-power helper definitions close under the declared local bindings. -/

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

theorem clear_scope (n : Nat) (k : Bool) (st : Stats) :
    Step 62 (atlas n k st) zeroWords := by
  refine Step.fn rfl (resolve_clear n k st) ?_ (by decide) rfl (Checked.one ?_)
  · exact fresh (n := n) (k := k) (st := st) (vs := []) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine Step.loop (by decide) rfl rfl rfl (Checked.one (Step.declare ?_ rfl)) rfl rfl rfl
    exact fresh (n := n) (k := k) (st := st) (vs := ["qo_dst","qo_n"]) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem power_scope {L : Layout} (n : Nat) (k : Bool) (hs : 0 < st.powers)
    (hp : Writes.Word L.prime) : Step 62 (atlas n k st) (powerHelper L) := by
  refine Step.fn rfl (resolve_pow n k hs) ?_ (by decide) rfl
    (Checked.cons (Step.modulus ?_ hp) (Checked.cons (Step.declare ?_ rfl) rfl))
  · exact fresh (n := n) (k := k) (st := st) (vs := []) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := k) (st := st) (vs := ["qo_x","qo_out"]) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := k) (st := st) (vs := ["qo_r","qo_x","qo_out"]) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem sum_scope {L : Layout} (n : Nat) (k : Bool) (hs : 0 < st.dots)
    (hp : Writes.Word L.prime) : Step 62 (atlas n k st) (sumHelper L) := by
  refine Step.fn rfl (resolve_sum n k hs) ?_ (by decide) rfl
    (Checked.cons (Step.modulus ?_ hp) (Checked.one ?_))
  · exact fresh (n := n) (k := k) (st := st) (vs := []) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := k) (st := st)
      (vs := ["qo_coeffs","qo_vec","qo_n","qo_out"]) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · refine Step.loop (by decide) rfl rfl rfl (Checked.one (Step.declare ?_ rfl)) rfl rfl rfl
    exact fresh (n := n) (k := k) (st := st)
      (vs := ["qo_r","qo_coeffs","qo_vec","qo_n","qo_out"]) rfl rfl rfl rfl
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

#assert_axioms clear_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms sum_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
