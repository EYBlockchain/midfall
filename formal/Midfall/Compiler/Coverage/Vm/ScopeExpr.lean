import Midfall.Compiler.Coverage.Vm.ScopeExpressions

/-! Every optimized expression fits the independent scope checker budget even after negation expansion. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Tuned.Lexical
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open YulSemantics.EVM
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

theorem expression (h : Tuned.E db k st n e)
    (ht : db.layout.power db.layout.count < 2^256)
    (hf : γ.functions = table m k st) (hr : "qo_r" ∈ γ.vars)
    (hw : k = true → "qc_temp" ∈ γ.vars) (hd : 2*n+3 ≤ d) :
    expr d [] γ 1 e = true := by
  induction h generalizing d with
  | lit hp => exact typed_num _ _ hp (by omega)
  | read hp _ => exact load_val (by have := hp.2; omega) (by omega)
  | plus _ _ ih jh | mul _ _ ih jh =>
    cases d with
    | zero => contradiction
    | succ d => exact modular rfl hr (ih (by omega)) (jh (by omega)) (by omega)
  | neg _ ih =>
    match d with
    | 0 | 1 => omega
    | d+2 =>
      exact modular rfl hr (typed_num _ _ (by decide) (by omega))
        (typed_two rfl (variable_ok hr (by omega)) (ih (by omega))) (by omega)
  | sub _ ih =>
    cases d with
    | zero => contradiction
    | succ d => exact typed_two rfl (variable_ok hr (by omega)) (ih (by omega))
  | power hs _ ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      refine call_ok (by decide +kernel) (by rw [hf]; exact resolve_pow m k hs) ?_
      exact List.forall_mem_singleton.mpr (ih (by omega))
  | dot hs hp hq _ hn _ _ => exact dot_ok hs hp hq hn hf ht hw (by omega)
  | conv hk hp hq hr _ hn _ _ =>
    subst k
    exact conv_ok hp hq hr hn hf ht (hw rfl) (by omega)
  | mono _ _ ih => exact ih (by omega)

theorem identity_expression (h : Tuned.E db k st 32768 e)
    (ht : db.layout.power db.layout.count < 2^256)
    (hf : γ.functions = table m k st) (hr : "qo_r" ∈ γ.vars)
    (hw : k = true → "qc_temp" ∈ γ.vars) :
    expr expressionAllowance [] γ 1 e = true :=
  expression h ht hf hr hw (by decide)

#assert_axioms expression [propext, Classical.choice, Quot.sound] native []
#assert_axioms identity_expression [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
