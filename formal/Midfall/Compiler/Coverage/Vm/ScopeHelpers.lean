import Midfall.Compiler.Coverage.Vm.ScopeConvolution
import Midfall.Compiler.Coverage.Vm.ScopeStable

/-! The emitted helper selection contributes exactly the signatures looked up by the typed gate expressions. -/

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

theorem helpers_scope (n : Nat) (k : Bool) (st : Stats) (hp : Writes.Word db.layout.prime) :
    Stable 62 (atlas n k st) (helpers db k st) := by
  refine Stable.append (Stable.append (Stable.append (Stable.one (clear_scope n k st) rfl)
    ?_) ?_) ?_
  · split
    · exact Stable.one (power_scope n k (by assumption) hp) rfl
    · exact Stable.nil
  · split
    · exact Stable.one (sum_scope n k (by assumption) hp) rfl
    · exact Stable.nil
  · cases k
    · exact Stable.nil
    · exact Stable.one (convolution_scope n st hp) rfl

theorem helpers_sig (db : Build) (k : Bool) (st : Stats) (ht : st.tables = 0) :
    prototypes (helpers db k st) = helperSigs k st := by
  unfold helpers helperSigs
  simp only [ht,Nat.lt_irrefl,ite_false]
  split_ifs <;> rfl

#assert_axioms helpers_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_sig [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
