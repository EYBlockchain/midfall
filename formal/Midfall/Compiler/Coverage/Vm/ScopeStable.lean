import Midfall.Compiler.Coverage.Vm.ScopeFixed

/-! The outer scope is unchanged by nested declarations, standalone calls and nested blocks. -/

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

structure Stable (d : Nat) (γ : Ctx) (code : Body) : Prop where
  ok : Checked d γ code
  unchanged : γ.afterAll code = γ

theorem Stable.nil : Stable d γ [] := ⟨rfl,rfl⟩

theorem Stable.one (hs : Step d γ s) (he : γ.after s = γ) :
    Stable d γ [s] := ⟨Checked.one hs,he⟩

theorem Stable.append (h : Stable d γ pre) (k : Stable d γ tail) :
    Stable d γ (pre ++ tail) := by
  refine ⟨Checked.append h.ok ?_,?_⟩
  · rw [h.unchanged]; exact k.ok
  · simp only [Ctx.afterAll,List.foldl_append]
    change (γ.afterAll pre).afterAll tail = _
    rw [h.unchanged,k.unchanged]

theorem Stable.followed (h : Stable d γ pre) (k : Checked d γ tail) :
    Checked d γ (pre ++ tail) := by
  apply Checked.append h.ok
  rw [h.unchanged]
  exact k

#assert_axioms Stable.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stable.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stable.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stable.followed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
