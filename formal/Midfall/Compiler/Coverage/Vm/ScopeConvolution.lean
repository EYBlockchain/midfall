import Midfall.Compiler.Coverage.Vm.ScopeFixed

/-! The nested convolution loops preserve the outer counter and local sum, without capturing any gate name. -/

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

theorem convolution_scope {L : Layout} (n : Nat) (st : Stats) (hp : Writes.Word L.prime) :
    Step 62 (atlas n true st) (CompactDirect.convolution L) := by
  refine Step.fn rfl (resolve_conv n st) ?_ (by decide) rfl
    (Checked.cons (Step.modulus ?_ hp) (Checked.one
      (Step.loop (by decide) rfl rfl rfl (Checked.one (Step.declare ?_ rfl)) rfl rfl
        (Checked.cons (Step.declare ?_ rfl)
          (Checked.cons (Step.declare ?_ rfl)
            (Checked.cons
              (Step.loop (by decide) rfl rfl rfl (Checked.one (Step.declare ?_ rfl)) rfl rfl
                (Checked.cons (Step.declare ?_ rfl) rfl))
              rfl))))))
  · exact fresh (n := n) (k := true) (st := st)
      (vs := [])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := true) (st := st)
      (vs := ["qc_coeffs","qc_xs","qc_ys","qc_n","qc_out"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := true) (st := st)
      (vs := ["qo_r","qc_coeffs","qc_xs","qc_ys","qc_n","qc_out"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := true) (st := st)
      (vs := ["qc_i","qo_r","qc_coeffs","qc_xs","qc_ys","qc_n","qc_out"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := true) (st := st)
      (vs := ["qc_x","qc_i","qo_r","qc_coeffs","qc_xs","qc_ys","qc_n","qc_out"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := true) (st := st)
      (vs := ["qc_s","qc_x","qc_i","qo_r","qc_coeffs","qc_xs","qc_ys","qc_n","qc_out"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := n) (k := true) (st := st)
      (vs := ["qc_j","qc_s","qc_x","qc_i","qo_r","qc_coeffs","qc_xs","qc_ys","qc_n","qc_out"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

#assert_axioms convolution_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
