import Midfall.Compiler.Coverage.Vm.ScopeSetup

/-! The compact initializer declares exactly one outer cursor. Its loop tests the exclusive end of the power table. -/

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

theorem compact_scope (hg : Script.Geometry l db D O fs) (st : Stats) :
    Checked 62 (atlas db.gs.length true st) (CompactDirect.setup db) := by
  have hp := hg.power_hi (Nat.zero_le _)
  have he := hg.power_hi le_rfl
  have hy := hg.bounds.y.2
  refine Checked.cons (clear_call hg.bounds true st) (Checked.cons (state_store hg.bounds)
    (Checked.cons (Step.declare ?_ (typed_num _ _ hp (by decide)))
      (Checked.one (Step.block (by decide) rfl
        (Checked.cons (Step.modulus ?_ hg.bounds.addresses.prime)
          (Checked.cons (Step.declare ?_ (load_val (by omega) (by decide)))
            (Checked.cons (Step.declare ?_ rfl) (Checked.one
              (Step.loop (by decide) rfl rfl rfl rfl ?_ rfl rfl)))))))))
  · exact fresh (n := db.gs.length) (k := true) (st := st) (vs := [])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := db.gs.length) (k := true) (st := st) (vs := ["qc_base"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := db.gs.length) (k := true) (st := st) (vs := ["qo_r","qc_base"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := db.gs.length) (k := true) (st := st) (vs := ["qo_y","qo_r","qc_base"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact typed_two rfl rfl (typed_num _ _ he (by decide))

theorem setup_scope (hg : Script.Geometry l db D O fs) (k : Bool) (st : Stats) :
    Checked 62 (atlas db.gs.length k st) (setup db k) := by
  cases k
  · exact Checked.cons (clear_call hg.bounds false st) (Checked.cons
      (state_store hg.bounds) (Checked.one (powers_scope hg st)))
  · exact compact_scope hg st

#assert_axioms compact_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
