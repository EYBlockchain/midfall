import Midfall.Compiler.Coverage.Vm.ScopeIdentities

/-! Selector initialization and the ordinary Direct power loop preserve the declarations visible to the subsequent calls. -/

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

def initialized (n : Nat) (k : Bool) (st : Stats) : Ctx :=
  {atlas n k st with vars := if k then ["qc_base"] else []}

theorem setup_after (db : Build) (k : Bool) (st : Stats) :
    (atlas db.gs.length k st).afterAll (setup db k) = initialized db.gs.length k st := by
  cases k <;> rfl

theorem setup_sig (db : Build) (k : Bool) : prototypes (setup db k) = [] := by
  cases k <;> rfl

theorem clear_call (ha : OptimizerInput db fs) (k : Bool) (st : Stats) :
    Step 62 (atlas db.gs.length k st)
      (Optimized.Emit.clear db.layout.selector db.layout.columns.length) := by
  have hs := ha.addresses.valid.2.1
  have hm := ha.addresses.main.2
  have hc := ha.selectors
  refine Step.call (by decide +kernel) (resolve_clear _ k st) ?_
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  exact ⟨typed_num _ _ (by omega) (by decide),typed_num _ _ (by omega) (by decide)⟩

theorem state_store (ha : OptimizerInput db fs) :
    Step d γ (Optimized.Emit.put (num db.layout.state) (num 0)) := by
  have hm := ha.addresses.main.2
  exact Step.store (typed_num _ _ (by omega) (by decide)) rfl

theorem powers_scope (hg : Script.Geometry l db D O fs) (st : Stats) :
    Step 62 (atlas db.gs.length false st) (powers db) := by
  have hp := hg.power_hi (Nat.zero_le _)
  have hc := hg.bounds.powers
  have hy := hg.bounds.y.2
  refine Step.block (by decide) rfl
    (Checked.cons (Step.modulus ?_ hg.bounds.addresses.prime)
      (Checked.cons (Step.declare ?_ (load_val (by omega) (by decide)))
        (Checked.cons (Step.declare ?_ rfl) (Checked.one
          (Step.loop (by decide) rfl rfl rfl (Checked.one (Step.declare ?_ rfl))
            ?_ rfl (Checked.cons (Step.store ?_ rfl) rfl))))))
  · exact fresh (n := db.gs.length) (k := false) (st := st) (vs := [])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := db.gs.length) (k := false) (st := st) (vs := ["qo_r"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := db.gs.length) (k := false) (st := st) (vs := ["qo_y","qo_r"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact fresh (n := db.gs.length) (k := false) (st := st) (vs := ["qo_a","qo_y","qo_r"])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · exact typed_two rfl rfl (typed_num _ _ (by omega) (by decide))
  · exact typed_two rfl (typed_num _ _ hp (by decide)) rfl

#assert_axioms setup_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms setup_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms clear_call [propext, Classical.choice, Quot.sound] native []
#assert_axioms state_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms powers_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
