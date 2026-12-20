import Midfall.Compiler.Coverage.Vm.ScopeHelpers

/-! Each indexed identity has the declared parameter arity. Its weighted contribution reads a valid bucket and a bounded power slot. -/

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

theorem gate_store (hp : Writes.Word p) (hq : Writes.Word q)
    (hr : "qo_r" ∈ γ.vars) (he : "qo_e" ∈ γ.vars) :
    Step d γ (Optimized.Emit.put (num p)
      (plus (load (num p)) (mul (load (num q)) (.var "qo_e")))) := by
  have ht : p < 2^256 := by have := hp.2; omega
  have hu : q < 2^256 := by have := hq.2; omega
  exact Step.store (typed_num _ _ ht (by decide)) (modular rfl hr
    (load_val ht (by decide))
    (modular rfl hr (load_val hu (by decide)) (variable_ok he (by decide)) (by decide))
      (by decide))

def params (k : Bool) : Names := (if k then ["qc_temp"] else []) ++ []

theorem gate_legal (ha : Writes.Printed db.layout db.gs)
    (ht : db.layout.power db.layout.count < 2^256)
    (he : Tuned.E db k st 32768 e)
    (hl : label ∈ db.layout.buckets) (hi : i < db.gs.length) :
    Step 62 (atlas db.gs.length k st) (gate db k label e i) := by
  have hn := ha.valid.2.2.2.2.1
  refine Step.fn rfl ?_ ?_ (by decide) rfl
    (Checked.cons (Step.modulus ?_ ha.prime) (Checked.cons (Step.declare ?_ ?_)
      (Checked.one (gate_store (ha.bucket hl) (ha.power (by omega)) ?_ ?_))))
  · cases k <;> exact resolve_gate _ st hi
  · exact fresh (n := db.gs.length) (k := k) (st := st) (vs := [])
      rfl rfl rfl rfl (by cases k <;> decide +kernel) (by cases k <;> decide +kernel)
      (by cases k <;> decide +kernel)
  · exact fresh (n := db.gs.length) (k := k) (st := st) (vs := params k)
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by cases k <;> decide +kernel)
  · exact fresh (n := db.gs.length) (k := k) (st := st) (vs := "qo_r"::params k)
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by cases k <;> decide +kernel)
  · exact identity_expression (m := db.gs.length) he ht rfl List.mem_cons_self
      (by rintro rfl; exact List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_self

theorem gate_scope (hg : Script.Geometry l db D O fs)
    (he : Tuned.E db k st 32768 e)
    (hl : label ∈ db.layout.buckets) (hi : i < db.gs.length) :
    Step 62 (atlas db.gs.length k st) (gate db k label e i) :=
  gate_legal hg.bounds.addresses (hg.power_hi le_rfl) he hl hi

#assert_axioms gate_legal [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
