import Midfall.Compiler.Coverage.Vm.ScopeGate

/-! All dynamically indexed identity declarations are in the scope table and type-check in the same outer context. -/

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

theorem numbers_sig (db : Build) (k : Bool) (i : Nat) (hl : es.length = rows.length) :
    prototypes (numbered db k rows es i) = (List.range' i rows.length).map (entry k) := by
  induction rows generalizing es i with
  | nil => rfl
  | cons row rows ih =>
    cases es with
    | nil => simp at hl
    | cons e es =>
      have hm := Nat.succ.inj hl
      rw [numbered_cons,List.length_cons,List.range'_succ,List.map_cons,← ih (i := i+1) hm]
      cases k <;> rfl

theorem definitions_sig (db : Build) (k : Bool) (hl : es.length = db.gs.length) :
    prototypes (definitions db k es) = (List.range db.gs.length).map (entry k) := by
  rw [List.range_eq_range']
  exact numbers_sig db k 0 hl

theorem numbers_legal (ha : Writes.Printed db.layout db.gs)
    (ht : db.layout.power db.layout.count < 2^256)
    (hr : ∀ r ∈ rows, r ∈ db.gs)
    (he : ∀ e ∈ es, Tuned.E db k st 32768 e)
    (hl : i + rows.length ≤ db.gs.length) :
    Stable 62 (atlas db.gs.length k st) (numbered db k rows es i) := by
  induction rows generalizing i es with
  | nil => exact Stable.nil
  | cons row rows ih =>
    cases es with
    | nil => exact Stable.nil
    | cons e es =>
      rw [numbered_cons]
      rw [List.length_cons] at hl
      rw [List.forall_mem_cons] at he hr
      have hb := ha.valid.2.2.2.2.2.2 _ hr.1
      have hs := gate_legal (i := i) ha ht he.1 hb (by omega)
      exact (Stable.one hs rfl).append (ih (i := i+1) hr.2 he.2 (by omega))

theorem numbers_scope (hg : Script.Geometry l db D O fs)
    (hr : ∀ r ∈ rows, r ∈ db.gs)
    (he : ∀ e ∈ es, Tuned.E db k st 32768 e)
    (hl : i + rows.length ≤ db.gs.length) :
    Stable 62 (atlas db.gs.length k st) (numbered db k rows es i) :=
  numbers_legal hg.bounds.addresses (hg.power_hi le_rfl) hr he hl

theorem definitions_scope (hg : Script.Geometry l db D O fs)
    (he : ∀ e ∈ es, Tuned.E db k st 32768 e) :
    Stable 62 (atlas db.gs.length k st) (definitions db k es) :=
  numbers_scope (rows := db.gs) (i := 0) hg (fun _ hx => hx) he (by omega)

theorem arguments_scope (h : OptimizerInput db fs) (k : Bool) (st : Stats) :
    Stable 62 (atlas db.gs.length k st) [argumentDecl db fs] := by
  rw [arguments_body h]
  obtain ⟨ws,rfl,hw⟩ := h.families
  refine Stable.one (Step.fn rfl (resolve_args _ k st) ?_ (by decide) ?_
    (Checked.cons (Step.modulus ?_ h.addresses.prime)
      (typed_writes _ _ _ (hw.mono (by decide))))) rfl
  · simp [Free,Local]
  · exact writes_prototypes ws
  · exact fresh (n := db.gs.length) (k := k) (st := st) (vs := [])
      rfl rfl rfl rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)

#assert_axioms numbers_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms definitions_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms numbers_legal [propext, Classical.choice, Quot.sound] native []
#assert_axioms numbers_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms definitions_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms arguments_scope [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
