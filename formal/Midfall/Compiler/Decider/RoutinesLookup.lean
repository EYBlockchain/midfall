import Midfall.Compiler.Decider.Network
import Midfall.Compiler.Permissions.Dialect

/-! Resolve concrete helper calls in the lexical environment of the parsed main body. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (FunEnv FDecl lookupFun hoist)
open YulSemantics.EVM
open Source (Body)
open Solidity (top Artifact Bundle viewOf)

variable {c : ExternalCalls} {gas : ExternalGas} {whole : Body}

namespace Routine

/-- A closed declaration carries only names and syntax. No callback or
gas sample is executed by the checker. -/
abbrev Template := FDecl (Dialect ExternalCalls.none ExternalGas.any)

def check (whole : Body) (name : String) (expected : Template) : Bool :=
  match lookupFun [hoist evm whole] name with
  | some (d,_) => d.params == expected.params && d.rets == expected.rets &&
      YulSemantics.SyntaxEq.stmtsBeq d.body expected.body
  | none => false

private theorem closed {name : String} {d : Template} (h : check whole name d = true) :
    lookupFun [hoist evm whole] name =
      some (⟨d.params,d.rets,d.body⟩,[hoist evm whole]) := by
  unfold check at h
  rw [lookupFun] at h ⊢
  cases e : (hoist evm whole).find? (fun p => p.1 = name) with
  | none =>
    simp [e,lookupFun] at h
  | some p =>
    simp only [e,Bool.and_eq_true,beq_iff_eq] at h
    rcases p with ⟨_,ps,rs,code⟩
    obtain ⟨⟨ha,hb⟩,hc⟩ := h
    have he := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hc
    change ps = _ at ha
    change rs = _ at hb
    change code = _ at he
    subst ps
    subst rs
    subst code
    rfl

/-- Lookup uses the same singleton hoist as the actual run. In
particular, a helper calling another helper sees this very environment. -/
theorem checked {name : String} {d : Template} (h : check whole name d = true) :
    lookupFun (top c gas whole) name =
      some (⟨d.params,d.rets,d.body⟩,top c gas whole) := by
  have found := Permissions.found (impl := (Dialect c gas).Builtin) (closed h)
  rw [Permissions.lift_block] at found
  exact found

end Routine

/-- Only the inline QVM path can need a non-local power helper. -/
def powerCheck (a : Artifact) (whole : Body) : Bool :=
  match a with
  | .qvm o => !Vm.Execution.usePow o || Vm.Execution.Pow.present whole
  | .direct _ _ => true

theorem power_ok {a : Artifact} (h : powerCheck a whole = true) :
    Power a (top c gas whole) := by
  cases a with
  | direct => trivial
  | qvm o =>
    intro enabled
    simp only [powerCheck,enabled,Bool.not_true,Bool.false_or] at h
    exact Vm.Execution.Pow.available_of_present (c := c) (gas := gas) [] h rfl

#assert_axioms Routine.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms power_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

