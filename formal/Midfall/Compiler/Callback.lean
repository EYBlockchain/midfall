import Midfall.Compiler.DirectFamilies.Guard

/-!
Typed quotient callbacks for the certified fallback. The lists come directly
from the native permutation, lookup and trash terms, in native order. Each
line is a single canonical field store with decimal addresses. No helper
calls, extra locals, variable names from the key or scratch writes occur.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Callback

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold Midfall.Generator.PlanNew
open Direct (Write Tree)
open Direct.Structured (Bindings Output bindings asTree)

def horner (dst y : Nat) (t : Vm.Term) : Write :=
  ⟨dst, .plus (.times (.load dst) (.load y)) (asTree t)⟩

def lines (dst y : Nat) (ts : List Vm.Term) : List String :=
  (ts.map (horner dst y)).map Write.text

def blocks (l : Vm.Plan) (O : Output) : QuotientComputationBlocks :=
  let put := lines l.memory.quotientTmpMptr (pn l.memory.yMptr)
  { inlineComputations := []
    evalNumerComputations := []
    postVmComputations := [put O.trash.toList]
    nativePermutationComputation := put O.permutation.toList
    nativeLookupComputation := put O.lookup.toList
    nativeIdentityComputations := [] }

def qvm {G : Type} (vk : VerifyingKey FrR G) (δ : FrR) (l : Vm.Plan) :
    Except Fault QuotientComputationBlocks := do
  let some B := bindings vk δ l | throw (.panic "QVM evaluation bindings")
  let O ← Direct.Structured.compile vk B.input
  return blocks l O

theorem qvm_ok {G : Type} {vk : VerifyingKey FrR G} {δ : FrR} {l : Vm.Plan}
    {B : Bindings} {O : Output} (hb : bindings vk δ l = some B)
    (hc : Direct.Structured.compile vk B.input = .ok O) :
    qvm vk δ l = .ok (blocks l O) := by
  rw [qvm,hb]
  simp only [hc,bind,Except.bind]
  rfl

#assert_axioms qvm_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Callback
