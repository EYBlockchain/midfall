import Midfall.Compiler.Callback

/-! Each post-gate identity is folded once, with the exact number of
remaining rows as the exponent. All such identities target the main
bucket. The typed lowering uses no transient memory. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Callback

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Write Layout addTo)
open Direct.Structured (asTree)

def weighted (l : Layout) : List Vm.Term → List Write
  | [] => []
  | x :: xs => addTo l none xs.length (asTree x) :: weighted l xs

theorem weighted_length (l : Layout) (ts : List Vm.Term) :
    (weighted l ts).length = ts.length := by
  induction ts with
  | nil => rfl
  | cons x xs ih => rw [weighted,List.length_cons,List.length_cons,ih]

#assert_axioms weighted_length [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Callback
