/- Trial 5. The loop of `proofs/src/plonk/verifier.rs:408-412`, which inserts a 1 for every simple
   selector, on two small inputs. In the second one the 1 goes behind the last element. Rust appends
   it and gives [5, 1]; the translated loop FAILS, because Aeneas's model of `Vec::insert` refuses an
   index that equals the length (aeneas issue 1288). The `none` below is that failure. -/
import Proto.Rel
open Aeneas Aeneas.Std Result ControlFlow
open Extracted
namespace Proto
open Midfall Midfall.Halo2
instance : Fact (Nat.Prime 17) := ⟨by decide⟩
/-- Two columns, `simple` says which is a simple selector; `ev` are the evaluations that were read. -/
def run (simple : List Bool) (ev : List (Fr 17)) (h : simple.length ≤ Usize.max) (h' : ev.length ≤ Usize.max) :
    Option (List (Fr 17)) :=
  match (extract.insert_ones (frField 17) (Slice.from simple h) ⟨Slice.from ev h'⟩).match with
  | .ok v => some v.val
  | _ => none
/-- info: some [1, 5] -/
#guard_msgs in
#eval run [true, false] [5] (by scalar_tac) (by scalar_tac)
/-- info: none -/
#guard_msgs in
#eval run [false, true] [5] (by scalar_tac) (by scalar_tac)
end Proto
