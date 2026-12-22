/- Trial 6. A test, not a proof. The translated copy of `construct_intermediate_sets`
   (`rust/extract.rs`; the original is `proofs/src/poly/kzg/utils.rs:37-133`) is run against the
   port on one of the port's own examples and on 5,000 random lists of at most 8 queries, over the
   field with 17 elements, with 4 points and 5 commitments so that repetitions are frequent.
   That the copy equals the original is tested in Rust: `rust/compare/main.rs`. -/
import Proto.Rel
import Midfall.Reference.Exec.Kzg.Utils
open Aeneas Aeneas.Std Result ControlFlow
open Extracted
namespace Proto
open Midfall Midfall.Halo2
instance : Fact (Nat.Prime 17) := ⟨by decide⟩

abbrev Q := Nat × Nat × Nat   -- point, slot, evaluation
/-- A small pseudo-random generator: the same numbers in every run. -/
def lcg (s : Nat) : Nat := (s * 6364136223846793005 + 1442695040888963407) % 2 ^ 64
def gen (seed : Nat) : List Q := Id.run do
  let mut s := lcg (seed * 7919 + 13); let mut out := []
  let n := (s / 2 ^ 32) % 9
  for _ in [0:n] do
    s := lcg s; let a := (s / 2 ^ 32) % 4
    s := lcg s; let b := (s / 2 ^ 32) % 5
    s := lcg s; out := (a + 1, b, (s / 2 ^ 32) % 17) :: out
  return out

abbrev Out := Option (List (Nat × Nat × List Nat × List Nat) × List (List Nat))
/-- The port's answer: commitment, set, points and evaluations of each entry, and the sets. -/
def port (qs : List Q) : Out :=
  match constructIntermediateSets (F := Fr 17) (C := Nat) CommitmentReference.beq
      (qs.map fun (p, s, e) => { point := p, commitmentLabel := .noLabel, commitment := .onePiece (.anon s) s, eval := e }).toArray with
  | .error _ => none
  | .ok (cs, ps) => some (cs.toList.map (fun c =>
      (match c.commitment with | .onePiece _ v => v | _ => 999, c.setIndex, c.pointIndices.toList, c.evals.toList.map ZMod.val)),
      ps.toList.map fun s => s.toList.map ZMod.val)

def eqNat : core.cmp.PartialEq Nat Nat := { eq := fun a b => ok (a == b) }
/-- The translated copy's answer, in the same form. -/
def ext (qs : List Q) : Out :=
  let l := qs.map fun (p, s, e) => ({ point := (p : Fr 17), commitment := s, commitment_label := .NoLabel, eval := e } : extract.QueryX (Fr 17) Nat)
  if h : l.length ≤ Usize.max then
    match (extract.construct_intermediate_sets_x (frField 17) eqNat cloneD (Slice.from l h)).match with
    | .ok (.Ok (cs, ps)) => some (cs.val.map (fun c => (c.commitment, c.set_index.val, c.point_indices.val.map (·.val), c.evals.val.map ZMod.val)),
        ps.val.map fun s => s.val.map ZMod.val)
    | _ => none
  else none
#eval port [(1, 5, 2), (3, 5, 4), (1, 7, 6)]
#eval ext [(1, 5, 2), (3, 5, 4), (1, 7, 6)]
#eval show IO Unit from do
  let mut bad := 0; let mut acc := 0
  for i in [0:5000] do
    let q := gen i
    let a := port q; let b := ext q
    if a.isSome then acc := acc + 1
    if a != b then bad := bad + 1; if bad ≤ 2 then IO.println s!"{repr q}\n {repr a}\n {repr b}"
  IO.println s!"5000 inputs, {acc} grouped, {5000 - acc} refused, {bad} differences"
end Proto
