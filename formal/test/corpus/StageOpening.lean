import OpeningRuns

/-!
# StageOpening: the typed opening block against the Reference, on recorded circuits

## Purpose
Runs `openingChecks` (`OpeningRuns.lean`) for every circuit of `corpus/pin-outputs` that the planner
accepts: `openingT` against the Reference's `multiPrepare`, over the group of `ToyPairing`, for
Keccak and for hashes that give the challenges 0 or an opening point.

    .lake/build/bin/midfall-stages opening corpus/pin-outputs [circuit …]

It fails when a comparison is false or no circuit has a plan; a run that stops before the
opening (a hash that makes a challenge 0) is reported and is not a failure.

## Main definitions
* `main`: the program.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `ToyPairing`.

## References
docs/STAGES.md §6, group V6.
-/

open Midfall Midfall.Corpus Midfall.Reference in
/-- See the module docstring. -/
def Midfall.Corpus.StageOpening.main (args : List String) : IO UInt32 := do
  let root :: only := args | IO.eprintln "usage: StageOpening <corpus/pin-outputs> [circuit …]"; return 2
  let mut bad := 0
  let mut read := 0
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "generator_config.json").pathExists do continue
    unless only.isEmpty || only.contains d.fileName do continue
    let c ← try Case.read d.path catch e => pure (.error (toString e))
    match c with
    | .error e => IO.println s!"{d.fileName}: skipped, {e}"
    | .ok c =>
      match planOf c.input with
      | .error e => IO.println s!"{c.name}: no plan, {repr e}"
      | .ok p =>
        read := read + 1
        let F := Halo2.Features.of c.input.render
        let ms := msgsOf 1 (schedule c.input.vk F)
        IO.println s!"{c.name}: rotations {p.sets.map fun s => (s.rots, s.coms.length)}, limbs {
          p.protocol.limbs}, selectors {p.protocol.selectors}, cut {Midfall.Proofs.Algebra.Stages.cutT p}"
        for (n, H) in hashes p do
          for (n', ms) in [("", ms), (", identity points", identities ms)] do
            match openingChecks p H ms with
            | .error e => IO.println s!"  {n}{n'}: the run stops before: {e}"
            | .ok (wrong, o) =>
                IO.println s!"  {n}{n'}: {
                  if wrong.isEmpty then "QueriesMatch and sets hold" else s!"FALSE {wrong}"}; {repr o}"
                unless wrong.isEmpty do bad := bad + 1
  IO.println s!"{read} circuits, {bad} failures"
  return if bad == 0 && read > 0 then 0 else 1
