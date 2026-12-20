import Midfall.Compiler.Coverage.Domain

/-! Executable inspection of the frozen input clauses. No generation, verifier
execution or setup oracle is invoked by this report. -/
set_option autoImplicit false

open Midfall Midfall.CheckedGenerator Midfall.CheckedGenerator.Coverage

private def inspect (file : String) : IO Bool := do
  let some q := DeciderRequest.decode (← IO.FS.readBinFile file)
    | throw (IO.userError s!"Unrecognized request {file}")
  let vk := q.key
  let cs := vk.cs
  let es := expressions cs
  IO.println s!"{file} {version} k={vk.domain.k} n={q.instances} acc={q.accOffset}"
  IO.println s!"{es.length} expressions, {(es.map weight).sum} nodes, max height {(es.map height).foldl max 0}"
  let mut passed := true
  for (test,ok) in [
      ("domain", domainOK vk),
      ("well formed",keyCheck vk),
      ("queries",queriesOK cs),
      ("expression language",decide (Nodes cs)),
      ("dimensions", (blindCount cs).any (dimensionsOK cs vk.csDegree q.instances)),
      ("accumulator", decide (Suffix q)),
      ("inline QVM",recognize .qvm q),
      ("external QVM",recognize (.external (1,1)) q),
      ("literal Direct",recognize .direct q),
      ("optimized Direct",recognize (.optimized {}) q),
      ("compact Direct",recognize (.optimized {compact := true}) q)] do
    IO.println s!"  {test} {ok}"
    passed := passed && ok
  IO.println "Setup equations and any G2 representation require separate evidence."
  return passed

def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "Pass one or more decider requests")
  let results ← args.mapM inspect
  unless results.all id do throw (IO.userError "An input clause was not satisfied")
