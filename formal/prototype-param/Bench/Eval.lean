import Proto.Code.Synth
open Proto.AC
/-- Lengths of the killed and added lists at the end of a synthetic check. -/
def sizes (k m : Nat) (join rd : Bool) : Nat × Nat :=
  match checkL (pC synL) none synS0 0 (synProg k m join rd) with
  | .ok R => match R.nx with | some S => (S.D.killed.length, S.D.added.length) | none => (0, 0)
  | .error _ => (0, 0)
#eval (sizes 18 10 true true, sizes 72 10 true true)
/-- Runs the check (compiled or interpreted, not the kernel). -/
def go (k : Nat) (j r : Bool) : IO Unit := do IO.println s!"{synExec k 10 j r} stmts: {synChk k 10 j r}"
#eval timeit "eval k=18" (go 18 true true)
#eval timeit "eval k=72" (go 72 true true)
#eval timeit "eval k=288" (go 288 true true)
#eval timeit "eval k=360" (go 360 true true)
