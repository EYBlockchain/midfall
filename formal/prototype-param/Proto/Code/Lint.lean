import Proto.Code.Excerpt

/-!
# Proto.Code.Lint: reads of memory no statement wrote (unproved lint)

## Purpose
G4 of round 4. The check accepts a read of a slot that is meaningful because nothing overwrote it
since the start (`DSet.all`): the contract relies on memory laid down before the excerpt (the
verifying key, the constants). This lint lists such reads, so a reviewer can confirm each one is
an intended input. It has no proof and no soundness claim; it is a report.

## Main definitions
* `Read`: a reported read (path of statement indices, region, word).
* `lintL`/`lint1`: the walk; `lint`: its report on a list.

## Main statements
* `lint_excerpt`: on the excerpt the only such read is `vk[0]`, at path `[1]` (by `decide`).

## Walk
The same static walk as the check: blocks in order, both sides of an `if` (a slot written on
either side counts as written afterwards: the lint under-reports rather than over-reports), loops
unrolled for their `n` iterations, helper bodies at each call site as annotated, `opaque` blocks
skipped (they read and write nothing the walk can see). Writes are tracked by slot name only
(`r[i]`), so a write to an overlapping region does not count as writing `r[i]`.

## Assumptions
None (no claims).

## References
Round-4 brief, G4.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- A reported read: where, and which slot. -/
structure Read where
  /-- Statement indices from the outermost list inwards (as `CErr.path`). -/
  path : List Nat
  /-- The region. -/
  region : RegionName
  /-- The word. -/
  index : Nat
  deriving DecidableEq, Repr

/-- The slots an expression reads. -/
def AExpr.reads : AExpr → List (RegionName × Nat)
  | .lit _ | .var _ => []
  | .load a r i => (r, i) :: a.reads
  | .cd a | .op1 _ a => a.reads
  | .op2 _ a b => a.reads ++ b.reads
  | .op3 _ a b c => a.reads ++ b.reads ++ c.reads

/-- Report the reads in `rs` of slots not in `W`, at path `p`. -/
def unwritten (p : List Nat) (W : List (RegionName × Nat)) (rs : List (RegionName × Nat)) : List Read :=
  (rs.filter fun s => !W.contains s).map fun s => ⟨p.reverse, s.1, s.2⟩

/-- `w` slots of region `r` from word `i`. -/
def slotsFrom (r : RegionName) (i w : Nat) : List (RegionName × Nat) := (List.range w).map (r, i + ·)

mutual
/-- The walk over one statement at (reversed) path `p` with written slots `W`: the reports and
    the written slots after it. -/
def lint1 (p : List Nat) (W : List (RegionName × Nat)) : ACode → List Read × List (RegionName × Nat)
  | .letE _ e | .assign _ e => (unwritten p W e.reads, W)
  | .store a r i e => (unwritten p W (a.reads ++ e.reads), (r, i) :: W)
  | .copyCd d r i s w => (unwritten p W (d.reads ++ s.reads), slotsFrom r i w ++ W)
  | .copyM d r i s r' i' w =>
      (unwritten p W (d.reads ++ s.reads ++ slotsFrom r' i' w), slotsFrom r i w ++ W)
  | .revert0 | .leave | .opaque _ => ([], W)
  | .block b => lintL p 0 W b
  | .ifNZ c b => let (rs, W') := lintL p 0 W b; (unwritten p W c.reads ++ rs, W')
  | .forN n init c post body =>
      let (r0, W0) := lintL (0 :: p) 0 W init
      let step := fun (acc : List Read × List (RegionName × Nat)) (j : Nat) =>
        let (rb, Wb) := lintL (j :: 1 :: p) 0 acc.2 (body j)
        let (rp, Wp) := lintL (j :: 2 :: p) 0 Wb (post j)
        (acc.1 ++ unwritten p acc.2 c.reads ++ rb ++ rp, Wp)
      (List.range n).foldl step (r0, W0)
  | .call _ _ _ args inst =>
      let (rs, W') := lintL p 0 W inst
      (unwritten p W (args.flatMap AExpr.reads) ++ rs, W')
/-- The walk over a list, numbering statements from `k`. -/
def lintL (p : List Nat) (k : Nat) (W : List (RegionName × Nat)) :
    List ACode → List Read × List (RegionName × Nat)
  | [] => ([], W)
  | c :: cs =>
      let (r1, W1) := lint1 (k :: p) W c
      let (r2, W2) := lintL p (k + 1) W1 cs
      (r1 ++ r2, W2)
end

/-- **The lint**: reads of memory no earlier statement on the walk wrote, without repeats. -/
def lint (cs : List ACode) : List Read := (lintL [] 0 [] cs).1.eraseDups

/-- On the excerpt the only such read is the verifying-key digest `vk[0]`, in statement 1 (0-based). -/
theorem lint_excerpt : lint excIR = [⟨[1], "vk", 0⟩] := by decide +kernel

end Proto.AC
