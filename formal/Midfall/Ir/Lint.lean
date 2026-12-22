import Midfall.Ir.Code

/-!
# Midfall.Ir.Lint: reads of memory no statement wrote (unproved)

## Purpose
The check accepts a read of a slot that is meaningful because nothing overwrote it since the start
(every slot starts meaningful, `DSet.all`): the contract relies on memory laid down before the code
(the verifying key, constants). Such a read is legitimate for the check, which cannot tell it from a
mistake, because a slot never written holds whatever memory held, and that is a store value. This
lint lists those reads so that a reviewer confirms each is an intended input. It is a tool: it has
no proof and makes no soundness claim.

## Main definitions
* `Read`: a reported read (path of statement indices, region, word).
* `AExpr.reads`, `addSlots`, `ioLint`, `lint1`, `lintL`: the walk; `lint`: its report on a list.

## Main statements
None. The examples run it (`Midfall.Examples.Round3`).

## Proof strategy
Not applicable. The walk is the check's: blocks in order, both sides of an `if` (a slot written on
either side counts as written afterwards, so the lint under-reports rather than over-reports), loops
unrolled for their `n` iterations, helper bodies at each call site as annotated.
Writes are tracked by slot name (`r[i]`), so a write to an overlapping region does not
count as writing `r[i]`. A precompile call reads its input words and writes its output words;
`return` reads its word.

## Assumptions
None (no claims).

## References
SPEC §5.5 ("A separate lint"). Transcribed from prototype round 4b, `Proto/Code/Lint.lean`, extended
to `keccak256`, the two precompile calls and `return`.
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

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
  | .lit _ | .var _ | .cdsize => []
  | .load a r i => (r, i) :: a.reads
  | .cd a | .op1 _ a | .rom _ a _ | .ext _ a => a.reads
  | .op2 _ a b => a.reads ++ b.reads
  | .op3 _ a b c => a.reads ++ b.reads ++ c.reads
  | .keccak a n r i w => a.reads ++ n.reads ++ (List.range w).map (r, i + ·)

/-- Report the reads in `rs` of slots not in `W`, at path `p`. -/
def unwritten (p : List Nat) (W : List (RegionName × Nat)) (rs : List (RegionName × Nat)) : List
    Read :=
  (rs.filter fun s => !W.contains s).map fun s => ⟨p.reverse, s.1, s.2⟩

/-- `w` slots of region `r` from word `i`. -/
def slotsFrom (r : RegionName) (i w : Nat) : List (RegionName × Nat) := (List.range w).map (r,
    i + ·)

/-- Add the slots `xs` to the written slots `W`, each once. The list then has at most one entry for
    each slot of the layout, however many times a loop writes it. -/
def addSlots (xs W : List (RegionName × Nat)) : List (RegionName × Nat) :=
  xs.foldl (fun W s => if W.contains s then W else s :: W) W

/-- The reads and writes of a precompile call: its address expressions and input words are read, its
    output words written. -/
def ioLint (p : List Nat) (W : List (RegionName × Nat)) (io : CallIO) :
    List Read × List (RegionName × Nat) :=
  (unwritten p W (io.inE.reads ++ io.lenE.reads ++ io.outE.reads ++
      slotsFrom io.inR io.inI io.inW),
    addSlots (slotsFrom io.outR io.outI io.outW) W)

mutual
/-- The walk over one statement at (reversed) path `p` with written slots `W`: the reports and the
    written slots after it. -/
def lint1 (p : List Nat) (W : List (RegionName × Nat)) : ACode → List Read × List (RegionName × Nat)
  | .letE _ e | .assign _ e | .pop e => (unwritten p W e.reads, W)
  | .let0 _ => ([], W)
  | .store a r i e => (unwritten p W (a.reads ++ e.reads), addSlots [(r, i)] W)
  | .copyCd d r i s w => (unwritten p W (d.reads ++ s.reads), addSlots (slotsFrom r i w) W)
  | .copyM d r i s r' i' w =>
      (unwritten p W (d.reads ++ s.reads ++ slotsFrom r' i' w), addSlots (slotsFrom r i w) W)
  | .revert0 | .leave => ([], W)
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
  | .withCall _ _ _ e _ args inst =>
      let (rs, W') := lintL p 0 W inst
      (unwritten p W (args.flatMap AExpr.reads ++ e.reads) ++ rs, W')
  | .callRevert _ io | .callFlag _ _ io => ioLint p W io
  | .ret a r i => (unwritten p W (a.reads ++ [(r, i)]), W)
  | .switch e n _ arm =>
      -- each arm from `W`; afterwards every slot some arm writes counts as written
      let step := fun (acc : List Read × List (RegionName × Nat)) (j : Nat) =>
        let (ra, Wa) := lintL (j :: p) 0 W (arm j)
        (acc.1 ++ ra, addSlots Wa acc.2)
      (List.range (n + 1)).foldl step (unwritten p W e.reads, W)
  | .codeCopy a d _ => (unwritten p W (a.reads ++ d.reads), W)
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

end Midfall.Ir
