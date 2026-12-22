import Midfall.Gen.Plan.Direct.Block
import Midfall.Gen.Plan.Direct.Constants
import Midfall.Gen.Plan.Direct.Recognize
import Midfall.Gen.Plan.Direct.Section

/-!
# Midfall.Gen.Plan.Direct.Parts: the direct quotient, from the key

## Purpose
The passes in a row: the gates of a key become a program (`Direct.Recognize`), the program gets its
addresses (`Direct.Place`), and from both come the functions, the section, the constants and the
key's table. The permutation argument, the lookups and the trash arguments have the plans and the
emitters that the interpreter's version uses; only the way of adding up is another one
(`Folding.weighted`). Layer 3 (`Gen`) of SPEC §5.3; design: ADR 0009.

## Main definitions
* `placed`: a program at the addresses of a plan.
* `numberLookups`, `numberTrash`: the identities' numbers.
* `families`: the functions of the permutation argument, the lookups and the trash arguments.
* `directSizes`: what the memory map and the key's payload need to know.
* `directBlock`: **everything that is printed**.

## Main statements
None (definitions only).

## Proof strategy
The parts here are combined and not computed: what is to prove is in the files they come from.

## Assumptions
None.

## Not covered
Nothing.

## References
Rust: `src/lowering/quotient_direct.rs` lines 120-394 on the branch `quotient-hybrid`, commit
`d5a7e306`. PLAN §3, decision 107; `docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Gen.Direct
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen.Quotient

section
variable {p : ℕ}

/-- **A program at the addresses of a plan**: `L` are those of the evaluations and challenges, `A`
    those of the regions. -/
def placed (cs : ConstraintSystem (Fr p)) (L : QLayout) (A : QuotientMap) (P : DProgram (Fr p)) :
    Placed p where
  P := P
  A := A
  addr s := (readAddr cs L s).getD 0

/-! ### The other identities -/

/-- **The lookups with the numbers of their first identities**: a lookup has one identity for the
    boundary, one for each chunk, and one for the accumulator. The first one has the number `n`. -/
def numberLookups : Nat → List LookupPlan → List LookupPlan
  | _, [] => []
  | n, l :: ls => { l with first := n } :: numberLookups (n + 2 + (l.chunks.zip l.hs).length) ls

/-- The trash arguments with the numbers of their identities, from `n` on. -/
def numberTrash (n : Nat) (ts : List QTrash) : List QTrash :=
  ts.zipIdx.map fun t => { t.1 with first := n + t.2 }

variable (D : Placed p)

/-- The comment before the function of an argument whose identities have the numbers from `a` on. -/
def familyNote (a n : Nat) (what emitter : String) : List String :=
  [s!"identities j = {a}..{a + n - 1} (of m = {D.P.m}): {what}, None bucket -> Q_MAIN_ACC",
   s!"generator's structured {emitter}; each identity folds main += Y_POW[m-1-j] * e"]

/-- **The functions of the permutation argument, the lookups and the trash arguments**, those that
    the circuit has. Their identities follow those of the gates in this order. -/
def families (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash) : List PFn :=
  let N : NativePlan := { D.A.toNativePlan with fold := .weighted D.P.m }
  let c := D.P.counts
  let a := D.P.gates.length
  let b := a + c.perm
  let d := b + c.lookup
  (if c.perm = 0 then [] else [familyPF "q_permutation" (familyNote D a c.perm
    "permutation argument (proofs/src/plonk/permutation.rs)" "permutation loop")
    (permBodyPC N { perm with first := a })]) ++
  (if c.lookup = 0 then [] else [familyPF "q_lookups" (familyNote D b c.lookup
    "LogUp lookups (proofs/src/plonk/logup.rs)" "lookup emitter")
    (lookupBodyPC N (numberLookups b ls))]) ++
  (if c.trash = 0 then [] else [familyPF "q_trash" (familyNote D d c.trash
    "trash argument (proofs/src/plonk/trash.rs)" "trash emitter")
    [trashPC N.toMainMap N.fold D.A.tau (numberTrash d ts)]])

/-! ### What is printed -/

/-- **The sizes for the memory map**: the table of constants in the key's payload and no program; a
    power of `y` for each identity; the areas; the scratch of the permutation argument and the
    lookups. -/
def directSizes (perm : PermPlan) (ls : List LookupPlan) : QuotientSizes where
  consts := D.P.tableWords.length
  len := 0
  powers := D.P.m
  gate := D.areaWords
  stack := D.areaWords + scratchWords perm ls

/-- **The direct quotient of a constraint system.** -/
def directBlock (perm : PermPlan) (ls : List LookupPlan) (ts : List QTrash) : DirectBlock :=
  let fams := families D perm ls ts
  let pow5 := (Folding.weighted D.P.m).pow5PF D.A.toMainMap
  { consts := constants D
    ids := D.P.gates.zipIdx.map fun g => identityPF D g.2 g.1
    helpers := helperPFs D ++
      if (callsL (fams.flatMap (·.body))).contains pow5.name then [pow5] else []
    fams
    block := sectionPC D fams
    words := tableWordsOf D }

end

end Midfall.Gen.Direct
