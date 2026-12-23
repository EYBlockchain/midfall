import Midfall.Gen.KeyContract
import Midfall.Gen.Main
import Midfall.Gen.Names
import Midfall.Gen.Printable
import Midfall.Gen.Shell
import Midfall.Ir.Blocks.AbiShape
import Midfall.Ir.Blocks.Regions
import Midfall.Ir.Blocks.Shell
import Midfall.Ir.Check
import Midfall.Ir.Entry
import Midfall.Statements

/-!
# Midfall.Gen.Assemble: the last stage of the generator

## Purpose
The planner computes three records: what the main block, the shell around it and the key contract
are printed from. This stage makes the code, the memory map and the two texts from them, runs the
checks the theorems rely on, and returns the contract, or an error if a check fails. It does not ask
how the records were computed: whatever they are, a contract that comes out has every fact the
lowering theorems use (`Midfall.Proofs.Lowering.genFacts_of_assemble`). So a mistake in the planner
can make the generator refuse an input, and cannot make it return a contract without these facts.
Layer: the generator (SPEC §3, §9).

## Main definitions
* `LayoutPlan.mainMap`: the memory map of the main block, from the circuit's sizes.
* `MainMap.ok`: regions in use at the same time do not overlap.
* `Parts`: what the general part of the stage takes: texts, code, memory map, payload.
* `isOneGuard`, `startsWithLayoutGuard`: the two conditions on the form of the code.
* `assembleParts`: the general part, with the checks the theorems use.
* `recordsAgree`: what the three records and the input must have in common.
* `stageParts`, `assemble`: the stage.

## Main statements
None. `Midfall.Proofs.Lowering.Assemble` says what success gives.

## Proof strategy
Not applicable. Two facts hold by construction, with nothing to check: the main block is the
helper definitions and the erasure of the code, because the text, the code and the helper table are
made from one list of parts (`Midfall.Proofs.Text.isBlockOf_parts`); and the read-only region holds
the key's payload.

## Assumptions
None.

## Not covered
* That the contract computes the right verdict. The stage makes sure that the contract runs as its
  annotated code says; a planner that puts a wrong but consistent computation in the records gets
  a contract. `Statements.Algebra` is about the computation, and `test/nightfall/StageMain.lean`
  has three examples.
* The hash of the key contract that the verifier pins is not computed here. The test of the names
  makes sure that the code and the text have the same one; if it were wrong, the contract would
  reject every call.
* No variable or helper is tested for having the name of a constant (`docs/SKELETON.md` §10).
* The reads of memory that no statement wrote (`Midfall.Ir.lint`) are not a condition. No fact needs
  it; the lint reports a word that the deployed contract reads only after a test which the lint
  does not evaluate; and every condition here must be proved to hold for the coverage statement. The
  test `midfall-stage` prints its report on the deployed contract when asked (`lint`).
* An accumulator with fixed bases (`AccPlan.fixedBases`) is refused, although its code is right: the
  check wants every address known at generation, and a base with scalar 0 is skipped
  (`Midfall.Ir.Blocks.Accumulator`, "Two limits of the check").

## References
SPEC §9; PLAN §3, decisions 38, 40, 62; `docs/SKELETON.md` §1, §5. The Rust test of the memory map:
`proofs/solidity-verifier/src/lowering/layout/memory.rs:234-289`, `:942-1026`.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall Midfall.Ir Midfall.Spec

/-! ### The memory map -/

/-- **The memory map of the main block**, from the circuit's sizes. The interpreter's state is two
    words, of which only the first is used, then the powers of `y`; its stack follows, up to the end
    of generated memory (`layout/memory.rs:782-796`). In the direct quotient the vectors and the
    tables of the gates are between the powers and the stack. -/
def LayoutPlan.mainMap (p : LayoutPlan) : MainMap where
  low := p.low
  frame := p.vkMptr - 8 * 32
  vk := p.vkMptr
  dataBase := p.challengeMptr
  sel := p.selectorAccMptr
  nsel := p.numSimpleSelectors
  numer := p.quotientTmp
  spow := p.quotientTmp + 2 * 32
  npow := p.quotientStateWords - 2
  stack := p.quotientTmp + 32 * (p.quotientStateWords + p.quotientGateWords)
  top := p.traceMptr

/-- **Regions in use at the same time do not overlap**, and every region starts at a word.

    What this catches: a region that starts before the one below it has ended. In order of address
    they are the scratch below the payload with the frame of `scalar_inv`, the payload, the words
    that outlive a block (`data`), the selector buckets, the interpreter's accumulator, its powers
    of `y`, its stack.

    What catches the other clashes:
    * Scratch regions may overlap, since they are used one after the other. If a block read a word
      after another region had been written over it, `checkL` would refuse the code: a write to
      a region takes away every slot of the other regions that it touches.
    * Two uses of one word of `data` have one name, so neither test sees them. The three tables of
      the opening have a fixed room each; that they fit is tested by `OpeningSchedule.wf`. The other
      words of `data` are placed one after the other by `LayoutPlan`; that a record has the address
      `LayoutPlan` gives is tested through the names of the constants (`textOk`). -/
def _root_.Midfall.Ir.MainMap.ok (m : MainMap) : Bool :=
  decide (0x80 ≤ m.low ∧ m.low ≤ m.frame ∧ m.frame + 6 * 32 ≤ m.vk ∧ m.vk ≤ m.dataBase ∧
    m.dataBase ≤ m.sel ∧ m.sel + 32 * m.nsel ≤ m.numer ∧ m.numer + 32 ≤ m.spow ∧
    m.spow + 32 * m.npow ≤ m.stack ∧ m.stack ≤ m.top) &&
  [m.low, m.frame, m.vk, m.dataBase, m.sel, m.numer, m.spow, m.stack, m.top].all (· % 32 == 0)

/-! ### The general part -/

/-- **What the general part of the stage takes.** -/
structure Parts where
  /-- The text of `Halo2Verifier.sol`. -/
  verifierSol : String
  /-- The text of `Halo2VerifyingKey.sol`. -/
  vkSol : String
  /-- The annotated code of the first assembly block. -/
  headCode : List ACode
  /-- The main block, part by part. -/
  main : List MainPart
  /-- The memory map: the byte address and the number of words of each region. The key's region is
      named `vk`. -/
  table : List (RegionName × Region)
  /-- The fixed tables the code writes itself (`Midfall.Ir.Layout.tabs`). -/
  tabs : List (RegionName × List Nat) := []
  /-- The key's payload: the runtime code of the key contract after its first byte. -/
  payload : Array UInt8

/-- The code is one guard, `if c { revert(0, 0) }`. Asked of the first block
    (`HeadChecked.shape`). -/
def isOneGuard : List ACode → Bool
  | [.ifNZ _ [.revert0]] => true
  | _ => false

/-- The code starts with the layout guard for the base `b`:
    `if gt(mload(0x40), b) { revert(0, 0) }`, the load naming the slot `fmp`. Asked of the main
    code when the layout is `raised` (`GenFacts.guard`). -/
def startsWithLayoutGuard (b : Nat) : List ACode → Bool
  | .ifNZ (.op2 .gt (.load (.lit a) r i) (.lit n)) [.revert0] :: _ =>
      decide (a = 0x40 ∧ r = .fmp ∧ i = 0 ∧ n = b)
  | _ => false

/-- Go on if `b` holds, else stop with the reason `why`. -/
def need (b : Bool) (why : String) : Except GenError Unit :=
  if b then .ok () else .error ⟨why⟩

/-- Go on if the check accepted, else stop with what it reported. -/
def needAccepted (what : String) (r : Except CErr CRes) : Except GenError Unit :=
  match r with
  | .ok _ => .ok ()
  | .error e => .error ⟨s!"{what}: {(repr e).pretty}"⟩

/-- **The general part of the last stage.** On success the result is made of the parts and nothing
    else. The conditions, in order:
    1. every region of the memory map ends below `2^32`, which a layout needs;
    2. no region meets the bytes from `0x80` to the layout's base, where solc may keep variables;
    3. the first block is one guard, without precompile call, and the check accepts it from the
       variables in scope there;
    4. for the `raised` layout, the main code starts with the layout guard;
    5. the precompile call sites of the main code are numbered `0, 1, …` in program order;
    6. the check accepts the main code from the variables in scope there, with every slot
       meaningful except those of solc's window, of the key and of the fixed tables.

    `mode` is the input's layout mode, `I.render.layout`; the layout's base is `lowBase mode`. -/
def assembleParts (mode : LayoutMode) (p : Parts) : Except GenError Artifacts :=
  if h : p.table.all (fun q => decide (q.2.base + 32 * q.2.words < 2 ^ 32)) = true then do
    let C : Ctx :=
      ⟨Layout.ofRegions p.table (some ⟨.vk, "vk", p.payload⟩) h p.tabs, partsFns p.main⟩
    let code := partsCode p.main
    need (p.table.all fun q =>
        decide (lowBase mode ≤ q.2.base ∨ q.2.base + 32 * q.2.words ≤ 0x80))
      "a region meets the bytes below the layout's base"
    need (isOneGuard p.headCode) "the first block is not one guard"
    need (decide (sitesL p.headCode 0 = some 0)) "the first block calls a precompile"
    needAccepted "the first block"
      (checkL C none
        { ns := ["shell_selector"], K := [], D := C.L.entryD 0 0, clean := true, flags := [] }
      0 p.headCode)
    need (mode != .raised || startsWithLayoutGuard (lowBase .raised) code)
      "the main code does not start with the layout guard"
    need (sitesL code 0).isSome "the precompile calls are not numbered in program order"
    needAccepted "the main block" (checkL C none
      { ns := ["vk", "shell_selector"], K := [], D := C.L.entryD 0x80 (lowBase mode), clean := true,
        flags := [] } 0 code)
    .ok { verifierSol := p.verifierSol, vkSol := p.vkSol, code, headCode := p.headCode,
          ctx := C, headGuard := emitL p.headCode, main := toAstL (partsCst p.main)
          payload := p.payload.toList }
  else .error ⟨"a region ends above 2^32"⟩

/-! ### The stage -/

/-- **What the three records and the input must have in common**, and the conditions on one record
    that the check of the code cannot see. Each is a mistake of the planner if it fails:
    * the main block's record and the shell's have the input's layout mode, `mode`;
    * the verifier's name and hashes fit their places in the text, and it has no trace and no gas
      checkpoint, which the main block does not print;
    * the key contract's words fill its sections and fit in a word (`KeyPlan.of`);
    * the regions in use at the same time do not overlap (`MainMap.ok`);
    * the tables of the opening fit in their rooms (`OpeningSchedule.wf`);
    * the calldata positions are those of the canonical encoding (`VkLoadPlan.AbiOk`), and the
      number of public inputs is where the first block, printed from the shell's record, looks for
      it;
    * the two texts read back as the code they are printed from (`textOk`); in particular every
      constant named in the assembly is declared, once, with the value the code uses. -/
def recordsAgree (mode : LayoutMode) (M : MainPlan) (S : ShellPlan) (K : KeyPlan)
    (lines : List SolLine) : Except GenError Unit := do
  need (decide (M.mode = S.layout.mode ∧ S.layout.mode = mode))
    "the records are for another layout mode than the input"
  need S.ok "a value of the verifier's record does not fit its place"
  need (!S.trace && !S.gasCheckpoints) "trace logs and gas checkpoints are not supported"
  match KeyPlan.of K.name K.words K.quotientConsts K.quotientProgram K.fixedComms
      K.permutationComms with
  | .error e => throw ⟨e⟩
  | .ok _ => pure ()
  need S.layout.mainMap.ok "two regions of memory in use at the same time overlap"
  need M.opening.wf "the opening's point sets, or its tables do not fit in their rooms"
  need (decide M.key.AbiOk) "the calldata positions are not those of the canonical encoding"
  need (M.key.numInstanceC == S.layout.numInstanceCptr)
    "the two blocks have the number of public inputs at different positions"
  need (textOk S (partsCst M.parts) K)
    s!"a text would not read back as its code (constants with a wrong value: {badNames lines})"

/-- **What the general part is given**: the two texts, the first block, the main block's parts with
    their fixed tables, the memory map and the key's payload. `lines` is the verifier's text. -/
def stageParts (M : MainPlan) (S : ShellPlan) (K : KeyPlan) (lines : List SolLine) : Parts where
  verifierSol := solText lines
  vkSol := solText (keyLines K)
  headCode := toACodeL (abiGuardPC S.layout.numInstanceCptr)
  main := M.parts
  table := S.layout.mainMap.table
  tabs := M.tabs
  payload := (K.runtime.drop 1).toArray

/-- **The last stage of the generator.** From the input (of which it reads the layout mode only) and
    the planner's records for the main block, the shell and the key contract: the contract, or why
    there is none. -/
def assemble (I : GenInput) (M : MainPlan) (S : ShellPlan) (K : KeyPlan) :
    Except GenError Artifacts := do
  let lines := shellLines S (partsCst M.parts)
  recordsAgree I.render.layout M S K lines
  assembleParts I.render.layout (stageParts M S K lines)

end Midfall.Gen
