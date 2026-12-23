import Midfall.Proofs.Lowering.Window
import Midfall.Proofs.Lowering.Shell.Decoder

/-!
# Midfall.Proofs.Lowering.Shell.Facts: what the generator establishes about each output

## Purpose
The proofs about the certified generator never look inside its planner. They use a short list of
facts about each output, and the generator returns an error when one of them fails. This file states
the list. Layer: the lowering proofs (SPEC §3, §9, §12).

## Main definitions
* `HeadChecked A`: the facts about the first assembly block (the guard on the calldata's head).
* `GenFacts I A`: everything the lowering theorems use about one output, for the input `I`.

## Main statements
None (records only). `Midfall.Proofs.Lowering.Main` proves the theorems that use them.

## Proof strategy
Not applicable.

## Assumptions
None: both are propositions to be proved of each output.

## Not covered
How the facts are produced: `Midfall.Gen.assemble` and `genFacts_of_assemble`.

## References
SPEC §9, §12; PLAN §3, decisions 38, 40; `docs/SKELETON.md` §2. Examples showing why `HeadChecked`
has the field `shape`: `Midfall.Examples.HeadShape`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open Midfall.Ir
open Midfall.Spec (Artifacts GenInput Call)

/-- **The facts about the first assembly block.** The block is one `if c { revert(0, 0) }` whose
    condition the check accepts.

    What the field `shape` excludes, and why. The first block runs before the main block, in the
    same memory, and the main block is checked on its own, from the memory the shell hands over. So
    the first block may not:
    * write memory: it could overwrite the free-memory pointer the layout guard reads, or a slot
      the main block relies on;
    * call a helper: helpers are printed in the main block only, so in the first block the Yul has
      no such function, while the meaning looks the name up in the common table;
    * use another region name for an address of the main block: the meaning would then keep two
      words where memory has one.
    `Midfall.Examples.HeadShape` has one contract for each point, for which a theorem of
    `Midfall.Proofs.Lowering.Main` would be false without the field.

    What it does not exclude: a condition that reads memory or a variable. The field `checked`
    deals with it: a load must name a slot of the layout, and since the block writes nothing the
    slot has the value the shell left there.

    The generator's head guard compares two words of the calldata's head
    (`Midfall.Ir.Blocks.abiGuardPC`), so it has this shape. -/
structure HeadChecked (A : Artifacts) : Prop where
  /-- The block is the erasure of its annotated code; it has no helper. -/
  block : A.headGuard = emitL A.headCode
  /-- The code is one guard: a single condition, whose body is `revert(0, 0)`. -/
  shape : ∃ c, A.headCode = [.ifNZ c [.revert0]]
  /-- The check accepts it from the shell's scope at that point (`shell_selector` only), with no
      known value. `Layout.entryD 0 0` removes no window: every slot is meaningful, except those of
      the read-only region and of the fixed tables, which memory does not hold yet. -/
  checked : ∃ R, checkL A.ctx none
    { ns := ["shell_selector"], K := [], D := A.ctx.L.entryD 0 0, clean := true, flags := [] } 0
    A.headCode = .ok R
  /-- It contains no precompile call. -/
  sites : sitesL A.headCode 0 = some 0

/-- **Everything the lowering theorems use about one output `A` of the generator** on the input
    `I`. Each field is produced by a pass of the generator that returns an error when the fact
    fails (SPEC §9), so it is proved by unfolding the generator, not by reasoning about its
    planner. -/
structure GenFacts (I : GenInput) (A : Artifacts) : Prop where
  /-- The facts about the main block: its shape, the check, the call sites, the footprint, the
      read-only region. -/
  main : MainChecked I A
  /-- The facts about the first block. -/
  head : HeadChecked A
  /-- The main code starts with the layout guard when the layout is `raised`: it rejects when the
      word at `0x40`, the free-memory pointer, is above the layout's base. -/
  guard : I.render.layout = .raised → ∃ rest,
    A.code = .ifNZ (.op2 .gt (.load (.lit 0x40) .fmp 0) (.lit (Midfall.Spec.lowBase .raised)))
      [.revert0] :: rest
  /-- The generated shape checks imply the decoder's checks: whenever the meaning accepts, the
      decoder would not have reverted. Proved once for the generator's code by
      `Midfall.Proofs.Lowering.decoder_of_shape`. It is a fact about the meaning alone, for every
      chain state, linked or not. -/
  decoder : ∀ (fmp : YulSemantics.EVM.U256) (W : YulSemantics.EVM.ExecEnv) (P : Precompiles)
    (H : Midfall.Halo2.Hash) (call : Call),
    Midfall.Spec.Meaning.Accepts A fmp W P H call → DecoderOk call.calldata

end Midfall.Proofs.Lowering
