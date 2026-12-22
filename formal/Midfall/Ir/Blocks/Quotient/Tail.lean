import Midfall.Ir.Blocks.Quotient.Prologue

/-!
# Midfall.Ir.Blocks.Quotient.Tail: the quotient block after the interpreter, and the whole block

## Purpose
When the interpreter has run, the quotient block evaluates the trash identities (generated
elsewhere, a parameter here), multiplies each selector bucket by the power of `y` it still misses,
and stores the negated main accumulator, the value the linearized commitment must open to. This
file writes that end and puts the block together. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `qSuffixTrivia`: the comment before the trash identities.
* `SelTail`, `qTailsTrivia`, `qTailsPC`: the buckets' last powers.
* `qExpectedPC`: the negated accumulator stored at `QUOTIENT_EVAL_MPTR`, and `pop(y)`.
* `qFinishPC`, `qSuffixPC`: the end of the block, without and with the trash identities.
* `QParts`, `quotientBlockPC`: **the quotient block**, from its generated parts.

## Slots
| Slot | Use |
| --- | --- |
| `numer[0]` | read: the main accumulator |
| `sel[s]` | read and written, once per tail |
| `spow[k]` | read, for each tail's power `k` |
| `data[…]` (`QUOTIENT_EVAL_MPTR`) | written: `-numer[0]` modulo `r` |

## Emitted Yul

    {
        let q_sel_ptr := add(SELECTOR_ACC_MPTR, 0x20)
        mstore(q_sel_ptr, mulmod(mload(q_sel_ptr), mload(add(0xa360, 0x05e0)), r))
    }
    let linearization_expected_eval := addmod(0, sub(r, mload(0xa320)), r)
    mstore(QUOTIENT_EVAL_MPTR, linearization_expected_eval)
    pop(y)

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
Each `SelTail` names a bucket below `QCfg.nsel` and a power from 1 to `QCfg.npow - 1`. The check
verifies it.

## Not covered
As in `Quotient/Prologue.lean`.

## References
Template `QuotientNumeratorBlock.yul` lines 77, 1193–1228; Rust `src/lowering/quotient.rs`
lines 275–287 (`selector_tail_updates`), 291–358 (`selector_fold_plan`),
`src/lowering/render/models.rs:660-665` (`QuotientSelectorTail`). Deployed lines 1411–2742.
-/
set_option autoImplicit false

namespace Midfall.Ir.Qvm

/-- **The comment before the trash identities** (template lines 1193–1200; deployed lines
    2487–2494). It stands there whether or not there are trash identities. -/
def qSuffixTrivia : List Trivia :=
  [.blank,
   c' "Structured post-VM suffix. The current default uses this for",
   c' "regular trash constraints: it is smaller than fully unrolled",
   c' "Yul and cheaper than interpreting every trash operation.",
   c' "",
   c' "These generated blocks run after q_pc reaches q_end, but",
   c' "they still participate in the same identity order and write",
   c' "into the same numerator / selector accumulators."]

/-- **A bucket's last power**: the number `pow` of identities after the last one that went into the
    bucket `sel`. Rust `QuotientSelectorTail` holds the two byte offsets `32·sel` and `32·pow`
    (`render/models.rs:660-665`), and has no entry for a bucket whose `pow` is 0
    (`quotient.rs:275-287`). -/
structure SelTail where
  /-- The bucket. -/
  sel : Nat
  /-- The exponent of `y`. -/
  pow : Nat
  deriving DecidableEq, Repr

section
variable (cfg : QCfg) (len : Nat)

/-- **The buckets' last powers**, one block each (template lines 1215–1220; deployed lines
    2695–2734): `sel[s] := sel[s] · y^pow`. -/
def qTailsPC (tails : List SelTail) : List PCode :=
  let ptr := pv "q_sel_ptr"
  tails.map fun t => .block
    [.letE "q_sel_ptr" (padd (selPE cfg len) (ph (32 * t.sel))),
     .store ptr "sel" t.sel (pmulmod (.load ptr "sel" t.sel)
       (.load (padd (ph (cfg.spowAddr len)) (ph (32 * t.pow))) "spow" t.pow) (pv "r"))]

/-- **The value the linearized commitment opens to**: minus the main accumulator, at
    `QUOTIENT_EVAL_MPTR`, whose value is `qe` (template lines 1222–1228; deployed lines
    2735–2741). -/
def qExpectedPC (qe : Nat) : List PCode :=
  [.pre [.blank,
         c' "Fully evaluated identities are the constant-polynomial side",
         c' "of the linearization query. Rust subtracts that grouped",
         c' "scalar into expected_eval, so Solidity stores -nu_y(x)."]
     (.letE "linearization_expected_eval" (.op3 .addmod (pd 0)
       (.op2 .sub (pv "r") (.load (ph (cfg.numerAddr len)) "numer" 0)) (pv "r"))),
   .store (pn "QUOTIENT_EVAL_MPTR" qe) "data" (dataIx (cfg.dataAddr len) qe)
     (pv "linearization_expected_eval"),
   .pop (pv "y")]

/-- The comment before the buckets' last powers (template lines 1208–1214; deployed lines
    2688–2694). For a circuit with simple selectors it stands there even when no bucket has one. -/
def qTailsTrivia : List Trivia :=
  [c' "Finish selector buckets by applying the codegen-known tail",
   c' "from each selector's last identity to the end of the global",
   c' "y-batch.",
   c' "",
   c' "After this step, every selector bucket is aligned with the",
   c' "final global y position and can be multiplied by its fixed",
   c' "selector commitment in the linearized MSM."]

/-- **What follows the trash identities**: the buckets' last powers, if the circuit has simple
    selectors, and the stored value (template lines 1207–1228; deployed lines 2688–2741). -/
def qFinishPC (tails : List SelTail) (qe : Nat) : List PCode :=
  if cfg.nsel = 0 then qExpectedPC cfg len qe
  else prePC qTailsTrivia (qTailsPC cfg len tails ++ qExpectedPC cfg len qe)

/-- **The end of the block**: the trash identities `trash` after their comment, the buckets' last
    powers, the stored value. -/
def qSuffixPC (trash : List PCode) (tails : List SelTail) (qe : Nat) : List PCode :=
  prePC qSuffixTrivia (trash ++ qFinishPC cfg len tails qe)

end

/-- **The generated parts of the quotient block.** -/
structure QParts where
  /-- The identities computed inline before the interpreter
      (Rust `quotient_inline_computations`). -/
  inline : List PCode
  /-- The bodies of the native arms. -/
  native : NK → List PCode
  /-- The trash identities after the interpreter (Rust `quotient_post_vm_computations`). -/
  trash : List PCode
  /-- Rust `selector_tail_updates`. -/
  tails : List SelTail
  /-- `QUOTIENT_EVAL_MPTR`. -/
  quotEval : Nat

/-- **The quotient block**: the prologue, the interpreter's loop and its guards, the end, in one Yul
    block after its comment. The lines of the generated parts all have one indentation (`flush`):
    Rust writes them without any, and the template indents them alike. Unlike `qBlockPC`, which the
    interpreter's theorems are about, it does not contain the key's check and load: in the deployed
    contract they are far above. -/
def quotientBlockPC (cfg : QCfg) (prog : List QInstr) (q : QParts) : PCode :=
  let len := (encodeProg prog).length
  .pre qBannerTrivia (.block
    (qProloguePC cfg len (q.inline.map .flush) ++
      [.pre qLoopTrivia (qLoopPC cfg prog fun k => (q.native k).map .flush)] ++
      qEpiloguePC ++ qSuffixPC cfg len (q.trash.map .flush) q.tails q.quotEval))

end Midfall.Ir.Qvm
