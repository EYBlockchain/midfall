import Midfall.Ir.Helpers
import Midfall.Ir.Blocks.Comments.Transcript

/-!
# Midfall.Ir.Blocks.Transcript.Absorb: the absorbs before the proof, and the closing checks

## Purpose
The builders of the transcript family that do not read proof commitments: the section banner,
`transcript_init` and the verifying-key digest; the identity point of the committed instance;
the instance block (count, loop, deferred check); the preamble of the proof reads
(`proof_cptr`, `advice_walk`); and the two checks that close the parser. Each is a decorated code
value (`PCode`), printed by the text test and compared with the deployed contract. The instance
block's erasure `instBlockP` (moved here from `Midfall.Examples.ParamInst`, where its triple and
meaning are proved) is linked to its builder by `rfl`. Layer 2 (`Ir`) of SPEC §5.3.

The comment lines it prints are data, in `Midfall.Ir.Blocks.Comments.Transcript`; the code
refers to them by name.

## Main definitions
* `headPC vA tm`: the banner, `let buf_len := transcript_init()`, the digest absorb (the
  digest at `VK_DIGEST_MPTR = vA`, slot `vk[0]`).
* `idAbsorbPC t0`: the identity of the committed instance, 128 zero bytes at `tr[t0 …]`.
* `instBlockPC n cptr0 t0`: the instance block; erased `instBlockP` (body `instBodyP`, post
  block `instPostP`).
* `proofCursorPC pA aA`: the banner of the proof reads, `let proof_cptr := PROOF_CPTR`,
  `let advice_walk := ADVICE_COMMS_MPTR_BASE`.
* `closePC nA`: `if iszero(eq(proof_cptr, NUM_INSTANCE_CPTR)) { revert(0, 0) }` and the deferred
  `success` check, with their comments.

For `n = 2`, `cptr0 = INSTANCE_CPTR`, at indentation 12, `instBlockPC` prints

```
{
    // Native verifier absorbs a length scalar before instance
    // values; Keccak Fq transcript input is canonical BE.
    // The ABI length was already checked against this generated
    // constant in VkLoading.yul.
    buf_len := common_word(buf_len, 2)

    let instance_cptr := INSTANCE_CPTR
    for { let instance_cptr_end := add(instance_cptr, 0x40) }
        lt(instance_cptr, instance_cptr_end)
        { instance_cptr := add(instance_cptr, 0x20) } {
        let inst_be := calldataload(instance_cptr)
        // (three comment lines)
        success := and(success, lt(inst_be, r))
        // (two comment lines)
        buf_len := common_word(buf_len, inst_be)
    }
    if iszero(success) { revert(0, 0) }
}
```

(each line indented by 12 more). `idAbsorbPC` prints its eight comment lines and a block of four
`mstore`s of `0` and `buf_len := add(buf_len, 0x80)`.

| Builder | Slots written | Slots read |
| --- | --- | --- |
| `headPC` | `tr[0]` | `vk[0]` |
| `idAbsorbPC t0` | `tr[t0 … t0+3]` | none |
| `instBlockPC n cptr0 t0` | `tr[t0 … t0+n]` | none (calldata) |
| `closePC` | none | none |

## Main statements
* `instBlockPC_toACode`: the instance block, decorations dropped, is `instBlockP` (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §9 ("Text"), §6; template
`proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul` lines 1–26
(`headPC`), 28–46 (`idAbsorbPC`), 48–69 (`instBlockPC`), 75–97 (`proofCursorPC`), 408–420
(`closePC`); deployed contract lines 899–924, 926–944, 946–967, 969–991, 1220–1232.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **The section banner, `transcript_init`, and the digest absorb.** `vA` is the value of
    `VK_DIGEST_MPTR` (Rust `memory.vk_mptr + vk_header.vk_digest`, `Constants.sol:55`), the
    address of `vk[0]`, and `tm` that of `TRANSCRIPT_MPTR`. The banner's first line is shifted right
    by the include tag's indentation (hazard H11). -/
def headPC (vA tm : Nat) : List PCode :=
  [.pre Comments.Transcript.banner
     (.call true ["buf_len"] "transcript_init" [] (tiI tm)),
   .pre Comments.Transcript.digest
     (.call false ["buf_len"] "common_word"
       [pv "buf_len", .load (pn "VK_DIGEST_MPTR" vA) .vk 0] (cwI 0))]

/-- **The identity of the committed instance**, absorbed as 128 zero bytes at `tr[t0 …]`, in a
    block, with the template's comments. No Rust parameter. -/
def idAbsorbPC (t0 : Nat) : PCode :=
  .pre Comments.Transcript.identity
    (.block
      [.pre Comments.Transcript.identityZero
         (.store (pv "buf_len") .tr t0 (pd 0)),
       .store (padd (pv "buf_len") (ph 0x20)) .tr (t0 + 1) (pd 0),
       .store (padd (pv "buf_len") (ph 0x40)) .tr (t0 + 2) (pd 0),
       .store (padd (pv "buf_len") (ph 0x60)) .tr (t0 + 3) (pd 0),
       .assign "buf_len" (padd (pv "buf_len") (ph 0x80))])

/-- Iteration `j` of the instance loop, erased: instance `j` goes to transcript word
    `t0 + 1 + j`. -/
def instBodyP (t0 j : Nat) : List ACode :=
  [.letE "inst_be" (.cd (av "instance_cptr")),
   .assign "success" (.op2 .and (av "success") (.op2 .lt (av "inst_be") (av "r"))),
   .call false ["buf_len"] "common_word" [av "buf_len", av "inst_be"] (cwI (t0 + 1 + j))]

/-- The post block of the instance loop, erased. -/
def instPostP (_ : Nat) : List ACode :=
  [.assign "instance_cptr" (aadd (av "instance_cptr") (al 0x20))]

/-- The instance block, erased: the count at transcript word `t0`, then `n` instances read from
    calldata at `cptr0` (the value of `INSTANCE_CPTR`). -/
def instBlockP (n cptr0 t0 : Nat) : ACode := .block [
  .call false ["buf_len"] "common_word" [av "buf_len", al n] (cwI t0),
  .letE "instance_cptr" (al cptr0),
  .forN n [.letE "instance_cptr_end" (aadd (av "instance_cptr") (al (32 * n)))]
    (.op2 .lt (av "instance_cptr") (av "instance_cptr_end")) instPostP (instBodyP t0),
  .guard (.op1 .iszero (av "success"))]

/-- **The instance block**: absorb the count `n` (Rust `num_instances`, `render/models.rs:438`,
    printed in decimal, and `32 n` with the `hex` filter) at transcript word `t0`, then each
    instance read at `INSTANCE_CPTR = cptr0` (`render/models.rs:460`), checked below `r` into
    the deferred flag `success`, and absorbed; then revert if a check failed. -/
def instBlockPC (n cptr0 t0 : Nat) : PCode :=
  .block
    [.pre Comments.Transcript.instanceCount
       (.call false ["buf_len"] "common_word" [pv "buf_len", pd n] (cwI t0)),
     .pre [.blank] (.letE "instance_cptr" (pn "INSTANCE_CPTR" cptr0)),
     .forN n [.letE "instance_cptr_end" (padd (pv "instance_cptr") (ph (32 * n)))]
       (.op2 .lt (pv "instance_cptr") (pv "instance_cptr_end"))
       (fun _ => [.assign "instance_cptr" (padd (pv "instance_cptr") (ph 0x20))])
       (fun j =>
         [.letE "inst_be" (.cd (pv "instance_cptr")),
          .pre Comments.Transcript.instanceCanonical
            (.assign "success" (.op2 .and (pv "success") (.op2 .lt (pv "inst_be") (pv "r")))),
          .pre Comments.Transcript.instanceAbsorb
            (.call false ["buf_len"] "common_word" [pv "buf_len", pv "inst_be"]
              (cwI (t0 + 1 + j)))])
       .broken,
     .ifNZ (.op1 .iszero (pv "success")) [.revert0] true]

/-- **The printed instance block is `instBlockP`**, for every count, pointer and start word. -/
theorem instBlockPC_toACode (n cptr0 t0 : Nat) :
    (instBlockPC n cptr0 t0).toACode = instBlockP n cptr0 t0 := rfl

/-- **The preamble of the proof reads**: the banner, `let proof_cptr := PROOF_CPTR` (value `pA`,
    Rust `proof_cptr`, `render/models.rs:448`) and `let advice_walk := ADVICE_COMMS_MPTR_BASE`
    (value `aA`), with their comments. -/
def proofCursorPC (pA aA : Nat) : List PCode :=
  [.pre Comments.Transcript.reads
     (.letE "proof_cptr" (pn "PROOF_CPTR" pA)),
   .pre Comments.Transcript.adviceWalk
     (.letE "advice_walk" (pn "ADVICE_COMMS_MPTR_BASE" aA))]

/-- **The closing checks**: revert unless `proof_cptr` has reached `NUM_INSTANCE_CPTR` (value
    `nA`, Rust `num_instance_cptr`, `render/models.rs:457`), then revert if the deferred
    instance checks failed; with their comments and the blank line between them. -/
def closePC (nA : Nat) : List PCode :=
  [.pre Comments.Transcript.close
     (.ifNZ (.op1 .iszero (.op2 .eq (pv "proof_cptr") (pn "NUM_INSTANCE_CPTR" nA)))
       [.revert0] true),
   .pre Comments.Transcript.closeSuccess
     (.ifNZ (.op1 .iszero (pv "success")) [.revert0] true)]

end Midfall.Ir
