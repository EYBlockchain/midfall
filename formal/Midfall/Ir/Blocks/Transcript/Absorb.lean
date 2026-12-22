import Midfall.Ir.Helpers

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
  [.pre [.shifted 4 bar, c' "Transcript: VK digest + instances + proof.", c' "",
         c' "This block is the Solidity mirror of the native Midfall verifier",
         c' "transcript schedule. It does three jobs at once:", c' "",
         c' "  1. Absorb public data and proof bytes into the streaming",
         c' "     Keccak transcript in exactly the native order.",
         c' "  2. Decode/range-check proof scalars and canonical G1 calldata.",
         c' "  3. Copy proof commitments/evaluations into planned memory",
         c' "     slots consumed by Lagrange, quotient, PCS, and pairing",
         c' "     blocks later in the verifier.", c' "",
         c' "`buf_len` is a write cursor into the transcript buffer. The",
         c' "helper functions append bytes and return the new cursor; squeeze",
         c' "helpers hash memory[TRANSCRIPT_MPTR..buf_len), reseed the buffer",
         c' "with the digest, and write the sampled Fr challenge to memory.", c' bar]
     (.call true ["buf_len"] "transcript_init" [] (tiI tm)),
   .pre [c' "VK_DIGEST_MPTR holds the digest as a BE 32-byte word (the",
         c' "VK contract stores it via `mstore`, which matches the",
         c' "Keccak Fq transcript input).", c' "",
         c' "This digest commits to the verifier key / constraint system",
         c' "before any proof material is read."]
     (.call false ["buf_len"] "common_word"
       [pv "buf_len", .load (pn "VK_DIGEST_MPTR" vA) "vk" 0] (cwI 0))]

/-- **The identity of the committed instance**, absorbed as 128 zero bytes at `tr[t0 …]`, in a
    block, with the template's comments. No Rust parameter. -/
def idAbsorbPC (t0 : Nat) : PCode :=
  .pre [c' "Absorb committed_pi = G1Affine::identity() when the",
        c' "`committed-instances` feature is on in midnight-proofs.",
        c' "Under the patched `Hashable<Keccak256>::to_input` (see",
        c' "`midfall/proofs/src/transcript/implementors.rs`), the",
        c' "identity hashes as 128 zero bytes (EIP-2537 (0,0)",
        c' "convention), NOT the 48-byte ZCash compressed form",
        c' "0xc0||47*0x00 that the previous emitter produced.",
        c' "Native verifier absorbs this BEFORE the instance count."]
    (.block
      [.pre [c' "128 zero bytes: zero out 4 consecutive 32-byte words", c' "at buf_len.",
             c' "This is a raw transcript absorb, not a memory slot kept for",
             c' "later elliptic-curve operations."]
         (.store (pv "buf_len") "tr" t0 (pd 0)),
       .store (padd (pv "buf_len") (ph 0x20)) "tr" (t0 + 1) (pd 0),
       .store (padd (pv "buf_len") (ph 0x40)) "tr" (t0 + 2) (pd 0),
       .store (padd (pv "buf_len") (ph 0x60)) "tr" (t0 + 3) (pd 0),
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
    [.pre [c' "Native verifier absorbs a length scalar before instance",
           c' "values; Keccak Fq transcript input is canonical BE.",
           c' "The ABI length was already checked against this generated",
           c' "constant in VkLoading.yul."]
       (.call false ["buf_len"] "common_word" [pv "buf_len", pd n] (cwI t0)),
     .pre [.blank] (.letE "instance_cptr" (pn "INSTANCE_CPTR" cptr0)),
     .forN n [.letE "instance_cptr_end" (padd (pv "instance_cptr") (ph (32 * n)))]
       (.op2 .lt (pv "instance_cptr") (pv "instance_cptr_end"))
       (fun _ => [.assign "instance_cptr" (padd (pv "instance_cptr") (ph 0x20))])
       (fun j =>
         [.letE "inst_be" (.cd (pv "instance_cptr")),
          .pre [c' "Public inputs are BLS12-381 scalar-field elements. They",
                c' "must be canonical before transcript absorption; accepting",
                c' "non-canonical encodings would admit transcript aliases."]
            (.assign "success" (.op2 .and (pv "success") (.op2 .lt (pv "inst_be") (pv "r")))),
          .pre [c' "Instances are passed BE in calldata, matching the",
                c' "Keccak Fq transcript input."]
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
  [.pre [c' bar, c' "Per-user-phase reads + challenge squeezes.", c' "",
         c' "Each proof G1 is already EIP-2537 padded in calldata. The",
         c' "verifier validates and absorbs that 128-byte form, then copies",
         c' "it into the corresponding per-category MPTR. The PCS /",
         c' "quotient-fold blocks below dereference those MPTRs.", c' "",
         c' "All G1 reads follow the same pattern:",
         c' "  - common_uncompressed_g1 canonicalizes/range-checks the two Fp",
         c' "    coordinates and appends the exact 128 calldata bytes;",
         c' "  - calldatacopy stores the same 4-word G1 slot in planned",
         c' "    memory for later EIP-2537 precompile calls;",
         c' "  - proof_cptr advances by one G1 byte length.", c' bar,
         c' "proof_cptr walks the raw proof bytes inside the ABI `bytes`",
         c' "payload. Every successful read advances it exactly once, and the",
         c' "final equality check below proves the parser consumed the whole",
         c' "generated proof layout."]
     (.letE "proof_cptr" (pn "PROOF_CPTR" pA)),
   .pre [c' "advice_walk mirrors proof commitment order into the contiguous",
         c' "G1 commitment memory region used by PCS and quotient folding."]
     (.letE "advice_walk" (pn "ADVICE_COMMS_MPTR_BASE" aA))]

/-- **The closing checks**: revert unless `proof_cptr` has reached `NUM_INSTANCE_CPTR` (value
    `nA`, Rust `num_instance_cptr`, `render/models.rs:457`), then revert if the deferred
    instance checks failed; with their comments and the blank line between them. -/
def closePC (nA : Nat) : List PCode :=
  [.pre [c' "The hand-rolled proof parser must consume exactly the ABI",
         c' "`proof` bytes before the `instances` length word. This is",
         c' "redundant with the generated proof length today, but makes",
         c' "future proof-layout drift fail closed.", c' "",
         c' "NUM_INSTANCE_CPTR is the calldata word immediately after the",
         c' "dynamic proof bytes payload. If proof_cptr lands anywhere else,",
         c' "some section was under-read or over-read."]
     (.ifNZ (.op1 .iszero (.op2 .eq (pv "proof_cptr") (pn "NUM_INSTANCE_CPTR" nA)))
       [.revert0] true),
   .pre [.blank, c' "`success` carries deferred canonicality failures from public",
         c' "instance reads. G1/proof scalar helpers revert immediately."]
     (.ifNZ (.op1 .iszero (pv "success")) [.revert0] true)]

end Midfall.Ir
