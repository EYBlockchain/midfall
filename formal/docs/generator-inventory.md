# Rust generator inventory for the port

Read-only inventory of `proofs/solidity-verifier` at the **Pin** (`33281c58`), written for the
people porting it to `formal/Midfall/Gen` and `formal/Midfall/Ir`. Paths are relative to
`proofs/solidity-verifier/` unless they start with `formal/`. Every `file:line` is at the Pin.
"Nightfall file" means
`nightfall_4_PV/.../fee_12345/block_size_8/Halo2VerifierFee12345B8.sol` and its key contract
`Halo2VerifyingKeyFee12345B8.sol`: they were generated from a commit close to the Pin, not
necessarily equal to it, and are used only as examples of output. The dumps under `target/*-dump/`
are older than the Pin and are not used. "Inferred" marks a statement that was not read directly.

## Review notes (coordinator, 2026-12-21)

Written by an Opus agent; spot-checked against the source, not re-derived.

- **Checked and confirmed:** the two low frames placed by a size and a literal, and their shared
  word (H1, H2); memory addresses as bytecode operands with a wider opcode above 16 bits (H8);
  the undeclared variable on one template path (H4); helper inclusion by text search (H9); the
  accumulator helpers and two constants printed unconditionally (H3, H13); default diagnostics
  from build features (H14); `degree - 2` (H17); the seven tests of `success` and the
  conditional `x3` mask (H16).
- **Checked later the same day and confirmed:** the direct quotient branch is unreachable
  (H5: the program is absent only with the external evaluator, where the block is not
  included; `plan.rs:78-83`, `artifacts.rs:61`); the three callback arms are printed only when
  the op is used and its text is non-empty (H6); several number printers (H10: the `hex`
  filter with an even digit count, `hex_padded`, `fmt_hex` in `lowering/encoding/mod.rs:625`,
  and `{:#x}` at 64 places in `kzg/mod.rs` alone); the first line of an included partial takes
  the include tag's indentation (H11: Nightfall line 317 has 16 spaces, the template 12).
- **Found while checking:** the three quotient helper functions are defined in the middle of
  the main block (`QuotientAndLinearization.yul:47-49`), not with the other helpers at its
  start. Yul hoists them, so the semantics is unaffected; the proofs state the block's shape
  without fixing where definitions sit (SPEC.md §12.1, `IsBlockOf`).
- **Corrected:** the interpreter has 31 opcode constants, not 30 (`0x01` to `0x16`, `0x19`,
  `0x1b` to `0x22`); `0x17`, `0x18` and `0x1a` are unassigned, so the emitted comment
  "0x17/0x18 reserved" is incomplete, not wrong (part of H12).
- **Settled by an earlier answer of the user:** v1 fixes both point-set features off (no single
  `h` commitment, no fewer point sets).
- **Decided from it:** `raised` is the pin moved uniformly (PLAN.md §3, decision 39).
- **Entered in the bug register:** F15 to F18, E4, and additions to C6 and D3. Not entered:
  H10 and H11 (facts for the printer), H5 (do not port), H12 (comments; not checked).

## Summary: what matters most

1. One path produces everything: `try_new` checks the input, `LoweringPlan::new` makes every
   choice and layout, `generate_verifier_from_plan` fills one model, and Askama prints it
   (§1). The port follows the same split: `Gen/Plan/*` for the plan, `Ir/Blocks/*` and `Print`
   for the text.
2. The key contract and the verifier depend on each other through a fixpoint: the quotient
   bytecode and the certificate hash contain absolute memory addresses, and the memory layout
   depends on the key's length (`vk.rs:182-304`, `vk.rs:363-379`). The `raised` **Layout mode**
   therefore changes the key contract's bytes and codehash, not only the verifier (§6, §13 H8).
3. The low addresses are not all written as base plus offset. `FINAL_PAIRING_SCRATCH_START` is a
   size (`layout/mod.rs:92`), `PAIRING_BATCH_PTR` is the literal `0x100` (`layout/mod.rs:147`),
   and the PCS pairing block prints `0x80`, `0x100` and `0x180` as literals. A port that only
   moves `LOW_MEMORY_SCRATCH_START` leaves them behind (§6).
4. About half the emitted Yul is not in template files. It is built as Rust strings in
   `kzg/mod.rs` (PCS, 6 sub-blocks), `quotient.rs` (inline and native quotient blocks) and
   `yul_emit.rs` (identity text). Those strings use their own number formatting (`{:#x}`, odd digit
   counts allowed), unlike the template filter `hex` (always an even digit count) (§9).
5. The quotient interpreter's instruction set is fixed: 30 opcodes, 9 memory tokens, `0x1a`
   reserved (`vm/mod.rs:563-612`). Its compiler has 9 passes and about 12 encoding choices, all
   deterministic (§8). The interpreter template prints only the switch arms that the program uses.
6. Every `HashMap` and `HashSet` in the read code is used only for lookups, or its contents are
   sorted before iteration. No iteration-order nondeterminism was found (§9).
7. The v1 options are four runtime switches and three cargo features. `RenderDiagnostics::default`
   reads cargo features (`api.rs:462-478`), so v1 must pass `trace = false` and
   `gas_checkpoints = false` explicitly (§10).
8. The checks are scattered: 7 error variants, plus about 40 `assert!`, `expect` and `panic!` calls
   across 9 files (§11). `ProtocolPlan::validate` (`protocol/mod.rs:685-910`) and
   `validate_generator_invariants` (`plan.rs:241-307`) are the ones worth porting as `gen` errors.
9. SPEC §6 needs four corrections: `success` is tested in 7 places, not 1; the `x3` mask exists
   only with truncation; lookup reads are one loop per lookup; and its row numbers repeat (§4).
10. Rough size: about 14,600 Rust lines that ported code depends on, plus 3,540 template lines.
    That gives an estimate of 11,000 to 13,000 Lean lines for `Gen/Plan`, `Ir/Blocks` and `Print`,
    above the 8,000 that PLAN §5.9 budgets for `Gen/Plan`. The quotient compiler's shape
    recognisers are the hardest part (§14).

## 1. Pipeline

| # | Stage | Rust function (file:lines) | Input | Output |
| --- | --- | --- | --- | --- |
| 1 | Check the key and config | `Halo2VerifierBuilder::try_new` (`builder/api.rs:33-78`) | params, `VerifyingKey`, `GeneratorConfig` | builder holding `VerifierBuildInputs` and `ConstraintSystemMeta` (`:69`) |
| 2 | Choose render options | `render(options)` (`builder/render.rs:23-55`) | `RenderOptions{vk, quotient, diagnostics}` (`api.rs:482-489`) | flags `separate`, `external_quotient` |
| 3 | Plan | `inputs.lowering_plan()` → `LoweringPlan::new` (`plan.rs:105-170`) | inputs | `LoweringPlan` |
| 3a | Key payload + fixpoint | `generate_vk` (`vk.rs:182-304`), `meta_data_for_stable_static_layout` (`vk.rs:363-379`) | inputs | `Halo2VerifyingKey`, `vk_mptr`, meta, `Data` |
| 3b | Proof calldata layout | `ProofCalldataLayout::from_protocol` (`abi/proof.rs:122-245`) | `ProtocolPlan`, `proof_cptr = 0x64`, evals, point sets | section map |
| 3c | Quotient plan and bytecode | `quotient_program_plan` (`quotient.rs:361-461`), `build_quotient_program_items` (`quotient.rs:1901-1926`) | meta, data | `QuotientProgramPlan`, `QuotientProgramBuild` |
| 3d | Work-area sizes | `native_callback_scratch_words` (`quotient.rs:1335-1351`), `quotient_stack_words_for_build` (`:249-257`), `quotient_state_words` (`:261-263`), `kzg::memory_requirements` (`kzg/mod.rs:741-780`) | plans | word counts |
| 3e | Memory layout | `memory_layout_for` (`plan.rs:391-401`) → `VerifierMemoryLayout::new` (`layout/memory.rs:581-939`) | `vk_mptr`, counts | `VerifierMemoryLayout` |
| 3f | Program model | `quotient_template_program` (`quotient.rs:145-191`) | build, VK, layout | `QuotientProgram` |
| 3g | Plan checks | `validate_generator_invariants` (`plan.rs:241-307`), `validate_quotient_selector_fold` (`plan.rs:311-388`) | plan | panic on failure |
| 4 | Fill the verifier model | `render_verifier_source_with_plan` (`builder/render.rs:97-118`) → `generate_verifier_from_plan` (`artifacts.rs:73-289`) | plan, flags | `Halo2Verifier` (`render/models.rs:420-555`); PCS lines from `kzg::computations` (`artifacts.rs:113-119`) |
| 5 | Check the model | `Halo2Verifier::validate_layout` (`render/models.rs:727-840`; called at `artifacts.rs:286`) | model | panic on failure |
| 6 | Print the verifier | Askama `render()` of `templates/contracts/Halo2Verifier.sol` | model | `String` |
| 7 | Print the key contract | `render_vk_model(&plan.vk)` (`builder/render.rs:121-127`) | `Halo2VerifyingKey` | `String` |
| 8 | Evaluator (not v1) | `builder/render.rs:46-48`, only with `RenderQuotient::ExternalPinned` | | `String` |

```
try_new ──► VerifierBuildInputs + ConstraintSystemMeta
              │ render(options)
              ▼
        LoweringPlan::new
          ├─ generate_vk ─► fixpoint over vk_mptr (≤3) and payload reservation (≤8)
          ├─ ProofCalldataLayout::from_protocol
          ├─ quotient_program_plan ─► build_quotient_program_items ─► bytes, consts
          ├─ memory_layout_for ─► VerifierMemoryLayout
          ├─ quotient_template_program
          └─ validate_generator_invariants  (panics)
              │
              ├─► generate_verifier_from_plan ─► Halo2Verifier model ─► validate_layout
              │         └─ kzg::computations ─► Vec<Vec<String>> (PCS sub-blocks)
              │                                   └─► Askama: Halo2Verifier.sol ─► String
              └─► render_vk_model ─► Askama: Halo2VerifyingKey.sol ─► String
```

Errors leave as `GeneratorError::Render{artifact}` from step 6 to 8 (`builder/render.rs`). Every
check in steps 3 to 5 panics instead of returning an error (§11).

## 2. Source map

Line counts include the inline `#[cfg(test)]` modules (for example `kzg/mod.rs` from `:1779`,
`protocol/mod.rs` from `:913`). Module names in the last column are from PLAN §5.2.

| File (`src/`) | Lines | Role | Stage | Ports to |
| --- | --- | --- | --- | --- |
| `lib.rs` | 77 | feature constants (`:32`, `:42`, `:51`, `:58`) | 2 | `Gen/Input` (option values) |
| `api.rs` | 722 | public types: `AccumulatorEncoding`, `GeneratorConfig`, render options, errors | 1–2 | `Spec/Input` (GenInput), `Gen/Input` |
| `builder/mod.rs` | 69 | builder type | 1 | `Gen/Main` |
| `builder/api.rs` | 144 | `try_new`, instance shape check | 1 | `Gen/Input` (checks) |
| `builder/render.rs` | 128 | `render`, model to text | 2, 6–8 | `Gen/Main` |
| `builder/repack.rs` | 27 | proof repacking entry | — | not ported: off-chain proof encoding |
| `lowering/mod.rs` | 49 | module glue | — | not ported: glue |
| `lowering/config.rs` | 27 | 3 compile-time constants | 3c | `Gen/Plan/Quotient` |
| `lowering/plan.rs` | 402 | `LoweringPlan`, plan checks | 3 | `Gen/Main` + checks in `Gen/Plan/*` |
| `lowering/artifacts.rs` | 290 | model assembly | 4 | `Gen/Main`; block parameters of `Ir/Blocks/*` |
| `lowering/vk.rs` | 475 | key header, fixpoints, static work-area bound | 3a | `Gen/Plan/VkPayload`, `Gen/Plan/MemLayout` |
| `lowering/calldata.rs` | 144 | repack, calldata encoding | — | not ported: off-chain |
| `lowering/diagnostics.rs` | 442 | certificate hash, manifests, eval counts | 3a | `Gen/Plan/Quotient` (hash only); manifests not ported |
| `lowering/quotient.rs` | 1927 | quotient choice functions; native, inline and trash Yul blocks | 3c, 4 | `Gen/Plan/Quotient`; `Ir/Blocks/Quotient` |
| `lowering/layout/mod.rs` | 731 | constants, header and theta slots | all | `Ir/Layout` (constants), `Gen/Plan/MemLayout` |
| `lowering/layout/memory.rs` | 1468 | region placement and `validate` | 3e | `Gen/Plan/MemLayout` |
| `lowering/layout/vk_payload.rs` | 322 | payload sections, `PackedProgramCodec` | 3a | `Gen/Plan/VkPayload` |
| `lowering/render/models.rs` | 1367 | template models, `TemplateConstants`, filters, `validate_layout` | 4–7 | `Gen/Main` (model), `Print` (filters) |
| `lowering/render/mod.rs` | 11 | re-exports | — | not ported |
| `lowering/render/yul.rs` | 5 | empty placeholder | — | not ported: empty |
| `lowering/encoding/mod.rs` | 921 | `ConstraintSystemMeta`, `Data`, `Ptr`, `Word`, `Value` display | 3, 4 | `Gen/Plan/Protocol` (meta); `Ir/Expr` + `Print` (display) |
| `lowering/protocol/mod.rs` | 1223 | `ProtocolPlan`: read order, PCS queries, validation | 1, 3 | `Gen/Plan/Protocol` |
| `lowering/abi/mod.rs` | 9 | re-exports | — | not ported |
| `lowering/abi/proof.rs` | 476 | `ProofCalldataLayout`, `TranscriptBufferLayout` | 3a–b | `Gen/Plan/ProofLayout` |
| `lowering/kzg/mod.rs` | 2077 | opening sets, PCS requirements, PCS Yul lines | 3d, 4 | `Gen/Plan/Opening`; `Ir/Blocks/Opening` |
| `lowering/quotient_numerator/mod.rs` | 11 | re-exports | — | not ported |
| `lowering/quotient_numerator/yul_emit.rs` | 1161 | `Evaluator`: identity Yul text | 3c, 4 | `Gen/Plan/Quotient` as a typed builder (no text; see D1 in the register) |
| `lowering/quotient_numerator/vm/mod.rs` | 3796 | instruction set, compiler, validator, shape recognisers, Yul text parser | 3c | `Ir/Qvm/Instr`; `Gen/Plan/QvmCompile` |
| `evm.rs` | 571 | solc pin `0.8.30+commit.73712a01` (`:80`), `--via-ir --optimize-runs 200 --evm-version cancun --no-cbor-metadata`, revm harness | — | not ported: no effect on text |

In-scope total: 19,072 Rust lines. Without `evm.rs`, the repack files and the test modules, about
14,600 (inferred from the test-module start lines).

## 3. Template files

`askama.toml` registers a plain-text escaper for the `sol` extension, so nothing is HTML-escaped.
All partials are included from `Halo2Verifier.sol`, directly or through
`QuotientAndLinearization.yul`.

| File (`templates/`) | Lines | Included at | Reads (Rust source) | Branches and what decides them |
| --- | --- | --- | --- | --- |
| `contracts/Halo2Verifier.sol` | 128 | root | whole `Halo2Verifier` model (`models.rs:420-555`) | `view` unless trace or gas (`:66`); `address vk = AUTHORIZED_VK` unless embedded key (`:80-87`); `quotientEvaluator` only if external (`:88-94`) |
| `contracts/Halo2VerifyingKey.sol` | 96 | root of key contract | `Halo2VerifyingKey` (`models.rs:239-256`) | none; loops over constants, fixed and permutation commitments |
| `contracts/Halo2QuotientEvaluator.sol` | 167 | root, only with `ExternalPinned` | not read | not read |
| `partials/verifier/Constants.sol` | 177 | `Halo2Verifier.sol:37` | `memory.*`, `vk_header`, theta windows, commitment bases, VK pin values | key pin constants only when separate (`:1-14`) |
| `partials/verifier/PrecompileSmoke.sol` | 54 | `:39` | `constructor_smoke_scratch_mptr`, `constructor_g1msm_smoke_input_bytes`, `acc`/msm work area | none found |
| `partials/verifier/Constructors.sol` | 92 | `:41` | flags | 4 constructors by (separate key, external quotient); v1: `constructor(address authorizedVk)` |
| `partials/verifier/AssemblyHelpers.yul` | 232 | main block (`:95-126`) | `memory.scalar_inv_scratch_mptr`, `template_constants.modexp.*`, `final_pairing_scratch_mptr` | none found |
| `partials/verifier/AccumulatorHelpers.yul` | 428 | main block | `expected_acc_*`, `acc_fixed_bases`, `memory.acc_msm_scratch` | `expected_acc_non_identity_points` (`:3`, `:24`, `:129`, `:236`…); `expected_has_accumulator` (`:214`); `expected_acc_has_carried_scalars` (`:269`, `:305`, `:324`); `acc_fixed_bases.len() == 0` (`:304`) |
| `partials/verifier/TraceAndGasHelpers.yul` | 23 | main block | flags | trace, gas |
| `partials/verifier/VkLoading.yul` | 136 | main block | `vk` words or pin constants, header slots, accumulator flags | embedded vs separate (`:67-74` separate); accumulator call (`:116-132`) |
| `partials/verifier/TranscriptProofParser.yul` | 424 | main block | `user_phases` (`artifacts.rs:122-132`), counts from meta, `codegen_layout.proof.*`, `truncated_challenges` | per-phase loop (`:105-129`); lookups, permutation, trash present; truncation (`:355-366`); trace; gas |
| `partials/verifier/Lagrange.yul` | 89 | main block | `k`, `num_neg_lagranges` (`artifacts.rs:233`), instance counts | trace, gas |
| `partials/verifier/QuotientAndLinearization.yul` | 133 | main block | quotient model | external (`:1-46`) vs include of the two quotient partials (`:47-49`); trace-only block (`:97-128`) |
| `partials/quotient_numerator/QuotientHelpers.yul` | 71 | `QuotientAndLinearization.yul:47-49` | `quotient_*_helper` flags (`quotient.rs:93-98`), `LIMB7_YUL_COEFFS` | `q_pow5` (`:6-24`), `q_limb7` (`:25-48`), `q_limb7_wide` (`:49-71`) |
| `partials/quotient_numerator/QuotientNumeratorBlock.yul` | 1275 | same | `quotient_program` (`QuotientProgram`, `models.rs:634-657`), inline, native and post-VM lines | `match quotient_program` (`:78`, `:1229`); one `if` per opcode (`:352-1181`), per memory token (`:398-476`); selector buckets (`:112`, `:1207`); `selector_max_power > 0` (`:121`) |
| `partials/verifier/Pcs.yul` | 39 | main block | `pcs_computations` (`artifacts.rs:113-119`) | loop; trace; gas |
| `partials/verifier/FinalPairing.yul` | 83 | main block | `accumulator_pairing_batch_mptr`, tag | batch only with an accumulator (`:14-59`) |
| `partials/verifier/TraceReturn.yul` | 58 | main block | flags | trace |

Total 3,705 template lines; 3,538 without the evaluator.

## 4. Emitted blocks in output order (v1)

Size is the line range in the Nightfall file, generated near the Pin (accumulator: point and
scalar; truncation on; 5 point sets). Shape: F = fixed up to constants, K = depends on key or
config. The §6 column gives the SPEC §6 row.

**Main assembly block** (`Halo2Verifier.sol:95-126`)

| # | Block | Template / emitter | What it does | Shape | Text depends on | Size (Nightfall) | SPEC §6 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Helpers | `AssemblyHelpers.yul` | 7 functions (§5) | F | `scalar_inv` work area, final pairing frame | 313–548 | helpers |
| 2 | Accumulator helpers | `AccumulatorHelpers.yul` | 5 decoders always; validator with an accumulator | K | accumulator kind, fixed bases | 550–804 | 6 (helpers); no row for the always-present decoders |
| 3 | `let r`, `let success := true` | `Halo2Verifier.sol` | binds | F | — | 805–806 | 2 |
| 4 | Key load and header checks | `VkLoading.yul:67-89` | size/hash check, `extcodecopy(vk, VK_MPTR, 0x01, len)`, 7 header compares, revert | F | pin constants | 810–857 | 3, 4 |
| 5 | Proof shape checks | `VkLoading.yul:102-113` | proof length, instance count, `calldatasize` | F | `NUM_INSTANCE_CPTR` | 858–881 | 5 |
| 6 | Accumulator validation | `VkLoading.yul:116-132` | call `validate_public_accumulator`, revert | K | accumulator | 883–897 | 6 |
| 7 | Transcript start, instances | `TranscriptProofParser.yul:19-69` | init, absorb digest, absorb 128 zero bytes, absorb count, instance loop with `lt(inst, r)`, revert | K | `num_instances` | 899–966 | 7, 8, 9 |
| 8 | User phases | `:105-129` | per phase: G1 read loop, then squeezes at `CHALLENGE_MPTR + 32·offset` | K | advice bytes, challenge offsets | 983–1005 | 10 |
| 9 | theta, lookup multiplicities, beta, gamma, permutation products | `:130-190` (inferred range) | squeeze; one G1 loop each if present | K | counts | 1006–1043 | 11, 12, 14 |
| 10 | Lookups | `:195-230` | per lookup, unrolled: helper loop, then one accumulator read loop | K | `lookup_chunks` | 1044–1083 | 12 (SPEC says one loop) |
| 11 | trash challenge, trash commitments | `:231-260` (inferred) | squeeze always; G1 loop if trashcans | K | `num_trashcans` | 1084–1102 | 13, 15 |
| 12 | y, quotient limbs, x | `:261-299` | squeeze, G1 loop, squeeze | K | `num_quotients` | 1103–1130 | 16, 17 |
| 13 | Evaluations | `:300-335` | range check, spill to `REVERSED_EVALS_MPTR`, absorb | K | `evals.byte_len` | 1131–1158 | 18 |
| 14 | x1, x2, f_com, x3 | `:336-366` | squeezes; `x3` mask only if truncated | K | truncation | 1159–1187 | 19, 20 |
| 15 | `q_eval` loop, x4, pi, end checks | `:367-420` | stores calldata cursor at `Q_EVAL_CPTR_MPTR`, loop, squeeze, read pi, `proof_cptr == NUM_INSTANCE_CPTR`, revert | K | point sets | 1188–1232 | 21, 22, 23 |
| 16 | Lagrange and instance evaluation | `Lagrange.yul:1-89` | `x^n` by `k` squarings, denominators, `batch_invert`, Lagrange loop, `l_blind` loop, instance eval, revert | K | `k`, `num_neg_lagranges`, instances | 1234–1313 | 24 |
| 17 | Quotient prologue | `QuotientNumeratorBlock.yul:78-138` | `y`; const and program addresses; zero accumulator; zero selector buckets; `y^i` table | K | layout, `selector_max_power` | 1410–1460 | 25 |
| 18 | Inline prefix | `:143-147` + `quotient.rs:932-986` | first 4 gate identities as Yul | K | gates | 1461–~1570 | 26 |
| 19 | Interpreter | `:148-1199` | VM loop with used arms; native callbacks inside arms `0x19`, `0x1f`, `0x1b` | K | op usage, program length | ~1570–2490 | 27, 27a–c |
| 20 | Trash suffix | `:1201-1205` + `quotient.rs:1762-1806` | structured trash Yul | K | trashcans | ~2491–2700 | 28 |
| 21 | Selector tails, store `-numer` | `:1207-1228` | tail multiplications, store at `QUOTIENT_EVAL_MPTR` | K | tails | ~2700–2740 | 29 |
| 22 | Linearization scalars | `QuotientAndLinearization.yul:72-95` | squaring walk, `x_split`, `1 - x^n`, store `QUOTIENT_MPTR`, `+0x20` | K | `num_quotients`, `k` | 2744–2784 | 30 |
| 23 | PCS sub-blocks 1–3 | `Pcs.yul` + `kzg/mod.rs:858-1157` | rotation points; `x1` power loop; per set `q_eval` fold (rolled or unrolled) | K | opening schedule | 2785–3177 | 31.1–31.3 |
| 24 | PCS sub-block 4 | `kzg/mod.rs:1306-1511` | `f_eval` by Horner over reversed sets; one `scalar_inv` per set | K | sets | 3178–3187 | 31.4 |
| 25 | PCS sub-block 5 | `kzg/mod.rs:1529-1688` | `x4` powers, `v`, fused final MSM, `0x0c` | K | opening schedule | 3188–~3380 | 31.5 |
| 26 | PCS sub-block 6 | `kzg/mod.rs:1706-1770` | `-v·G`, `+final_com`, `+x3·pi`, `0x0c`, `0x0b` | F | PCS pairing work area (literal addresses) | ~3380–3411 | 31.6 |
| 27 | Accumulator pairing batch | `FinalPairing.yul:14-59` | tag, 4 copies, keccak, alpha, MSM and add twice | F | batch frame | 3413–3483 | 32 |
| 28 | Final pairing | `FinalPairing.yul:78-79` | `if iszero(success) revert`; `ec_pairing` | F | — | 3484–3485 | 33 |
| 29 | Return | `TraceReturn.yul` (end) | `mstore(RETURN_MPTR, 1)`, `return(RETURN_MPTR, 0x20)` | F | — | ~3490–3492 | 34 |

Corrections SPEC §6 needs:
- Row 33 says the final pairing is "the only place `success` is tested". The template tests it
  at `VkLoading.yul:89`, `:113` and `:131`, `TranscriptProofParser.yul:68` and `:420`,
  `Lagrange.yul:89` and `FinalPairing.yul:78`. The Nightfall file has the same seven tests
  (lines 857, 881, 897, 966, 1232, 1313, 3484).
- Row 11 always lists the `x3` mask; it is emitted only with `truncated-challenges`
  (`TranscriptProofParser.yul:355-366`).
- Row 12 describes the lookup G1 reads as one loop. They are unrolled per lookup: one helper loop
  and one accumulator loop per lookup (`:195-230`). The lookup multiplicity loop belongs to row 12
  as well.
- Row numbers 16, 17 and 18 appear in two rows each.
- The accumulator decode helpers (block 2) are emitted with no accumulator too; §6 has no row for
  them.

**First assembly block** (`Halo2Verifier.sol:74-78`): the ABI guard
`calldataload(0x04) == 0x40` and `calldataload(0x24) == sub(NUM_INSTANCE_CPTR, 0x04)`; F; SPEC row 1.

**Constructor** (`Constructors.sol`, v1 variant): stores `authorizedVk` after checking
`extcodesize == EXPECTED_VK_LENGTH` and `extcodehash == CODEHASH_WORD`, revert string
`"invalid vk"`. It calls `require_eip2537_precompiles` (`PrecompileSmoke.sol`): MCOPY test, zero
`0x300` bytes, G1ADD, G1MSM over `constructor_g1msm_smoke_input_bytes`, 2-pair pairing; no modexp
(that is F11 in the **Bug register**).

**Key contract** (`Halo2VerifyingKey.sol`): `runtime := 0x80`, `payload := add(runtime, 0x01)`,
`mstore8(runtime, 0xfe)`. Then one `mstore` per word, with comments: the constants first, then
4 words per fixed and per permutation commitment. It ends with
`return(runtime, 1 + 32·words)` (Nightfall key: `0x42a1`).

## 5. Yul helpers

| Helper | File:lines | Signature | Purpose | Callers | Precompile | Included when |
| --- | --- | --- | --- | --- | --- | --- |
| `scalar_inv` | `AssemblyHelpers.yul:6-22` | `(x) -> inv` | `x^(r-2)`; reverts on 0, on call failure and on `returndatasize != 0x20` | PCS sub-block 4 only (`kzg/mod.rs:1366`, `:1455`) | `0x05` at `VK_MPTR - 0x100` | always |
| `transcript_init` | `:33-36` | `() -> buf_len` | returns `TRANSCRIPT_MPTR` (an address, not a length) | `TranscriptProofParser.yul:19` | — | always |
| `common_word` | `:40-43` | `(buf_len, word) -> ret` | append one word | transcript (instances, evals, q_evals) | — | always |
| `common_uncompressed_g1` | `:75-96` | `(buf_len, cptr) -> ret` | top 16 bytes zero, each coordinate below `p`, `calldatacopy` 0x80 | every G1 read loop | — | always |
| `squeeze_to` | `:101-109` | `(buf_len, mptr) -> ret` | keccak of the buffer, reseed, store `mod(h, r)` | every squeeze | — (keccak) | always |
| `batch_invert` | `:127-209` | `(success, start, end, scratch, r) -> ret` | Montgomery batch inversion | `Lagrange.yul:34` | `0x05` | always |
| `ec_pairing` | `:213-232` | `(success, lhs, rhs) -> ret` | copies into the final pairing frame at `+0x80`, `+0x180`, `+0x200`; reverts on failure | `FinalPairing.yul:79` | `0x0f` | always |
| `load_acc_coord_shifted` | `AccumulatorHelpers.yul:35-67` | `(src, bits, n, base, limbs_per_word) -> hi, lo` | limbs to a 381-bit coordinate | `load_acc_coord` | — | always (even with no accumulator) |
| `is_bls_p_minus_one` | `:68-74` | `(hi, lo) -> yes` | sentinel test | `load_acc_coord` | — | always |
| `check_acc_coord_packing` | `:75-98` | `(src, bits, n, limbs_per_word) -> ok` | limb range checks | `load_acc_coord` | — | always |
| `load_acc_coord` | `:99-128` | `(src, bits, n, base, limbs_per_word) -> ok, hi, lo` | checked coordinate | `load_acc_point` | — | always |
| `load_acc_point` | `:129-212` | `(dst, src, bits, n, base) -> ok` or `-> ok, is_id` | point, with or without identity flag | `:260`/`:262`, `:336`/`:338` | — | always; signature by `expected_acc_non_identity_points` |
| `validate_public_accumulator` | `:214-428` (function at `:227`) | `(success, r) -> out` | decode, fixed-base MSM, store `ACC_LHS`/`ACC_RHS` | `VkLoading.yul:130` | `0x0c` (Nightfall 748, 788) | with an accumulator |
| `q_pow5` | `QuotientHelpers.yul:6-24` (function at `:18`) | `(x) -> z` | `x^5` | inline/native quotient Yul | — | when an emitted line contains `"q_pow5("` (`quotient.rs:95`) |
| `q_limb7` | `:25-48` (`:37`) | `(x0..x6) -> z` | 7-limb linear form with `LIMB7_YUL_COEFFS` (`vm/mod.rs:517-524`) | lines rewritten by `specialize_limb7_chains` (`quotient.rs:1146-1175`) | — | `"q_limb7("` found |
| `q_limb7_wide` | `:49-71` (`:60`) | `(x0..x6) -> z` | same with `WIDE_LIMB7_YUL_COEFFS` (`vm/mod.rs:526-533`) | same | — | `"q_limb7_wide("` found |
| `trace_u256`, `trace_point`, `gas_checkpoint` | `TraceAndGasHelpers.yul:1-23` | — | diagnostics | many | — | excluded in v1 |

## 6. Memory layout

**Constants** (`layout/mod.rs`, at the Pin)

| Name | Value / formula | Line | Kind |
| --- | --- | --- | --- |
| `WORD_BYTES` | `0x20` | — | size |
| `SOLIDITY_ALLOCATABLE_MEMORY_START` | `0x80` | `:25` | address |
| `LOW_MEMORY_SCRATCH_START` | `0x80` | `:29` | address (the base) |
| `TRANSCRIPT_BUFFER_START`, PCS pairing, verifier return, quotient return, `VK_CONSTRUCTOR_PAYLOAD_START` | `= LOW_MEMORY_SCRATCH_START` | `:31-39` | addresses |
| `G1_BYTES`, `G2_BYTES`, `G1_MSM_PAIR_BYTES`, `G1ADD_INPUT_BYTES`, `MODEXP_FRAME_BYTES` | `0x80`, `0x100`, `0xa0`, `0x100`, `0xc0` | — | sizes |
| `MODEXP_SCRATCH_BYTES` | `0x100` | `:72-73` | size |
| `PAIRING_TWO_PAIR_BYTES` | `0x300` | — | size |
| `ACC_MSM_MIN_SCRATCH_BYTES` | `0x7000` | `:82` | **absolute address** used as a floor, named as a size |
| `PCS_STATIC_WORKING_WORDS`, `PAIRING_STATIC_WORKING_WORDS` | 32, 25 | `:88` | sizes |
| `FINAL_PAIRING_SCRATCH_START` | `= PAIRING_TWO_PAIR_BYTES` = `0x300` | `:92` | **a size used as an address** |
| precompile addresses | modexp `0x05`, G1ADD `0x0b`, G1MSM `0x0c`, pairing `0x0f` | `:101-107` | — |
| modexp frame offsets | `0, 0x20, 0x40, 0x60, 0x80, 0xa0` | — | offsets |
| accumulator | limb bits 56, limbs 7, limbs per word 4, flag words 1, carried scalars 2 | — | — |
| `PAIRING_BATCH_PTR` | `0x100` | `:147` | **literal address** |
| `PAIRING_BATCH_DOMAIN_TAG_HEX` | 58 hex digits | `:149-150` | F6 |
| batch offsets / hash bytes | `0x20, 0xa0, 0x120, 0x1a0` / `0x220` | — | offsets |
| `ACCUMULATOR_PAIRING_BATCH_BYTES` | `0x300 - 0x100 + 0x20 = 0x220` | `memory.rs:42-43` | size defined by two addresses |
| `quotient_limb::{LIMBS, LIN_COEFFS, PAIRWISE_COEFFS}` | 7, 6, 13 | — | — |
| `transcript::POST_SQUEEZE_CUSHION_WORDS` | 32 | — | size |
| ABI | selector 4, head `0x40`, `PROOF_CPTR = 0x64`, proof head offset `0x40` | — | calldata |
| header slots (`VkHeaderSlot`) | words 0–11 scalars, G1 12–15, G2 16–23, `-sG2` 24–31; 32 words | — | §7 |
| theta slots | Theta 0 … PairingRhs 48 (27 named slots) | — | words from `theta_start` |
| theta windows | `ROT_POINTS` 52 (cap 28), `X1_POWERS` 80 (cap 65), `Q_COM = Q_EVAL_SET` 145 (cap 0 / 56), `Q_EVAL_CPTR` 201, pad 7, `G1_IDENTITY` 209, pad 7, `REVERSED_EVALS` 220 | — | words |
| trace bases | 2000, 10000, 20000, 30000, 41000, 60000 | — | trace only |

**Region placement** (`VerifierMemoryLayout::new`, `layout/memory.rs:581-939`)

| Region | Start | Length | Base-relative in `raised`? |
| --- | --- | --- | --- |
| constructor self-test | `0x80` | `0x300` | yes (SPEC §9.1) |
| transcript buffer | `0x80` | `transcript_words·32` (`abi/proof.rs:310-347`) | yes |
| PCS pairing work area | `0x80` | `0x400`; sub-block 6 prints `0x80`, `0x100`, `0x180` (`kzg/mod.rs:1715-1717`; Nightfall 3400-3410) | yes |
| verifier return, quotient return | `0x80` | 1 word / `(2+nsel)` words | yes |
| accumulator pairing batch | `0x100` | `0x220` | yes (`base + 0x80` reproduces the Pin) |
| final pairing frame | `0x300` | `0x320` | yes (`base + 0x280` reproduces the Pin) |
| key payload (`VK_MPTR`) | `vk_mptr` ≥ `static_working_memory_size_for_meta` (`vk.rs:395-425`): max of `0x80 + transcript·32`, `0x80 + 32·32`, `0x300 + 25·32 = 0x620`, `0x80 + 32`, `0x80 + (2+nsel)·32` | `vk.len()` | the bound must use the base; the literals in `vk.rs:395-425` do not |
| `scalar_inv` frame | `vk_mptr - 0x100` | `0xc0` | follows `VK_MPTR`; sits in the dead transcript buffer |
| challenges, then theta | `round_up(vk_mptr + vk.len())`, then `+ challenges·32` | — | follows |
| windows, `Q_EVAL_CPTR`, `G1_IDENTITY`, decoded evals | theta + words | from PCS requirements | follows |
| commitment bases (advice, lookup m, perm z, lookup helper, lookup z, trash, quotient limb) | after evals, cumulative, 4 words each | — | follows |
| constructor G1MSM self-test input | `after_comms` | max of 5 users | follows |
| `selector_acc` | `after_comms` | `nsel` words | follows (F2) |
| batch-invert work area | `selector_acc` | `0xc0 + (inputs-2)·32` (`memory.rs:1041-1061`) | follows |
| quotient state, then stack | `selector_acc + nsel·32` | 2 + powers; `max(stack, 0xc0)` | follows |
| PCS source table, q_com trace, final MSM | `quotient_tmp` (each in its own phase) | per PCS | follows |
| accumulator MSM work area | `max(after_comms, 0x7000)` | — | absolute floor |
| `trace_u256` | after the end of all regions | — | trace |

`validate` (`memory.rs:942-1026`) checks the fixed low addresses, `scalar_inv = vk - 0x100`, the
window capacities, and `map.validate`: nothing in `[0, 0x80)`, alignment, no overlap inside one
phase or with a permanent region. The batch frame `[0x100, 0x320)` and the final frame
`[0x300, 0x620)` share 0x20 bytes. That is allowed only because they are in different phases.

**Literal addresses in emitted text that depend on the base**: `scalar_inv` (`p := 0x2600` in the
Nightfall file, from `memory.scalar_inv_scratch_mptr`); PCS sub-block 6 work area; batch-frame
offsets; `ec_pairing` frame; `Constants.sol` (`TRANSCRIPT_MPTR`, `RETURN_MPTR`,
`QUOTIENT_RETURN_MPTR`); the comments `Halo2Verifier.sol:53-59` and `:96-99` ("scratch starts at
0x80"). Every address above `VK_MPTR` moves when `VK_MPTR` moves. That includes the literal
addresses printed in PCS, quotient and native Yul, and those inside the bytecode (§8).

**What stays fixed**: the key contract's construction buffer at `0x80`
(`VkConstructorMemoryLayout`, `memory.rs:525-552`); calldata offsets; the absolute floor `0x7000`
(inferred safe: it is a floor).

**Comparison with `origin/misc-fixes`** (read only through `git show`/`git diff`):
`LOW_MEMORY_SCRATCH_START = 0x1000`; `VK_CONSTRUCTOR_PAYLOAD_START = 0x80`;
`PAIRING_BATCH_PTR = LOW_MEMORY_SCRATCH_START` (base + 0);
`FINAL_PAIRING_SCRATCH_START = PAIRING_BATCH_PTR + PAIRING_BATCH_HASH_BYTES` with
`HASH_BYTES = 2·32 + 4·128` (the batch hash also covers `vk_digest`), which is base + `0x240`. It
also removes header slot 11 (11 scalars), adds exact `staticcall` gas, and adds typed errors such
as `MemoryLayoutViolated`. So it is not a pure base move. **Decision for the porters:** `raised`
built as "the Pin with every low address moved by the same amount" gives batch = base + `0x80` and
final = base + `0x280`. That differs from misc-fixes (base + 0, base + `0x240`).

## 7. Key contract payload

| Section | Words | Source | Read by the verifier as |
| --- | --- | --- | --- |
| Header | 32 | `generate_base_vk` (`vk.rs:32-174`), names from string literals (`vk.rs:81-139`) | `VK_MPTR + i` constants (`Constants.sol`) |
| Quotient constants | `quotient_const_words` (reserved by the fixpoint) | `QuotientProgramBuild.consts`, insertion order | `q_const_mptr = vk_mptr + const_offset_words` |
| Quotient program | `quotient_program_words` | `PackedProgramCodec::encode_words` (`vk_payload.rs:206-210`): big-endian, last word zero-padded | `q_program_mptr`, `q_end = q_program_mptr + len` |
| Fixed commitments | 4 per column | `g1_to_u256s` | `fixed_comm_mptr_byte = vk_mptr + constants·32` (`artifacts.rs:138`) |
| Permutation commitments | 4 per column | same | same region, after fixed |

Header words: 0 `vk_digest` (`transcript_repr`), 1 `num_instances`, 2 `k`, 3 `n_inv`, 4 `omega`,
5 `omega_inv`, 6 `omega_inv^|rotation_last|`, 7 `has_acc`, 8 `acc_offset`, 9 limbs, 10 limb
bits, 11 certificate hash (named `quotient_manifest_hash` in Rust, `QUOTIENT_CERTIFICATE_HASH_MPTR`
in the output), 12–15 G1 generator (D2), 16–23 `params.g2()`, 24–31 `-params.s_g2()`.

`VkPayloadLayout::for_vk` (`vk_payload.rs:76-94`) reserves the five sections in that order and
checks that they are contiguous (`:175-195`). The deployed runtime is `0xfe ‖ payload`
(`models.rs:259-352`). The verifier checks `extcodesize == EXPECTED_VK_LENGTH` and
`extcodehash == CODEHASH_WORD`, copies with `extcodecopy(vk, VK_MPTR, 0x01, EXPECTED_VK_PAYLOAD_LENGTH)`
(`VkLoading.yul:67-74`), then compares the instance count, `k`, the accumulator fields and the
certificate hash with generated constants (`:82-89`).

Fixpoint (`vk.rs:182-304`): up to 8 rounds that reserve zeroed constant and program words, fill
them, rebuild, and assert that the bytecode did not change. Then
`meta_data_for_stable_static_layout` iterates `vk_mptr` at most 3 times and panics after that
(`vk.rs:363-379`). That is C3 in the register.

Nightfall key (inferred arithmetic): payload 17,056 bytes = 533 words; constants at word 32
(`0x2b00 = 0x2700 + 0x400`); program at word 210 (`0x4140`), so 178 constant words; program
`0x11cf` bytes = 143 words; that leaves 180 words = 45 commitments (18 permutation, so 27 fixed).

Key template text: `mstore(add(payload, <32·i | hex_padded(4)>), <word | hex_padded(64)>) // name`.
Commitments are written as four words with `.x_hi/.x_lo/.y_hi/.y_lo` comments.

## 8. Quotient interpreter

**Instruction set** (`vm/mod.rs:563-612`; table `QUOTIENT_OPCODE_TABLE` `:676-866`). All operands
are big-endian. "Stack" is the change in depth with `q_top` included.

| Op | Name | Operands (bytes) | Stack |
| --- | --- | --- | --- |
| `0x01` / `0x09` | push const | u16 / u8 slot | +1 |
| `0x02` / `0x05` | push mem | u32 / u16 absolute address | +1 |
| `0x03` | push mem token | u8 token | +1 |
| `0x04` | push mem token + offset | u8 token, u32 offset | +1 |
| `0x06`, `0x07` | add, mul | — | −1 |
| `0x08` | neg | — | 0 |
| `0x0a` | fold main: `A = A·y + top` | — | needs exactly 1, leaves 0 |
| `0x0b` | fold selector | u24 = `idx<<16 \| gap`: `A·=y`; bucket `= bucket·y^gap + v` | needs exactly 1, leaves 0 |
| `0x0c`/`0x0d`, `0x0e`/`0x0f` | add/mul const | u8 / u16 slot | 0 |
| `0x10`, `0x11` | add/mul mem | u16 | 0 |
| `0x12` | `top += m[a]·m[b]·c` | u16 a, u16 b, u8 c | 0 |
| `0x13` | `top += c·m[p]` | u16 p, u8 c | 0 |
| `0x14` | `top += m[a]·m[b]` | u16, u16 | 0 |
| `0x15`, `0x16` | runs of `0x12`, `0x13` | u16 count, then items | 0 |
| `0x22` | affine sum | u16 lin count, u16 product count, lin items (3 bytes), then product items (5 bytes) | 0 |
| `0x1c` | LIN7 | 7 × (u8 const, u16 ptr) | +1 |
| `0x1d` | BILIN7_ROW | u16 lhs, 7 × 3 bytes | +1 |
| `0x1e` | BILIN7_PAIRWISE | u16, u16, 13 × u8 const | +1 |
| `0x21` | MODARITH7 | u8 flags (bit 0: u16 cond; bit 1: u8 const seed), 5 u8 counts, then blocks; product item is u8 const, u16, u16 (byte order differs from `0x12`) | +1 |
| `0x20` | POW5 | — | 0 |
| `0x19`, `0x1f` | native permutation, native lookup | — | needs 0 |
| `0x1b` | native identity | u16 index | needs 0 |
| `0x1a`, `0x17`, `0x18` | reserved (`vm/mod.rs:560-562`) | — | — |

Memory tokens (`:604-612`): 1 `L_0`, 2 `L_LAST`, 3 `L_BLIND`, 4 `BETA`, 5 `GAMMA`, 6 `X`,
7 `THETA`, 8 `TRASH_CHALLENGE`, 9 `INSTANCE_EVAL`.

**Compiler passes**

| # | Pass | Where | Notes |
| --- | --- | --- | --- |
| 1 | Split identities: gates, permutation, lookup, trash | `quotient_identity_parts` (`quotient.rs:739-904`) | Gate identities are typed from `Expression` (`:922-928`). Permutation, lookup and trash identities are Yul text from `Evaluator`, parsed back by `QuotientProgramBuilder::assignment`/`parse_expr` (`vm/mod.rs:1235-1278`); this is D1 in the register |
| 2 | Selector fold plan | `selector_fold_plan` (`quotient.rs:291-358`) | gaps between selector positions, tail exponents, `max_power` |
| 3 | Choose the form of each identity | `quotient_program_plan` (`:361-461`) | first `min(4, gates)` inline; up to 4 native gates by knapsack (`:463-594`); native permutation if `num_permutation_zs > 0`; native lookup if `num_lookups > 0`; trash as a structured tail if trashcans |
| 4 | Emit bytecode | `build_quotient_program_items` (`:1901-1926`) → `identity_expr` (`vm/mod.rs:1116-1132`) | resets the variables and stack depth per identity; asserts an empty stack after the fold |
| 5 | Pick patterns, in this order | `emit_expr` (`vm/mod.rs:1285-1346`) | `pow5`, `modarith7`, limb shape, limb decomposition, then generic with fused add-product and accumulator-leaf peepholes |
| 6 | Compact runs | `compact_quotient_runs` (`:1831-1906`) | mixed `0x12`/`0x13` run with ≥4 terms becomes `0x22` (lin terms first, then products); homogeneous run with ≥4 becomes `0x15`/`0x16` |
| 7 | Validate offline | `validate_quotient_program` (`:1955-2207`) | opcode known, length in bounds, token valid, stack effects, no leak; checks max stack equals the builder's count (`:1214-1219`) |
| 8 | Collect usage | `quotient_program_usage` (`:1922-1948`) | sorted lists of used ops and tokens; they become the template flags (`quotient.rs:194-245`) |
| 9 | Store and certify | `PackedProgramCodec` and certificate hash (`diagnostics.rs:165-249`) | the hash covers counts, selector columns and tails, bytecode hash, constants hash, per-entry source, target, gap, execution kind, and the canonical expression encoding |

**Encoding choices the compiler makes** (each is a **Choice function**): u8 rather than u16
constant slot when the slot is below 256 (`:1567-1576`); u16 rather than u32 memory address
(`:1579-1587`); accumulator-leaf ops when one side is a constant or a u16 address (`:1679-1744`);
fused add-product forms (`:1590-1671`, u16 addresses and u8-slot constants only); run and affine
compaction (`:1831-1906`); `POW5`; the four limb shapes (`:2625-3502`, which need u16 addresses
spaced 32 bytes apart); the constant table in first-use order, with prediction that does not
change the table on failure (`:1786-1827`); inline prefix of 4 (`config.rs:12`); native gates up
to 4 under a byte budget (`config.rs:19`; `quotient.rs:497-594`); `limb_vm_ops = true`
(`config.rs:27`); only used switch arms printed; a `y^i` power table when `max_power > 0`;
`specialize_limb7_chains` rewrites native and inline Yul text into `q_limb7` calls
(`quotient.rs:1146-1275`).

**Interpreter template** (`QuotientNumeratorBlock.yul`). Registers: `q_pc`, `q_end`, `q_sp`
(spilled stack at `program.stack_mptr`), `q_top`, `q_has_top`. The state slots are at
`quotient_tmp_mptr`: accumulator, trace id, then `y^i` table (`quotient.rs:44-56`). The native
permutation and lookup callbacks use the stack base as their own work area (`quotient.rs:1373-1378`,
`:1557-1559`), so the stack region is `max(stack, callback)` (`:249-257`). The loop is
`for { } lt(q_pc, q_end) { }` with `q_op := byte(0, mload(q_pc))` (`:343-351`). Unknown op, token
and native index all reach `default { revert(0, 0) }` (`:427`, `:477`, `:1125`, `:1183`). After the
loop it checks `q_pc == q_end` and `!q_has_top`. Inline identities write their value to the stack
base (`eval_scratch_slot = quotient_stack_mptr`, `quotient.rs:1822`).

## 9. Choice functions, ordering and formatting

**Orderings**

| Item | Rule | Where |
| --- | --- | --- |
| Proof commitments | advice by phase, lookup multiplicities, permutation products, per lookup (helpers, accumulator), trash, quotient | `protocol/mod.rs:405-431`; replayed with drift asserts `abi/proof.rs:93-200` |
| Proof evaluations | committed instances, advice, fixed (no simple selectors), permutation common, perm Z (cur, next, last except final), per lookup (m, helpers, z, z_next), trash | `protocol/mod.rs:436-492` |
| PCS queries | advice, committed instance, perm Z, lookups, trash, fixed, permutation common, linearization last | `:498-551` |
| Phase remapping | declaration order inside each phase | `:377-400` |
| Point sets | sorted by (size, first-seen index) | `kzg/mod.rs:397-421` |
| Commitments in a set | insertion order of queries | `kzg/mod.rs:300-389`, `:1002-1005` |
| Rotations | sorted, deduplicated | `kzg/mod.rs:840-843` |
| Simple selectors | sorted column indices | `quotient.rs:771-772`, `protocol/mod.rs:371-372` (`BTreeSet`) |
| Accumulator fixed bases | by name string | `artifacts.rs:187` (F8) |
| Native-gate budget ranking | VM bytes descending, then gate index | `quotient.rs:512-514` |
| Knapsack tie-break | gas saved, then fewer bytes, fewer gates, then lexicographic indices | `quotient.rs:580-594` |
| Quotient constants | first use | `vm/mod.rs:1786-1796` |
| Used ops / tokens | sorted | `vm/mod.rs:1943-1947` |
| Limb bases, grouped terms | sorted by address | `vm/mod.rs:2816-2818`, `:3130`, `:3339`, `:3502-3516` |
| Yul locals | `var{N}` with the counter reset per identity; column values named `{prefix}_{col}[_prev_k\|_next_k]` | `yul_emit.rs:1124-1129`, `:1141-1147` |
| Expression reuse | `var_cache` keyed by the printed expression | `yul_emit.rs:1113-1122` |

**Determinism.** The `HashMap`/`HashSet` sites are `quotient.rs:311`, `:321`, `:395`, `:464`
and `:1148`; `yul_emit.rs:57`; `vm/mod.rs:1078-1079`, `:1811`, `:2678`, `:2862`, `:3206`, `:3286`,
`:3329`, `:3379` and `:3502`; `encoding/mod.rs:235-260`. Every read site is either a `get` or
`contains`, or it collects and then sorts (`:3339`, `:3513`). The `HashSet` built in
`native_gate_indices` is used only for `contains` (`quotient.rs:386`, `:392`). No iteration-order
dependence was found. The `Data` maps were checked in `kzg/mod.rs` and at `quotient.rs:1402`; their
uses in `yul_emit.rs` were not checked line by line.

**Number formatting**: five printers, and the same value can print differently at different
sites.

| Printer | Rule | Used by |
| --- | --- | --- |
| filter `hex` (`models.rs:904-927`) | lowercase, `0x0` prefix when the digit count is odd (`0x780` → `0x0780`, `0` → `0x00`) | template files |
| filter `hex_padded(n)` | `0x` + zero-padded to `n` digits; its `"0x0"` branch is dead for `n ≥ 2` (`:921`) | VK pin constants, key contract words, `NUM_INSTANCE_CPTR` |
| `Value`/`Ptr` `Display` (`encoding/mod.rs:625-649`) | even digit count; negative as `sub(0, 0x..)`; symbols as `name`, `add(name, 0x..)` | `Constants.sol` slot constants, eval and commitment references |
| Rust `{:#x}` | shortest, odd counts allowed (`0x780`) | every line built in `kzg/mod.rs` and `quotient.rs` |
| `u256_string` (`vm/mod.rs:3582-3588`, duplicated in `yul_emit.rs:1133-1139`) | shortest hex; `0x0` for zero | constants in identity Yul, `delta` |
| decimal `{}` | — | `EXPECTED_VK_PAYLOAD_LENGTH`, loop bounds such as `lt(q_y_power_i, 49)`, `q_perm_num_cols`, fold-advance counts, `TRUNC_MASK_128` is a literal string (`kzg/mod.rs:819`) |

Whether ruint's `U256` `LowerHex` honours a width argument was not checked (ruint was not read).
`hex_padded` depends on it.

**Whitespace.** `{%-` trims the whitespace before a tag. An included partial gets the include
tag's indentation on its first line only: Nightfall line 317 has 16 spaces where
`AssemblyHelpers.yul:1` has 12. A closing brace can join the next partial's first comment
(Nightfall line 1335, `}            // ====`). `AccumulatorHelpers.yul:129` and `:161` use
`{% if … -%}` / `{%- else -%}`, which trim differently from the `{%- if` used elsewhere. Lines
built in Rust carry their own leading spaces inside the string (for example `"    p := add(p, …)"`,
`kzg/mod.rs:984`). The PCS template adds the block indentation around them.

## 10. Options and cargo features

| Option | Where | What changes in the text | v1 |
| --- | --- | --- | --- |
| `RenderVk::{Embedded, Separate}` | `api.rs:437-443` | key pin constants, `AUTHORIZED_VK`, constructor, `VkLoading` variant, the key contract is rendered | `Separate` |
| `RenderQuotient::{Inline, ExternalPinned{runtime_len, codehash}}` | `api.rs:447-458` | `Halo2QuotientEvaluator.sol` rendered **only** with `ExternalPinned` (`builder/render.rs:46-48`); external branch of `QuotientAndLinearization.yul:1-46`; `quotientEvaluator` immutable | `Inline` |
| `RenderDiagnostics{trace, gas_checkpoints}` | `api.rs:462-478`; **default reads cargo features** | `view`, helpers, trace and gas lines in every block, PCS trace sub-block (`kzg/mod.rs:908-937`, `:1159-1283`) | both `false`, passed explicitly |
| `GeneratorConfig.accumulator: None / PointAndScalar / PointPair` | `api.rs:45-112`, `:408-432` | accumulator helpers, `VkLoading` call, batch block, header words 7–10, fixed-base list | free: none, point-and-scalar, point-pair |
| `num_instances`, `num_committed_instances` | `api.rs:408-432` | instance loops, header, `NUM_INSTANCE_CPTR` | input |
| feature `truncated-challenges` | `Cargo.toml:73-76`; read at `artifacts.rs:275`, `:113-119` | `x3` mask, masked `x1` powers (`kzg/mod.rs:986-990`), `x4` powers (`:1556-1570`) | free option (F12) |
| feature `rust-verifier-trace` | `Cargo.toml` | implies truncation | off |
| feature `outer-fewer-point-sets` | `Cargo.toml:82`; `vk.rs:337` | dummy queries, so the number of evals and point sets (F13) | not fixed by the brief; to decide |
| feature `in-circuit-fewer-point-sets` | `Cargo.toml` | proof-system side; effect on the text not read | to decide |
| feature `outer-single-h-commitment` | `Cargo.toml:87`; `protocol/mod.rs:348-352` | `num_quotients = 1` instead of `degree - 1` | not fixed; the Nightfall file has 4 limbs, so off there (inferred) |
| feature `evm` | `Cargo.toml` | test harness only | — |
| `config.rs` constants | `:12`, `:19`, `:27` | inline count 4, native gates 4, limb ops on | constants, not options |

The Nightfall file was built with truncation on (`and(mload(X3_MPTR), 0xff…ff)` at line 1186;
`x4_pow_full` at line 3197).

## 11. Checks the generator makes

**Error variants** (`api.rs:557-597`)

| Variant | Raised at | Condition |
| --- | --- | --- |
| `NoAdviceColumns` | `builder/api.rs:38-40` | no advice column |
| `UnsupportedInstanceColumnShape` | `builder/api.rs:86-114` | not exactly 1 committed and 1 non-committed instance column |
| `RotatedInstanceQuery` | `builder/api.rs:57-67` | an instance query with a rotation |
| `UnsupportedAccumulatorEncoding{reason}` | `api.rs:166-194`, `:198-213`, `:222-239` | limbs ≠ 7 or bits ≠ 56; `offset + payload > num_instances`; point-pair with a tail; tail not 0 and not equal to `1 + fixed + permutation` |
| `Planning{stage, message}` | `calldata.rs:122` only | calldata encoding (off-chain) |
| `Render{artifact}` | `builder/render.rs` | Askama failure |
| `Repack` | repack path | off-chain |

`Halo2VerifierBuilder::new` turns any of these into a panic (`builder/api.rs:21-28`).

**Panics during planning and rendering**

| Where | What |
| --- | --- |
| `protocol/mod.rs:613` → `validate` `:685-910` | selector count; quotient count; group sums; non-quotient count; no simple-selector evals; `3z-1` perm evals; lookup eval count; linearization last; every advice column opened; PCS coverage of lookups, permutation sets and trash; trace ids; PCS = evals + 1; committed-instance columns in range |
| `abi/proof.rs:103-110`, `:196-200` | proof read order drift; full consumption |
| `vk.rs:182-304`, `:363-379` | bytecode stable after the fixpoint; `vk_mptr` converges in 3 rounds |
| `plan.rs:241-307`, `:311-388` | protocol, `memory.validate`, absorbed-G1 coverage (`kzg/mod.rs:602-619`), PCS drift (F4), program length, constants and program within reservation, stack and state slots, selector fold, certificate hash |
| `quotient.rs:160-167`, `:458-459`, `:762-766`, `:876-895` | reservations; execution manifest; gate counts align; identity counts match the protocol |
| `vm/mod.rs:1131`, `:1143-1151`, `:1168-1204`, `:1214-1219`, `:1236-1277`, `:1765-1796` | stack leak; selector index ≤ 255, gap ≤ 65535; empty stack at callbacks; validator; unsupported Yul syntax; underflow; u16/u24 overflow; more than 65,536 constants |
| `kzg/mod.rs` (`construct_intermediate_sets_impl` `:300-389`; `:1262-1265`; `:1671-1674`) | conflicting evals for one (commitment, rotation); MSM term counts |
| `artifacts.rs:82-90`, `:286`; `models.rs:727-840` | evaluator present iff external; `validate_layout` |

**Assumed, not checked**
- `omega` has order `2^k` (PLAN decision 37 adds the check to `gen`).
- The points in one set are distinct and `x3` differs from them, so `dx_j` and `lbasis_j` are
  nonzero (`kzg/mod.rs:1399-1406`, comment only).
- `cs.degree() ≥ 3`: `permutation_chunk_len = degree - 2` and the `div_ceil` that follows would
  panic (`protocol/mod.rs:334-338`). Inferred to hold for every Midnight circuit.
- QVM operand ranges: the validator does not check constant slot < table length, native index <
  native count, or that memory operands lie in the **Layout** (§13 H7).
- Memory operands fit in u32 (`QuotientMem::Literal(u32)`, `vm/mod.rs:1579-1587`; how
  `parse_mem` behaves above `2^32` was not read).
- Two negative rotations (F5) and the G1 generator (D2) are already in the register.

## 12. Vertical-slice candidates

Each has its template or emitter text, its parameters, and the matching Nightfall text.

**a. Calldata read loop (user phase)** — `TranscriptProofParser.yul:110-120`; parameters
`phase.advice_bytes` (`hex`), `g1_bytes`; uses `common_uncompressed_g1`.
```
template:  for { let end := add(proof_cptr, {{ phase.advice_bytes|hex() }}) }
               lt(proof_cptr, end)
               {} {
               buf_len := common_uncompressed_g1(buf_len, proof_cptr)
               calldatacopy(advice_walk, proof_cptr, {{ template_constants.g1_bytes|hex() }})
               advice_walk := add(advice_walk, {{ template_constants.g1_bytes|hex() }})
               proof_cptr := add(proof_cptr, {{ template_constants.g1_bytes|hex() }})
           }
Nightfall: for { let end := add(proof_cptr, 0x0780) }      (lines 996-1004; 15 commitments)
               ... calldatacopy(advice_walk, proof_cptr, 0x80) ...
```
The template's comment lines and the `{%- if self.trace %}` lines are not shown. In v1 they print
nothing.

**b. Squeeze** — call `buf_len := squeeze_to(buf_len, THETA_MPTR)` (Nightfall 1011). Helper
`AssemblyHelpers.yul:101-109`, matched by Nightfall 417-426:
```
function squeeze_to(buf_len, mptr) -> ret {
    let h0 := keccak256(TRANSCRIPT_MPTR, sub(buf_len, TRANSCRIPT_MPTR))
    mstore(TRANSCRIPT_MPTR, h0)
    let r := FR_MODULUS
    mstore(mptr, mod(h0, r))
    ret := add(TRANSCRIPT_MPTR, 32)
}
```
No parameters except the target slot. The decimal `32` is template text.

**c. Straight-line arithmetic: `x4` powers and `v`** — `kzg/mod.rs:1556-1582`; parameters
`n_sets`, truncation, `TRUNC_MASK_128`. Nightfall 3197-3212 (5 sets, truncated):
```
let x4_pow_full := 1
x4_pow_full := mulmod(x4_pow_full, x4, r)
let x4_pow_1 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
...                                              (repeated to x4_pow_5)
let v := calldataload(Q_EVAL_CPTR)
v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x20)), x4_pow_1, r), r)
...
v := addmod(v, mulmod(mload(F_EVAL_MPTR), x4_pow_5, r), r)
```
A good first slice: no loops, no addresses, and one **Choice function** (truncation).

**d. `scalar_inv`** — `AssemblyHelpers.yul:6-22`; parameters
`memory.scalar_inv_scratch_mptr` (`hex`) and the six modexp offsets (`hex`). Nightfall 322-338
prints `let p := 0x2600` (`VK_MPTR 0x2700 - 0x100`) and `add(p, 0x00)` (the `hex` filter turns 0
into `0x00`). The call sites are emitted by Rust: `let dx0_inv := scalar_inv(dx0)`
(`kzg/mod.rs:1366`; Nightfall 3181) and `let bq := scalar_inv(bp_{n-1})` (`:1455`).

## 13. Defects and hazards (candidates for the bug register)

None of these repeats an entry already in `docs/contract-improvements.md`. Confidence: high =
read and traced; medium = read, effect inferred.

| Id | Item | Evidence | Why it matters | Confidence |
| --- | --- | --- | --- | --- |
| H1 | Two low addresses are not written from the base: the final pairing frame start is the size constant `PAIRING_TWO_PAIR_BYTES`, and the batch frame start is the literal `0x100`. `static_working_memory_size_for_meta` also hard-codes `0x80` and `0x300` | `layout/mod.rs:92`, `:147`; `vk.rs:395-425` | Moving `LOW_MEMORY_SCRATCH_START` alone would leave both frames inside Solidity's area in `raised` mode; misc-fixes rewrote them with different offsets (§6) | high |
| H2 | The batch frame `[0x100, 0x320)` and the final pairing frame `[0x300, 0x620)` share `0x20` bytes; the batch length is defined as `0x300 - 0x100 + 0x20` | `layout/memory.rs:42-43` | Correct only while the two run in sequence; a **Layout** port must keep them in different phases or separate them (C2 lists the regions but not this overlap) | high |
| H3 | The accumulator decode helpers are printed when there is no accumulator | `AccumulatorHelpers.yul:35-212` (outside the `:214` guard) | Dead code in the output; solc probably drops unused functions (inferred); extra **Block family** text to reproduce | high |
| H4 | An unreachable branch uses an undefined Yul name `rhs_scalar_ptr` | `AccumulatorHelpers.yul:375`; unreachable because point-pair forbids a tail (`api.rs:198-213`) | If the guard in `api.rs` changes, the output stops compiling | high |
| H5 | The direct quotient branch (`when None`) cannot be reached at the Pin, and `eval_numer_computations` is always empty | `QuotientNumeratorBlock.yul:1229-1273`; `quotient.rs:1840`; `artifacts.rs:61`, `plan.rs:82` | Do not port; it still references `fr_delta` and the old evaluator | high |
| H6 | The arms for `0x19`, `0x1f` and `0x1b` are printed only if the op is used **and** the callback text is non-empty | `QuotientNumeratorBlock.yul:1047`, `:1073`, `:1098` | If the two ever disagree, every proof reverts at the default arm. Cannot happen at the Pin (inferred from `quotient.rs:1854-1881`) | medium |
| H7 | The offline validator does not check operand ranges: constant slot vs table length, native index vs count, memory operands vs the **Layout** | `vm/mod.rs:1955-2207` | An out-of-range constant slot reads another key word without error; native index → runtime revert (`:1125`). C6 covers only the stack | high |
| H8 | Bytecode, certificate hash and key payload contain absolute memory addresses | `vm/mod.rs:1579-1587`, `:1610-1626`; `diagnostics.rs:324-330` | `raised` changes the key contract, its codehash and the certificate. An address ≥ `0x10000` also switches u16 → u32 opcodes and disables the fused and limb forms, which changes gas. **Byte identity** between modes cannot cover the key contract | high |
| H9 | Helper inclusion is decided by searching emitted text for `"q_pow5("`, `"q_limb7("`, `"q_limb7_wide("` | `quotient.rs:93-118` | A comment or name containing the string would include a helper; the port should carry the flag as data. D3 covers the native-gate choice only | high |
| H10 | Five number printers disagree on the same value (`0x780` vs `0x0780`) | §9; `models.rs:904-927`, `encoding/mod.rs:625-649`, `kzg/mod.rs` `{:#x}` | **Byte identity** needs the right printer at every site | high |
| H11 | Include whitespace: an included partial's first line takes the include tag's indentation; braces join comments | Nightfall 317, 1335 vs `AssemblyHelpers.yul:1` | **Byte identity** hazard for the printer | medium (Nightfall file, near the Pin) |
| H12 | Emitted comments that are or will be wrong: "scratch starts at 0x80" (`Halo2Verifier.sol:53-59`, `:96-99`), wrong in `raised`; the opcode summary says `0x17/0x18 reserved` (`QuotientNumeratorBlock.yul:178`; Nightfall 1595) while the code reserves `0x1a` (`vm/mod.rs:560-562`); "the memory planner keeps the hot quotient frame below 64 KiB" (`:490-491`; Nightfall 1620-1621), which the compiler does not enforce (it switches to u32); a template comment cites the stale path `src/codegen/quotient/mod.rs` (`:194`, template-only `{# #}` comment, not printed) | as given | Misleading for auditors; the `raised` port must change the first one | high |
| H13 | `TRACE_U256_MPTR` and `QUOTIENT_RETURN_MPTR` are printed in production builds | `Constants.sol:142`, `:144` | Unused constants; `TRACE_U256_MPTR` points past every region | high |
| H14 | `RenderDiagnostics::default()` reads cargo features | `api.rs:462-478` | A build with `solidity-trace` enabled prints trace code (and drops `view`) unless the caller overrides it. Same class as F12, but a different switch | high |
| H15 | `ACC_MSM_MIN_SCRATCH_BYTES` is an absolute address (`0x7000`) named as a size | `layout/mod.rs:82`; `memory.rs` (`acc_msm_scratch = max(after_comms, 0x7000)`) | Easy to port as a length; in `raised` it stays absolute | high |
| H16 | SPEC §6 errors (listed under §4 above) | `formal/docs/SPEC.md` §6 | Block contracts written from §6 would miss 6 tests of `success` and the conditional mask | high |
| H17 | `degree - 2` then `div_ceil` with no guard | `protocol/mod.rs:334-338` | Panic instead of an error for degree ≤ 2 with a permutation; inferred unreachable | medium |

## 14. Size of the port

Rust lines exclude test modules where their start was seen; the Lean estimates are inferred.

| Component (Lean module) | Rust source | Rust lines | Lean estimate | What is hard |
| --- | --- | --- | --- | --- |
| `Gen/Input` + checks | `api.rs`, `builder/*`, `lib.rs` | ~900 | 350 | accumulator encoding rules |
| `Gen/Plan/Protocol` | `protocol/mod.rs` (~910), `encoding/mod.rs` (~920) | ~1,830 | 900 | the validate list; phase remapping |
| `Gen/Plan/ProofLayout` | `abi/proof.rs` (~390) | ~390 | 250 | transcript buffer bound |
| `Gen/Plan/Opening` + `Ir/Blocks/Opening` | `kzg/mod.rs` (~1,780) | ~1,780 | 1,300 | set construction; rolled vs unrolled; 6 sub-blocks as Rust strings, now as IR values |
| `Gen/Plan/Quotient` + `Ir/Blocks/Quotient` | `quotient.rs`, `yul_emit.rs`, `diagnostics.rs` (hash part), `config.rs` | ~3,300 | 2,300 | replacing text emit-and-parse with typed values (D1) while keeping byte identity of inline and native Yul; knapsack scores computed from text lengths |
| `Ir/Qvm/Instr`, `Gen/Plan/QvmCompile` | `vm/mod.rs` | ~3,700 | 2,500 | four limb-shape recognisers and `MODARITH7` (`:2625-3502`); compaction; validator |
| `Gen/Plan/MemLayout` | `layout/memory.rs`, `layout/mod.rs`, `vk.rs` (part) | ~2,300 | 1,200 | two fixpoints (C3); phases; base-relative rewrite (H1, H2) |
| `Gen/Plan/VkPayload` | `vk_payload.rs`, `vk.rs` (part) | ~450 | 250 | header order; certificate hash |
| `Ir/Blocks/*` (template families) + `Ir/Helpers` | 17 template files | 3,538 | 2,500 | AccumulatorHelpers branches; 30 interpreter arms; comments kept for byte identity |
| `Cst` + `Print` | filters in `models.rs`, Askama whitespace | ~300 | 600 | five number printers; include indentation (H10, H11) |
| `Gen/Main` | `plan.rs`, `artifacts.rs`, `builder/render.rs`, `models.rs` (model) | ~1,700 | 700 | — |
| **Total** | | **~16,700** | **~12,850** | PLAN §5.9 budgets 8,000 for `Gen/Plan` and 800 for the printer; this estimate is about 9,500 for `Gen/Plan` and 3,100 for blocks and printer |

## Not read or not determined

- `templates/contracts/Halo2QuotientEvaluator.sol` (not v1).
- `kzg/mod.rs` `:1-300` was read only in outline for the set-building helpers outside
  `construct_intermediate_sets_impl`; the test module `:1779-2077` was not read.
- `vm/mod.rs`: the bodies of the limb and `MODARITH7` recognisers (`:2625-3502`), the
  `QUOTIENT_OPCODE_TABLE` rows (`:676-866`), and `parse_mem`/`mem_token` (`:3545-3624`) were read
  only in outline. The opcode byte lengths in §8 come from the template and the validator.
- `yul_emit.rs`: the bodies of `gate_computations_tagged`, `lookup_computations` and
  `lookup_shared_prefix_f_plus_beta`, and how it uses the `Data` maps, beyond the naming and
  sum-term code.
- `diagnostics.rs` `:1-165` (manifests, eval counts); `calldata.rs` and `builder/repack.rs`
  bodies; `evm.rs` beyond the solc flags.
- `encoding/mod.rs` `Data` construction (`:235-480`), apart from the eval-pointer order.
- Whether ruint's `U256` `LowerHex` honours width padding (affects `hex_padded`).
- The exact line ranges of transcript blocks 9 and 11 in the template (marked inferred in §4).
- Which `in-circuit-fewer-point-sets` / `outer-fewer-point-sets` setting the Nightfall file used.
- Whether the Nightfall file was generated at exactly the Pin; every Nightfall line number and
  size in this file may differ from the Pin's output.
- solc's handling of the unused helpers (H3) and constants (H13) was not checked; no build was run.
