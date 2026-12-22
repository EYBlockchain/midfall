<!-- Filed 2026-12-22. Report of a read-only analysis by a sub-agent (Opus 5.6) of the Rust
quotient compiler at the pin. Every claim is "read in code"; nothing was built or run. The
coordinator read sections 10 and 11, checked finding 1's code shape and confirmed finding 4 on
the deployed program; the rest is not independently checked. Decisions taken from it are in
PLAN.md section 3 and ADR 0008. -->

# The quotient compiler: inventory for a Lean port and a correctness proof

Read-only analysis at commit `33281c58`. No build or test was run; every statement about behaviour comes from reading.

**Path abbreviations** (all under the worktree `/Users/juliencoolen/midfall/.claude/worktrees/lean4-solidity-formal-verify-5151dc`):

| Short | File | Lines |
|---|---|---|
| `q` | `proofs/solidity-verifier/src/lowering/quotient.rs` | 1,927 |
| `vm` | `proofs/solidity-verifier/src/lowering/quotient_numerator/vm/mod.rs` | 3,796 |
| `ye` | `proofs/solidity-verifier/src/lowering/quotient_numerator/yul_emit.rs` | 1,161 |
| `diag` | `proofs/solidity-verifier/src/lowering/diagnostics.rs` | 442 |
| `vk`, `plan` | `.../src/lowering/vk.rs`, `.../src/lowering/plan.rs` | |
| `tpl` | `proofs/solidity-verifier/templates/partials/quotient_numerator/QuotientNumeratorBlock.yul` | 1,275 |
| `help` | same directory, `QuotientHelpers.yul` | 71 |
| `ref` | `proofs/src/plonk/` | |

**Facts that shape the plan**

1. Only gate identities reach the bytecode compiler. Permutation and lookup are native markers; trash is Yul after the loop (`q:361-461`).
2. The parsed permutation, lookup and trash expressions are never compiled, but they are hashed into the on-chain certificate (`diag:165-250`). They matter for byte identity, not for correctness.
3. Recognition of the foreign-field shapes works on one flattened affine list. One invariant covers all of them.
4. The choice of native gates needs no correctness proof beyond "the indices are valid and order is kept".
5. The deployed program cannot have used the standalone limb opcodes, limb decomposition, `pow5`, the fused product-adds or compaction: each always emits an opcode that is absent from it.

---

## 1. Pipeline

"Pure" means: output depends only on arguments. Builder methods mutate the builder only.

| # | Pass | Entry | Input → output | Pure | Approx. lines |
|---|---|---|---|---|---|
| 0 | Input guards | `src/builder/api.rs:43-69`, `82-113` | constraint system → error or metadata | yes | 60 |
| 1 | Split identities, in order | `quotient_identity_parts` `q:739-904` | constraint system, `Data` → `IdentityParts` (`vm:225-252`) | yes (evaluator has internal caches) | 165 |
| 1a | Gate Yul lines | `gate_computations_tagged` `ye:198-225`, `evaluate` `ye:872-1093` | `Expression` → lines and result name | cache per identity | 250 |
| 1b | Gate typed expression | `quotient_expr_from_plonk_expr` `q:922-928`, `vm:2338-2420` | `Expression` → `QuotientExpr` | yes | 85 |
| 1c | Permutation, lookup, trash lines | `ye:251-399`, `426-619`, `641-710` | constraint system → lines | cache | 420 |
| 1d | Their text parsed back | `quotient_yul_expr` `q:913-919`, `vm:1235-1278`, `3545-3735` | lines → `QuotientExpr` | yes | 240 |
| 2 | Selector fold plan | `selector_fold_plan` `q:291-358` | targets → gaps, tails, maximum power | yes | 70 |
| 3 | Form of each identity | `quotient_program_plan` `q:361-461`; choice `q:464-692` | parts → `ProgramPlan` (`vm:320`) | yes | 330 |
| 4 | Bytecode emission | `build_quotient_program_items` `q:1901-1926`, `identity_expr` `vm:1116-1132`, `emit_expr` `vm:1285-1346` | items → bytes and constants | builder state | 550 |
| 4a | Recognisers | `vm:2574-3542` | `QuotientExpr` → shape | yes | 970 |
| 5 | Run compaction | `compact_quotient_runs` `vm:1831-1906` | bytes → bytes | yes | 76 |
| 6 | Offline validation | `validate_quotient_program` `vm:1955-2207` | bytes → maximum depth or error | yes | 250 |
| 7 | Opcode and token usage | `quotient_program_usage` `vm:1922-1948`, `q:194-245` | bytes → flags | yes | 75 |
| 8 | Work-area sizes | `q:249-272`, `q:1289-1351` | plan → word counts | yes | 90 |
| 9 | Native and inline Yul | `compact_quotient_computation_blocks` `q:1813-1898` | plan, layout → lines | yes | 700 with emitters |
| 10 | Packing and certificate | `PackedProgramCodec` `src/lowering/layout/vk_payload.rs:197-210`; `diag:165-442` | build, plan → words, hash | yes | 300 |
| 11 | Plan checks | `validate_quotient_selector_fold` `plan:311-388`; `validate_execution_manifest` `vm:438-469` | plan → panic or pass | yes | 110 |

**Two callers, one fixpoint.**

- `generate_vk` (`vk:182-304`) loops at most 8 times (`vk:190-216`). Each round builds a layout from the reserved sizes, compiles the program through `compact_quotient_program_for` (`q:122-136`) and accepts when the words fit.
- The fixpoint exists because memory addresses are operands and depend on the program's length. Unused reserved words stay zero.
- It then rebuilds the program and asserts the same bytes and constants (`vk:273-286`), and stores the certificate hash (`vk:287-295`).
- `LoweringPlan::new` (`plan:105-170`) compiles again against the final layout.

**Not to port**

| Kind | Where |
|---|---|
| Test-only in `vm` | `62-65`, `154-161`, `208-221`, `255-278`, `281-293`, `1102-1108`, `2289-2292`, `3737-3796` |
| Test-only elsewhere | `src/lowering/tests.rs` (whole file); `vk_payload.rs:44-46`, `50-53`, `153-162`, `213-233`, `236-end` |
| Not compiler | `vm:163-222` (proof repacking plan) |
| Trace code, active only with the trace flag | `push_quotient_trace` `q:989-1008` and its callers. The trace-id state slot is still reserved (`q:36-56`), so its address offset must be kept |
| Dead template branch | `tpl:1229-1274`; `eval_numer_computations` is always empty (`q:1840`) |
| Manifests | `diag:1-162`, except what the hash uses. Names are not hashed |

`quotient.rs` and `yul_emit.rs` contain no `cfg(test)` code.

---

## 2. Source language

**`Expression<F>`**: `ref circuit.rs:825-848`. Constant, Selector, Fixed, Advice, Instance, Challenge, Negated, Sum, Product, Scaled. The port is `Expression` in `formal/Midfall/Reference/Exec/Circuit.lean:435`, evaluated by `Expression.evaluate` (`:527`).

Constructors simplify a little: addition of 0 and multiplication by 0 or 1 disappear when the expression is built (`circuit.rs:1336-1426`). Negated and Scaled are not simplified.

**`QuotientExpr`**: `vm:949-960`. Const (256-bit word), Mem, Add, Mul, Neg. The memory operand is `Literal u32`, `Token u8` or `TokenOffset` (`vm:1034`).

| Source node | Becomes | Where |
|---|---|---|
| Constant c | `Const c` (canonical) | `vm:2343` |
| Negated, Sum, Product | Neg, Add, Mul | `vm:2338-2359` |
| Scaled(a, c) | `Mul a (Const c)` | `vm:2352-2357` |
| Fixed, simple selector | `Const 1` | `vm:2378` |
| Fixed, advice, challenge | `Mem (Literal ptr)` | `vm:2362-2420` |
| Non-committed instance | `Mem (Token 9)` | `vm:2411-2413` |
| Virtual selector | panic | `vm:2362-2420` |

**Normal forms.** There is no canonical normal form for the whole tree. There are three partial ones, all rebuilt on demand:

| Form | Function | Content |
|---|---|---|
| Affine list | `collect_quotient_affine_terms` `vm:3014-3058` | a constant and an ordered list of (coefficient, non-additive term) |
| Affine list without constant | `collect_quotient_sum_terms` `vm:3065-3107` | same; fails on a nonzero constant |
| Product | `quotient_product_mem_factors` `vm:3473-3490`; `collect_product_expr_factors` `vm:2592` | coefficient and memory pointers; or factors in tree order |

The affine walk does not distribute products of sums. A product with a constant on either side is pushed into the coefficient.

A second, independent affine walk exists for Yul text on the original `Expression`: `collect_sum_terms` (`ye:932-954`).

**Identity order.** The reference (`ref mod.rs:488-608`) and the compiler (`vm:244-252`) agree:

| Block | Reference | Compiler |
|---|---|---|
| Gates, then polynomials within a gate | `mod.rs:525-551` | `ye:198-225` for lines, `q:754-760` for expressions |
| Permutation: first, last, continuity, products per set | `permutation.rs:187-282` | `ye:251-399`; executed `q:1358-1534` |
| Lookups: boundary, helpers, accumulator | `logup.rs:400` onward | `ye:426-619`; executed `q:1542-1755` |
| Trash | `trash.rs:58-88` | `ye:641-710`; executed `q:1762-1806` |

The tag is the first simple selector of the gate, in both (`mod.rs:543-547`; `ye:198-225`). Permutation, lookup and trash identities are tagged None, meaning the main accumulator.

---

## 3. Target language

31 opcodes; table at `vm:676-865`, constants `vm:563-593`. Operands are big-endian. "Δ" is the change in depth, cached top included.

| Op | Name | Operands | Δ | Meaning (mod r) | Emitted at (`vm`) | `tpl` lines | Fused |
|---|---|---|---|---|---|---|---|
| 01 | push_const | u16 slot | +1 | push c | 1573 | 352-369 | |
| 02 | push_mem_literal | u32 | +1 | push m[p] | 1584 | 370-387 | |
| 03 | push_mem_token | u8 | +1 | push m[token] | 1309 | 388-435 | |
| 04 | push_mem_token_offset | u8, u32 | +1 | push m[token+off] | 1314 | 436-485 | |
| **05** | push_mem_u16 | u16 | +1 | push m[p] | 1581 | 486-501 | |
| **06** | add | | −1 | a + b | 1324, 1371, 1694, 1703, 1709 | 502-510 | |
| 07 | mul | | −1 | a · b | 1694, 1703, 1709 | 511-519 | |
| **08** | neg | | 0 | −t | 1343 | 520-527 | |
| 09 | push_const_u8 | u8 | +1 | push c | 1570 | 536-550 | |
| 0a | fold_main | | −1, needs exactly 1 | A := A·y + t | 1141 | 1128-1145 | |
| **0b** | fold_selector | u8 index, u16 gap | −1, needs exactly 1 | A := A·y; B := B·y^gap + t | 1152 | 1146-1181 | |
| 0c / 0e | add_const u8 / u16 | slot | 0 | t + c | 1724 | 551-560 / 571-580 | leaf |
| **0d** / 0f | mul_const u8 / u16 | slot | 0 | t · c | 1727 | 561-570 / 581-589 | leaf |
| **10** | add_mem_u16 | u16 | 0 | t + m[p] | 1734 | 590-599 | leaf |
| **11** | mul_mem_u16 | u16 | 0 | t · m[p] | 1734 | 600-608 | leaf |
| 12 | add_mul_mem_mem_const | u16, u16, u8 | 0 | t + m[a]·m[b]·c | 1653 | 609-630 | yes |
| 13 | add_mul_const_mem | u16, u8 | 0 | t + c·m[p] | 1661 | 631-645 | yes |
| 14 | add_mul_mem_mem | u16, u16 | 0 | t + m[a]·m[b] | 1666 | 646-657 | yes |
| 15 / 16 | run of 12 / of 13 | u16 count, items | 0 | repeated | 1891 | 658-684 / 685-705 | yes |
| **19** | native_permutation | | needs 0 | callback | 1175 | 1047-1072 | |
| **1b** | native_identity | u16 | needs 0 | callback | 1204 | 1098-1127 | |
| 1c | lin7 | 7×(u8, u16) | +1 | Σ cᵢ·m[pᵢ] | 1443 | 770-802 | yes |
| 1d | bilin7_row | u16, 7×(u8, u16) | +1 | m[l]·Σ cᵢ·m[pᵢ] | 1456 | 803-840 | yes |
| 1e | bilin7_pairwise | u16, u16, 13×u8 | +1 | Σᵢⱼ c₍ᵢ₊ⱼ₎·m[l+i]·m[r+j] | 1474 | 841-886 | yes |
| **1f** | native_lookup | | needs 0 | callback | 1188 | 1073-1097 | |
| 20 | pow5 | | 0 | t⁵ | 1354 | 528-535 | yes |
| **21** | modarith7 | variable | +1 | see below | 1490 | 887-1046 | yes |
| 22 | affine_sum | u16, u16, (u16,u8)*, (u16,u16,u8)* | 0 | t + Σ c·m + Σ c·m·m | 1865 | 706-751 | yes |

Bold rows are deployed. 0x17, 0x18 and 0x1a are unused; the default arm reverts (`tpl:1183-1185`).

**`modarith7`.** Bytes: flags (bit 0 condition, bit 1 constant; `vm:596-598`), optional u16 condition, optional u8 constant, five u8 counts, then blocks: linear (21 bytes), row (23), pairwise (17), memory term (3: u8, u16), product (5: u8, u16, u16). The operand order in a product item is constant first, unlike 0x12.

Value: `[m[cond]] · ( c + Σ lin7 + Σ row + Σ pairwise + Σ c·m + Σ c·m·m )`.

**Prologue and end.** Prologue `tpl:94-170`: zero the accumulator and buckets, build the table of y powers (`121-137`), run the inline code (`143-147`), set the registers. Loop from `343`. End checks `1191-1192`, trash `1201-1205`, selector tails `1207-1221`, stored negation `1226-1227`.

**Encoding.** The builder writes bytes directly; there is no instruction type in Rust. Words are packed big-endian and zero padded (`vk_payload.rs:197-210`). For Lean, emit `List QInstr` and use the existing `encode` in `formal/prototype-qvm/Midfall/Ir/Qvm/Instr.lean:154`.

**Constant table.** `const_slot` `vm:1786-1796`: first-use order, deduplicated, at most 65,536. `const_fits_u8_slot` (`1799`) and `peek_u8_const_slots` (`1809-1827`) predict slots without inserting.

**Memory operand choice**

- Absolute addresses are printed into operands. Evaluations and challenges are integers (`src/lowering/encoding/mod.rs:301-551`; `src/lowering/layout/memory.rs:681`); the public-input evaluation is a symbol, hence token 9.
- Address ≤ 0xffff gives op 05, else op 02 (`vm:1579-1587`). Token operands never use the short accumulator forms (`vm:1713-1744`).
- An address above 0xffff also disables every limb and fused form (`vm:1610-1645`, `3473-3490`).

---

## 4. Optimisations and fusions

`emit_expr` tries, in order: pow5, modarith7, whole limb shape, limb decomposition, structural emission (`vm:1285-1346`). The limb steps run because `DEFAULT_QUOTIENT_LIMB_VM_OPS = true` (`src/lowering/config.rs:27`).

"Affine" = recognised on the flattened affine list. "Syntactic" = on the tree, after flattening multiplications.

| # | Name | Pattern | Recogniser (`vm`) | Emits | Justification | What could make it wrong | Basis |
|---|---|---|---|---|---|---|---|
| 1 | pow5 | product of exactly 5 factors with equal keys | 2644-2655; key 2299-2311, 2458-2470 | base, 20 | equal key gives equal value; e·e·e·e·e = e⁵ | two different expressions with one key. The key is built from tagged strings; injectivity up to commutativity is needed | syntactic |
| 2 | Condition split | `(k·m[p]) · e` | 2702-2714 | condition p, body `k·e` | commutativity, associativity | losing k. It is moved into the body | syntactic, top node only |
| 3 | modarith7 | condition times an affine sum with limb blocks | 2691-2858 | 21 | block sums + leftovers + constant = affine value | a term used twice or dropped; count over 255; a slot peeked in a different order from emission | affine |
| 3a | grouped memory and product terms | equal pointers merge; pairs unordered | 2872, 3493 | items of 21 | distributivity | dropping a nonzero group | affine |
| 3b | factored product | `k·m[l]·(affine in memory)` | 2886-2934 | product and memory items | distributivity | ignoring the inner constant. It becomes a memory term (2924-2926) | affine inside a product |
| 3c | factored row | `k·m[l]·lin7` | 2937-2990 | row block | associativity | coefficient lost | affine inside a product |
| 4 | lin7 | 7 distinct pointers, nonzero coefficients | whole 3114-3137; inside a sum 3276-3322 | 1c, or a linear block | grouping | whole form does not need contiguous words; the inside form does | affine |
| 5 | bilin7_row | one shared pointer, 7 others | 3143-3187; 3325-3372 | 1d, or a row block | grouping, factoring | square term m[l]·m[l]; handled, "other" is then l | affine |
| 6 | bilin7_pairwise | 7×7 grid, coefficient depends on i+j | 3196-3273; 3375-3446 | 1e, or a pairwise block | regrouping by i+j | overlapping vectors; a term recorded in the wrong cell | affine |
| 7 | Limb decomposition | affine sum = shape + residue | 2658-2687; emitter 1359-1373 | residue, shape, add | Σ all = Σ used + Σ rest | residue built from the wrong indices | affine |
| 8 | Product-add | `e + product` with 1 or 2 memory leaves and at most 1 constant | 1590-1645 | 12, 13, 14 | commutativity | constant slot grows past 255 (finding 1) | syntactic |
| 9 | Leaf accumulator | `e op leaf`, `leaf op e` | 1679-1744 | 0c-11 | commutativity | order of evaluation; no side effects, so none | syntactic |
| 10 | Affine compaction | mixed run of 12 and 13, at least 4 | 1831-1906 | 22 | commutativity of addition | wrong counts | bytes |
| 11 | Homogeneous run | at least 4 equal ops | 1831-1906 | 15, 16 | list equality | wrong count | bytes |
| 12 | Yul linear fusion | sum with coefficients | `ye:884-1008` | addmod, mulmod lines | as affine | stale cached name | on `Expression` |
| 13 | Yul reuse | equal printed right-hand side | `ye:1113-1122` | no line; old name | same text, same bindings, same value | reuse across a scope. The cache is per identity | text |
| 14 | `q_limb7` chain | 6 mulmod/addmod pairs with fixed coefficients | `q:1146-1274` | one helper call | the helper is that sum (`help:37-69`) | removed names used later (finding 2) | text |
| 15 | Yul pow5 | as 1 | `ye:808-825` | `q_pow5` | as 1 | only enabled for native lookup and trash | syntactic |
| 16 | Shared lookup prefix | ≥3 parallel inputs, same prefix, contiguous tails | `ye:125-183` | loop | factor θ | misjudged tail stride | on `Expression` |
| 17 | Copy loops | ≥3 literal store/load pairs with constant stride | `q:1057-1139` | loop | same stores | stride | text |

**Details of modarith7** (`vm:2718-2858`)

- Greedy loop with fixed priority: pairwise, factored row, row, lin7. It restarts after each success and removes the used terms.
- Leftovers: a memory term, a product of two memory words, or entry 3b. Anything else makes the whole recognition fail.
- Accepted when there is a limb block, or a condition with products and at least 2 components. Without a condition at least 2 components are needed.
- Sorted output: memory terms by pointer, products by (smaller, larger) pointer.
- `modarith7_coeffs` (`2993-3010`) lists constants in emission order, so peeked and real slots agree.

I checked each recogniser by reading: every used index is recorded once, and each shape equals the sum of its used terms. Groups whose coefficient cancels to zero are dropped soundly.

**Termination for Lean.** Structural recursion fails only for limb decomposition, whose residue is a new tree. The lexicographic measure (number of memory leaves, node count) decreases: the residue has strictly fewer memory leaves.

---

## 5. Selector buckets and folding

**Reference** (`ref linearization/verifier.rs:72-94`; port `Linearization.lean:88`, `groupedAdd` `:62`): walk the identities in reverse with y⁰, y¹, …; add each to the group of its tag. The None group is subtracted from the expected evaluation.

**Compiler**

| Part | Where |
|---|---|
| Gap, tail, maximum power | `q:291-358` |
| Nonzero tails only | `q:275-287` |
| Table of y¹..y^max; index 0 is never written or read | `tpl:121-137`, `q:261-272` |
| Bytecode fold | `vm:1135-1160`; `tpl:1128-1181` |
| Fold for inline and native gates | `q:964-983`, `1011-1050` |
| Tails | `tpl:1207-1221` |

**Identity.** Let there be m identities e₀..e₍ₘ₋₁₎.

- Main: `A := A·y`, plus eᵢ when i is main. The result is Σ_{i main} eᵢ·y^(m−1−i). Selector positions still multiply A by y.
- Bucket s with positions p₁ < … < p_k: `B := B·y^(p_j − p_{j−1}) + e`, gap 0 for the first, then B·y^(m−1−p_k). By telescoping this is Σ_j e_{p_j}·y^(m−1−p_j), the reference's group.
- A selector with no identity gives bucket 0; the reference has no entry. The two are equal only once each bucket is multiplied by its commitment, so the lemma must be stated on that sum or with "missing means 0".
- Bucket index is the position in the ascending set of simple-selector columns (`q:771-772`).

**Checked at generation:** gap and tail ≤ maximum power, and index range (`plan:311-388`). The builder asserts index ≤ 255 and gap ≤ 65,535 (`vm:1143-1151`).

---

## 6. Native callbacks

**Which identities** (`q:361-461`)

| Form | Which |
|---|---|
| Inline Yul before the loop | first min(4, gates) gate identities (`config.rs:12`) |
| `native_identity k` | up to 4 of the remaining gates (`config.rs:19`) |
| Bytecode | all other gates |
| `native_permutation` | the whole permutation block, iff there is a product commitment |
| `native_lookup` | all lookups, iff there is a lookup |
| Yul after the loop | trash, iff there is a trash argument |

**Choice function** (`q:464-692`). It depends on:

- the length of the generated Yul text, `q:617-619`;
- a gas estimate that counts substrings of that text, `q:622-640`;
- the length and a gas estimate of the bytecode a fresh builder would give for the gate alone, before compaction, `q:643-692`;
- a byte budget, `q:498-520`: the sum of Yul bytes of the 4 gates with the most bytecode, ties by index;
- a dynamic program in units of 32 bytes, `q:523-577`, with a total tie-break: gas, fewer bytes, fewer gates, smaller index list, `q:580-594`.

Any choice is correct. The port must be exact for byte identity.

**Emitters**

| Emitter | Where | Lines | Scratch in the stack region |
|---|---|---|---|
| Inline or native gate | `direct_quotient_block` `q:932-986` | 55, plus the `ye` evaluator | one word at the stack base |
| Permutation | `q:1358-1534` | 177 | 2·columns + 2·sets + (sets−1) + 1 words (`q:1289-1304`) |
| Lookup | `q:1542-1755` | 214 | 3·(largest chunk) (`q:1329-1332`) |
| Trash | `q:1762-1806` | 45 | through the evaluator |

**Safety of the scratch use.** A marker requires an empty stack (`vm:1167-1206`; validator). The region is max(stack, callback scratch) words (`q:249-257`) and at least one modexp frame of 6 words (`memory.rs:790-795`; `src/lowering/layout/mod.rs:66-67`). So one word at the base always exists.

The lookup block needs no inversion: it uses prefix and suffix products for ∏_{k≠j}. The reference computes product · f⁻¹ and panics if f + β = 0 (`ref logup.rs:458-461`).

---

## 7. Self-checks

**The offline validator** (`vm:1955-2207`)

| Checked | Not checked |
|---|---|
| Opcode known; operands not truncated | Constant slot < table size |
| Run counts nonzero; both affine_sum counts nonzero | Pointer inside any region, aligned, or written |
| modarith7 flag bits known | Native index < number of callbacks |
| Memory token known | Selector index and gap (checked in `plan:311-388` instead) |
| Depth: binary ≥2, in-place ≥1, folds exactly 1, native exactly 0, end 0 | Anything about values |
| Returns the maximum depth; the builder compares it with its own (`vm:1214-1219`) | |

**Other checks**

- Execution manifest: index, source and target in order (`vm:438-469`). Expressions are not compared.
- Gate lines and typed gate expressions: same count only (`q:762-766`).
- Identity counts against the protocol (`q:876-895`).
- The VK rebuild gives the same bytes and constants (`vk:273-286`).
- One committed and one non-committed instance column, no rotated instance query (`src/builder/api.rs:48-69`, `82-113`).
- `protocol.validate` (`src/lowering/protocol/mod.rs:685-910`): counts, and no simple selector among the read evaluations.

The Lean `wf` in the prototype (`Instr.lean:273-339`) already includes the missing range checks. The theorem "the compiler emits a `wf` program" therefore says more than the Rust validator does.

---

## 8. Determinism and iteration order

Every hash container found, and whether its order can reach the output:

| Site | Use | Reaches output |
|---|---|---|
| `vm:1078-1079` constant slots; `1811` pending | lookup | no |
| `vm:2678`, `2862` used indices | membership | no |
| `vm:3206`, `3286`, `3379` pointers | go through `limb7_base_candidates`, which sorts (`3513`) | no |
| `vm:3329` row candidates | sorted (`3339`) | no |
| `q:311`, `321`, `395`, `464` | lookup or membership over an ordered enumeration | no |
| `q:1148` constant names | lookup | no |
| `ye:57` expression cache | lookup | no |
| `encoding/mod.rs:235-260` evaluation maps | lookup | no |

Orders that do reach the output, all total:

- simple selectors: `BTreeSet` order (`protocol/mod.rs:371-372`);
- used opcodes and tokens: sorted (`vm:1943-1947`);
- limb terms, memory terms and products: sorted by unique pointer keys (`vm:2816-2818`, `3130`);
- constants: first use, which follows emission order;
- Yul local names: creation order, reset per identity (`ye:1124-1129`).

Because the sort keys are unique after grouping, stable and unstable sorts agree. Conclusion: deterministic everywhere I read.

---

## 9. The deployed set

101 instructions, eleven opcodes, as decoded in SPEC §18.10. I did not decode the program myself.

What follows from the counts and the code:

- 21 `fold_selector` means 21 gate identities in bytecode. With 4 native and 4 inline there are 29 gate identities. (Arithmetic on the counts, given `q:361-461`.)
- No `fold_main`: no main-tagged gate is in bytecode.
- No 1c, 1d, 1e: neither the whole-shape path nor decomposition fired. Both always emit one of these (`vm:1359-1373`, `1435-1485`).
- No 12-16 or 22: product-add never succeeded, so compaction was the identity.
- No 20: no fifth power in a bytecode gate.
- No u16 constant op: every constant that an instruction uses has a slot below 256.

| Pass | Port | Proof for the deployed set |
|---|---|---|
| Identity order, gate lowering to `QuotientExpr` | yes | yes |
| Fold plan, `fold_selector`, tails | yes | yes |
| Structural emission: mem leaf push, add, neg, mul_const_u8, add_mem, mul_mem | yes | yes |
| modarith7: condition, constant, linear, row (factored and not), memory, products | yes | yes |
| Pairwise recogniser | yes; it runs first and must return "none" | no; refuse if it fires |
| Whole limb shape, decomposition | yes, the recognisers | no; refuse if they fire |
| pow5, product-add | yes, the recognisers | no; refuse if they fire |
| Compaction | as "refuse if a run exists"; without 12 and 13 it is the identity | no |
| u16 constants, u32 addresses, tokens, `fold_main`, `mul`, `push_const` | encoder rows only | no; refuse |
| Inline and native gate Yul, reuse cache, `q_limb7` fusion | yes | yes |
| Native permutation and lookup | yes | yes |
| Trash | yes | only if the deployed circuit has one. Not verified |
| Native choice | yes, exactly | "indices valid, order kept" |
| Text parse, or a direct construction of the same trees | yes, for the certificate | no |
| Offline validator | replaced by `wf` | yes: compile gives `wf` |

"Refuse" means a named error in the generator. The supported class must then exclude those circuits, or `Coverage` fails for them.

---

## 10. Recommended proof plan

### 10.1 Design decisions

1. **Compile to `List QInstr`, then encode.** Decision 47 needs no decoder: the check compares the instruction's encoding with the bytes.
2. **Compile in `Except`.** Each Rust `expect` and assertion becomes a named error. Slot and pointer bounds then come from success, not from assumptions.
3. **One denotation for all recognisers.** Let `Aff = (constant, list of (coefficient, term))` with `Aff.den`. Every recogniser returns a shape and the used indices, and satisfies: shape value = sum of used terms.
4. **Prove modarith7 directly** against its closed form (`ma7Val`, `prototype-qvm/Midfall/Proofs/Algebra/Qvm/Ma7Sem.lean:135`). SPEC §7.1 proposes expansion into basic instructions; for modarith7 the direct statement is shorter, because its value already is an affine sum.
5. **Native choice is a parameter.** Prove the plan correct for every set of indices. Port the choice separately.
6. **Do the `q_limb7` fusion on structured lines.** SPEC §7.3 already has `bind` and `limb7`. The fusion must also check that removed names are unused, or return an error (finding 2).
7. **The certificate needs no semantic theorem.** Only byte identity.

### 10.2 Files

Estimates are non-blank Lean lines before the documentation standard; add about half for docstrings. They are judgement, based on Rust sizes and on the measured prototype figures.

| # | File | Definitions | Main statements | Def. | Proof |
|---|---|---|---|---|---|
| 1 | `Gen/Plan/Quotient/Expr` | `QExpr`, `den`, lowering from `Expression` | den (lower e) = `Expression.evaluate` under the verifier's callbacks, selector = 1 | 120 | 180 |
| 2 | `.../Affine` | `Aff`, collectors, grouping, sorting | den of the list = den of the tree; grouping, zero removal and sorting keep the sum | 200 | 350 |
| 3 | `.../Shapes` | lin7, row, factored row, pointer candidates | shape value = sum of used terms; used indices distinct and in range | 330 | 500 |
| 4 | `.../Modarith` | condition split, greedy loop, acceptance | loop invariant: blocks + remaining = total; result = den e; `MA7.ok` | 260 | 450 |
| 5 | `.../Consts` | table, slot, peek | slots only grow; old slots keep values; peek = insert | 90 | 180 |
| 6 | `.../Emit` | `emitExpr`, leaf forms | the run pushes den e, keeps the rest of the stack, depth +1; code is `wf` | 220 | 550 |
| 7 | `.../Fold` | gaps, tails, bucket index | bucket after tail = the reference's group | 120 | 350 |
| 8 | `.../Plan` | split, items, order | run of the program = fold over bytecode items, for any choice | 180 | 350 |
| 9 | `.../Choice` | text length, gas estimates, dynamic program | indices valid, distinct, sorted | 330 | 80 |
| 10 | `Ir/Blocks/Quotient/Gate` | line emitter, reuse cache, limb7 fusion | each bound name holds its denotation | 420 | 600 |
| 11 | `.../Permutation` | the loop block | writes = the reference's permutation identities | 220 | 700 |
| 12 | `.../Lookup` | the loop block, shared prefix | prefix·suffix = ∏_{k≠j}; = the reference's lookup identities | 300 | 850 |
| 13 | `.../Trash` | block | = the reference's trash identities | 80 | 180 |
| 14 | `Gen/Plan/Quotient/Certificate` | trees for the last three groups, encoding, hash | none | 550 | 0 |
| 15 | `Proofs/.../Quotient/Main` | | numerator and buckets = the reference's grouped sum | 0 | 350 |
| | **Deployed set** | | | **3,420** | **5,670** |

Later, for other circuits: pairwise 120 + 350; whole shape and decomposition 60 + 200 (with the non-structural recursion); pow5 40 + 120; product-add and compaction 130 + 300; u16, u32 and token forms and `fold_main` 60 + 150. Together about 410 + 1,120.

These figures exclude the acceptance lemmas of the interpreter's arms and of the native bodies in the generic check. SPEC §18.10 puts the missing modarith7 groups at 150-250 lines each.

### 10.3 Order

1. Files 1, 2 and 5: independent, easy, used by everything.
2. File 7: independent. It fixes the statement of file 15 early.
3. File 6 without modarith7: the textbook stack-compiler theorem. It tests the statement shape.
4. Files 3 and 4: the core of the fusion work.
5. File 8, with file 9 ported alongside. After this the bytecode part is closed.
6. File 10, then 13, 11 and 12.
7. File 14 for byte identity, then file 15.

Test byte identity as soon as files 1-9 exist: the 101-instruction program is one sharp comparison.

### 10.4 Easy and hard

**Easy (structural recursion or list lemmas):** lowering, affine collection, constant table, leaf emission, trash, tails.

**Medium:** the modarith7 loop. The invariant is simple; removal by index and grouping lemmas are the bulk. The telescoping sum with "missing bucket means 0".

**Hard:**

- The lookup block: prefix and suffix arrays in memory, the shared-prefix loop, θ-compression in a different order from the reference.
- The permutation block: loop indices against the reference's chunks, running powers of δ, loop-built copies.
- The reuse cache with `q_limb7` fusion: names removed by the fusion must be unused.
- Agreement of the two gate forms: Yul lines and `QuotientExpr` come from separate walks. Both must be proved against `Expression.evaluate`; do not prove them against each other.

**Where a canonical normal form pays.** `Aff` with grouped, sorted terms shares proofs across entries 3-7, 10 and 12 of section 4. It should be a proof device only: the emission order must stay the Rust order, and the tree-order list is what decides which block is found first.

### 10.5 Assumptions on the input

Each needs a place: the supported class, a generator error, or a lemma.

| Assumption | Suggested place |
|---|---|
| Identity count and gaps < 2¹⁶; at most 256 simple selectors | error |
| Constant slots below 256 where a u8 form is used | error |
| Addresses < 2¹⁶ for short forms; otherwise refuse in version 1 | error |
| Evaluations and challenges are canonical (< r) words | invariant of earlier blocks |
| Evaluation, constant, bucket, power and stack regions disjoint | layout lemma |
| Every queried column and rotation is in the evaluation maps | lemma from the protocol plan |
| `cs.degree()` ≥ 3 and equal to the reference's `vk.csDegree` | supported class (`WellFormed.csDegreeMatches`, per `docs/port-audit.md:146`) |
| One proof | supported class |
| One committed and one non-committed instance column, no rotation | already checked, `builder/api.rs:48-69` |
| No virtual selectors left | supported class |
| Lookup and trash expressions contain no simple selector | `circuit.rs:1915`, `1973` for lookups. Trash: not checked by me |
| f_j + β ≠ 0 | excluded event, or state the reference with ∏_{k≠j} |
| Lookup chunks nonempty | lemma from `logup.rs:326-329` |
| Only opcodes of the proved set are emitted | error, and in the supported class |

---

## 11. Findings

All are "read in code". None was run. None makes the deployed contract wrong.

| # | Finding | Where | Concrete input | Effect |
|---|---|---|---|---|
| 1 | **A constant slot is checked before another constant is inserted.** The check runs, then the base is emitted and may add constants, then `expect("const slot checked")` | `vm:1590-1602`, `1648-1664`; same pattern `1359-1373` | 255 constants in the table; identity `m[a]·c₁ + m[b]·c₂` with both new. c₁ takes slot 255, c₂ would get 256 | generator panics on a valid circuit; no wrong code |
| 2 | **`q_limb7` fusion removes names that later lines may use.** The reuse cache can refer to a removed intermediate | `q:1178-1238`; cache `ye:1113-1122` | a gate `(x₀+B·x₁+…+B₆·x₆)·(x₀+B·x₁)`, with the coefficients of `LIMB7_YUL_COEFFS`, emitted inline or natively | undeclared Yul name, so solc rejects the contract; no wrong code |
| 3 | Native choice: costs round up per gate, the budget rounds up once | `q:523-545` | four gates of 33 bytes: budget 5 units, cost 2 each, so only two fit | fewer native gates than the comment intends; gas only |
| 4 | No elimination of a unit factor. A simple selector becomes `Const 1`, so a gate `q·body` that matches no limb shape ends with a multiplication by 1. The limb residue starts with `Const 0` | `vm:2378`, `1679-1710`, `2679` | any such gate | gas only. It would explain the 17 `mul_const_u8` before a fold; the deployed constants were not checked |
| 5 | More than 256 simple selectors, or a gap above 65,535, panics | `vm:1143-1151` | 257 simple selectors with a bytecode gate on the last one | panic, not a typed error |
| 6 | Executed code and certified expression are built separately and only counted against each other | `q:754-766`, `vm:438-469` | | already F7 in `docs/contract-improvements.md`; the two agree only by proof |
| 7 | The validator does not check slots, pointers or native indices | `vm:1955-2207` | | already H7 in `docs/generator-inventory.md` |
| 8 | The text emitter indexes the first helper of a lookup without a check; the executed block handles the empty case | `ye:576`; `q:1711` | a lookup with no chunk; unreachable by `logup.rs:326-329` | related to F9 |
| 9 | Dead code: gas rows for run opcodes (metrics use bytes before compaction); memory tokens other than 9 and offset tokens cannot arise from gates; the module comment mentions temporaries that do not exist | `q:674-681`; `vm:604-612`; `vm:41` | | nothing to port |
| 10 | Unchecked narrowing of an address to 32 bits | `vm:2442`, `2451` | an address ≥ 2³² | harmless at real sizes |
| 11 | The reference inverts f + β and panics on zero; the contract does not invert | `logup.rs:458-461`; `q:1542-1755` | β = −f_j | the equality theorem needs the exclusion in 10.5 |

Findings 1 and 2 matter for the port: a faithful Lean version must reproduce the success cases and return an error in these.

**Checked and dismissed:** instance evaluation ignores the column and rotation (`vm:2411-2413`, `ye:1097-1110`). This is safe, because the builder rejects any other shape (`src/builder/api.rs:48-69`, `82-113`).

---

## Not read, or not verified

- The deployed bytecode and constants. Section 9 relies on the counts in SPEC §18.10.
- Whether the deployed circuit has a trash argument, and whether trash expressions may contain a simple selector.
- `src/lowering/tests.rs` beyond test names. It has direct evaluation tests for each fused opcode (from line 2768) that could serve as test vectors.
- The files under `formal/corpus/conformance`.
- The Lean reference files for permutation, lookup and trash beyond their declarations.
- The PCS and transcript generators; they do not touch this compiler except through the layout.
