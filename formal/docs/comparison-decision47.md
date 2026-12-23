# Decision 47 and its neighbours, compared with published work

Scope: SPEC §5, §7.1, §9, §12.1, §16, §18.7–18.8; PLAN §3 decisions 44, 46, 47, §5.1. This
extends SPEC §16 (ZKsync/EasyCrypt, fiat-crypto, powdr, EquiVM, Verity, Rupicola, CompCert and
Vale in one line each). It does not redo those.

Marks: **[read]** = read in the source (paper text or source file opened); **[secondary]** = from
a search-result summary or a page describing the work; **[memory]** = from memory, unverified.

---

## 1. One-page summary

| # | Question | Answer | Verdict |
|---|---|---|---|
| 1 | Specialising an interpreter to a known program inside a checker | Established. Serval "lifts" an interpreter into a verifier by symbolic evaluation and needs `split-pc`, which forces a concrete program counter before every fetch; without it evaluation "fails to terminate" [read]. The logic-programming line calls it specialising the interpreter, i.e. the first Futamura projection [secondary]. Jitterbug proves a JIT for all programs from prologue, per-instruction and epilogue obligations plus one metatheorem in Lean [read]. That is the shape `interp_accepts` needs for a symbolic program. | **Supported, with a caveat.** For a concrete program, the check following the tape is split-pc done statically. For *every* well-formed program (coverage), decision 47 does not remove the generic proof. It moves it from Yul to acceptance, where Jitterbug's per-instruction structure is the precedent. |
| 2 | Read-only memory known to a verified static analysis | CompCert's `romatch` says each read-only global matches its abstract block and has no `Writable` permission at any offset. Stores cannot alias it because the *semantics* forbids writing there [read]. Historically the gap was linking: `const` globals with no definitive initialiser. 2.5 made their analysis "more prudent" and the code now requires a definitive initialiser [read]. No EVM or Yul precedent found. | **Supported, with a caveat.** EVM memory has no permissions, so our invariant rests entirely on the check killing overlapped words. Every memory-writing primitive must carry a static range. The analogue of CompCert's linking gap is `Linked` plus `extcodecopy` zero padding. |
| 3 | A generator that runs a validator and fails: certified or certifying? | Leroy (CACM 2009) calls a compiler with `∀S C, Comp(S)=OK(C) ⇒ S≈C` **verified**, notes that an always-failing compiler satisfies it, and shows that unverified code plus a *verified validator* is a verified compiler [read]. **Certifying** means emitting code plus a proof or certificate checked by the client (PCC) [read]. | **Supported.** Ours is a verified (certified) generator with an internal verified validator, not a certifying one. Our coverage theorem goes beyond Leroy, who leaves success to testing. |
| 4 | Formally verified on-chain proof verifiers | One serious result: Nethermind and Matter Labs proved the ZKsync Yul verifier (1,710 lines) "honest" in EasyCrypt. It is one contract, in Yul extracted by a modified solc front end, with gas assumed sufficient [read in the blog]. A 2026 SoK calls it the best verified-verifier result and says on-chain verifiers remain "largely unverified" and ArkLib is not bridged to implementations [secondary]. SP1 and RISC Zero Lean work is on circuits; Linea, halo2-solidity-verifier and snark-verifier have audits only. | **No precedent found** for a verified generator or an embedded bytecode interpreter in a verified verifier. This confirms SPEC §16's claim and widens it to 2026 sources. |
| 5 | Small VMs or dispatch loops verified for all programs | The canonical small examples: HOL-IMP `Compiler.thy` (stack machine, `exec1` with a pc bound, `exec_append_trans`, `acomp_correct`) [read]; Jitterbug's stepwise specification [read]; CertrBPF, a Coq rBPF interpreter whose verifier checks instruction syntax before the run and whose interpreter keeps defensive checks [secondary]. The invariant is a state relation indexed by pc. Well-formedness is a decidable syntactic check. | **Supported.** `Qvm.wf` as a Boolean computed by `gen` and a per-instruction invariant is the standard structure. Take the HOL-IMP shape for the expression-to-bytecode compiler. |
| 6 | Cases where such approaches hit a wall | Serval: a symbolic pc makes evaluation diverge; disabling its optimisations times out after two hours; `-O1`/`-O2` binaries took 5x longer [read]. Vale: the naive VC generator produced bloated VCs needing "hundreds of seconds" [read]. Kontrol and hevm fall back to bounded unrolling or user invariants [secondary]. CompCert: the const-global linking issue [read]. | **Nothing contradicts decision 47.** The walls are symbolic control (ours is concrete by construction) and unrolling cost (ours: prog.length × switch size, compiled). The one wall that does apply is our own measured cost of the check (statements × entries) and the infeasibility of kernel evaluation (SPEC §5.10). |

The main lesson: decision 47 is sound in kind and well precedented for a *given* program. The
risk sits in two places:

- the claim "for every well-formed program", which Jitterbug shows needs per-instruction
  obligations and a metatheorem;
- byte-level details CompCert never faced: unaligned `rom` reads near the end of the region, and
  writes with no permission system behind them.

---

## 2. Evidence, by question

### Q1. Specialising an interpreter to a known program inside a verifier

| Project | What they do | Source | Difference from ours |
|---|---|---|---|
| **Serval** (Nelson et al., SOSP 2019) | Developers write an interpreter for an ISA in Rosette. Running it under symbolic evaluation "lift[s] the interpreter to become a verifier" for a given binary. A symbolic pc makes fetch merge all instructions ("a merged symbolic instruction that represents all possible concrete instructions"). `split-pc` "recursively breaks an ite value, evaluates each branch separately using a concrete value", which "maximiz[es] opportunities for partial evaluation". Applying it "before every instruction fetch is sufficient" for all their systems. If the pc is wholly unconstrained, "split-pc does not apply and verification diverges". Without the optimisations the refinement proofs time out after two hours. Requires systems free of unbounded loops. The lifted interpreter "is trusted to be correct". | [read] jamesbornholt.com/papers/serval-sosp19.pdf, §3.2, §4, §6 | Same idea: control is made concrete, then the interpreter is partially evaluated per pc. Serval does it in the solver front end for one binary and trusts the interpreter as the ISA specification. Ours does it in a checker proved sound once against a Yul semantics, and the interpreter is the *code under proof*, not the specification. Serval has no "for all programs" claim; our coverage theorem does. |
| **Jitterbug** (Nelson et al., OSDI 2020) | JIT correctness for *every* BPF program. The JIT emits prologue, per-instruction code and epilogue. A "stepwise specification" serves as "our inductive invariant": prologue, per-instruction and epilogue correctness, each relative to a relation `σS ∼ctx σT` and an invariant `Ictx`. "Theorem 1 (Stepwise soundness)" is proved once in Lean. The per-instruction obligations are discharged by symbolic evaluation for all instructions. | [read] files.usenix.org/s3fs-public/cdn/osdi20-nelson.pdf, §4 | Closest structural precedent for `interp_accepts` over a symbolic program. Our iteration `k` is the "per-instruction translation" of instruction `k`, with the check in the role of their target semantics. They prove the metatheorem once; we need the same: a loop lemma over `prog` plus one obligation per arm. |
| **Vale/F\*** (Fromherz et al., POPL 2019) | A deep embedding of assembly as data (`code`). `quickCode c` packages code, a WP transformer and its soundness proof. `vc_gen` is verified (`vc_sound`) and run by F\*'s `normalize` during type checking, "to partially evaluate a VC before encoding it to the SMT solver". The naive approach produced bloated VCs needing "hundreds of seconds". Unrestricted normalisation "normalizes too much", so the tool generates arguments that restrict unfolding. While loops still need invariants (encoded as `let rec`). | [read] microsoft.com/en-us/research/uploads/prod/2018/12/popl19-vale.pdf, §3–3.6 | `quickCode` is the closest analogue of our `ACode`: code plus annotation plus a once-proved soundness. Vale partially evaluates the *VC generator* over known code. It does not specialise an interpreter embedded in the code, and loops keep invariants. We go further on loops, because counts are static. |
| **Interpreter specialisation in CLP** (De Angelis, Fioravanti, Pettorossi, Proietti; Lisitsa and Nemytykh) | Write the language semantics as a CLP or functional interpreter, specialise it to the program, then analyse the residual. A 2016 paper by the first group names this step "removal of the interpreter" and links it to the first Futamura projection [secondary: search snippet]. Lisitsa and Nemytykh specialise interpreters by supercompilation "with respect to the program models" [read, abstract]. | arxiv.org/abs/1309.5139 [read, abstract]; arxiv.org/abs/1708.09002 [read, abstract]; the 2016 IASI report [not opened] | Same name for the same act, but unverified tooling and no proof-assistant soundness. Gives us the vocabulary: decision 47 is the first Futamura projection of the checker over the interpreter, with the tape fixed. |
| **hevm** | Concrete bytecode, symbolic state. Loops are explored eagerly. `--max-iterations` bounds revisits of a branch point, and `--ask-smt-iterations` asks the solver whether a loop branch is reachable after k revisits. | [secondary] hackage.haskell.org/package/hevm-0.55.1/changelog; search summaries of the CLI help | A loop over a concrete tape is unrolled naturally. Anything with a symbolic bound needs a bound, which gives a bounded guarantee. Not a proof-assistant result. |
| **Kontrol/KEVM** | Bounded unrolling is "the simpler approach" before writing loop invariants. A Runtime Verification post notes that it "increases the number of paths" and "limits the correctness guarantees". Unbounded loops need a bytecode-level invariant proved by induction. | [secondary] docs.runtimeverification.com/kontrol/cheatsheets/kontrol-cheatsheet; runtimeverification.com/blog/formally-verifying-loops-part-1 | Same trade-off. Our loop has a statically known count, so unrolling is exact, not bounded. |

**Name of the technique.** There is no single name. "Lifting an interpreter" plus "split-pc"
(Serval); "interpreter specialisation", "removal of the interpreter", "first Futamura
projection" (CLP verification); "proof by reflection with partial evaluation" (Vale). The phrase
"the checker partially evaluates the dispatch loop over a statically known tape" is accurate and
would be understood. No source found doing it *inside a static check proved sound against a
formal semantics, on code an untrusted generator emits*.

### Q2. Read-only memory whose content a verified static analysis knows

| Project | What they do | Source | Difference |
|---|---|---|---|
| **CompCert value analysis** | `romem_for` maps each global that is read-only, non-volatile and has a *definitive* initialiser to an abstract block built from its initialiser. Functions, other variables and `extern const` without an initialiser are removed. Loads from `Gl id ofs` look in `rm` first. Invariant: `romatch m rm := ∀ b id ab, bc b = BCglob id → rm!id = Some ab → pge Glob ab.(ab_summary) ∧ bmatch m b ab ∧ ∀ ofs, ~Mem.perm m b ofs Max Writable`. `romatch_store` is proved by contradiction: a store needs `Cur Writable`, which lifts to `Max`, so the target block is not a read-only one. External calls preserve it via `ec_readonly`. `initial_mem_matches` gets the missing permission from `Genv.perm_globvar`. | [read] github.com/AbsInt/CompCert backend/ValueAnalysis.v, backend/ValueDomain.v | CompCert's aliasing problem is solved by the memory model (permissions), not by the analysis. EVM memory has no permissions, so ours is solved by the check: each write kills overlapping slots by byte range (§5.2, §5.5), and the ROM clause survives only while words stay "defined". This needs a static range for *every* write, including call outputs and copies. CompCert's analogue of `Linked` is `romem_consistent` across `linkorder`. |
| **CompCert history** | 1.11: constant propagation propagates the initial values of `const` globals. 2.5: "More prudent value analysis of uninitialized declarations of `const` global variables", together with revised handling of "common" declarations. 3.7: weakened `ec_readonly` ("permissions can be dropped on read-only locations"). The source comments: with separate compilation an `extern const` may have no initialiser, and a `const` without one may be a common symbol whose content comes from another unit. | [read] github.com/AbsInt/CompCert Changelog.md; ValueAnalysis.v comments | The failure mode was *where the content comes from* (linking), not aliasing. Ours: the content arrives by `extcodecopy` from another contract, so `Linked` must fix the code's bytes *and length* (zero padding past the end of code). |
| **Verasco** | Not opened. | — | — |
| **EVM or Yul** | No verified analysis of EVM memory with known read-only content found. | searches as listed in §5 | — |

### Q3. Certified, certifying, verified validator

- **Verified compiler** (Leroy, CACM 2009, §2.2) [read]. "A compiler Comp is said to be verified
  if it is accompanied with a formal proof" of `∀S, C, Comp(S) = OK(C) ⇒ S ≈ C`. "A compiler that
  always fails … is indeed verified, although useless." Whether it succeeds is "a quality of
  implementation issue, which is addressed by non-formal methods such as testing".
- **Verified validator** (same section) [read]. `Validate` is verified if
  `Validate(S, C) = true ⇒ S ≈ C`. `Comp'(S) = match Comp(S) with Error → Error | OK(C) → if
  Validate(S,C) then OK(C) else Error` "is a verified compiler", so a verified validator with an
  unverified compiler gives guarantees "as strong as those provided by a verified compiler".
  CompCert uses this for register allocation (2.0: "end-to-end translation validation") and
  scheduling [read: CACM text and Changelog].
- **Certifying compiler** (same section, after Necula and Lee) [read]. "A function CComp that
  either fails or returns both a compiled code C and a proof π". Only the client-side checker is
  trusted.
- **"Certified" as a synonym of verified**: Leroy's own POPL 2006 title, "Formal certification of
  a compiler back-end" [read: reference [11] of the CACM paper; the paper itself not opened].

**Our generator, in these terms.** `gen` with `checkL` and `Qvm.wf` inside it is a verified
compiler built by Leroy's `Comp'` construction. `checkL` is a verified validator, proved sound
once, but not a translation validator: it relates the code to its own annotation and meaning,
not to a source. It is not certifying, since no certificate is emitted for a third party.
"Certified generator" (our `certified_generator`) follows Leroy 2006. The coverage theorem
("succeeds on every supported input") is stronger than Leroy's definition and has no CompCert
counterpart (already noted in SPEC §16.7). fiat-crypto has the same success-as-hypothesis
shape (SPEC §16.3).

### Q4. Formally verified on-chain proof verifiers

| Artifact | What is proved | On what | Technique and assumptions | Generator? Interpreter? | Source |
|---|---|---|---|---|---|
| ZKsync Era PLONK verifier (Nethermind with Matter Labs) | "Honest": `verify()` conforms to a specification matching the PLONK and plookup papers, as a bisimulation with an abstract honest verifier. Not soundness or completeness. | 1,710 lines of Yul, turned into EasyCrypt modules by a modified Solidity compiler front end (Igor Zhirkov, Matter Labs) | EasyCrypt extended with a Yul subset model, checked by eye and by lemmas about primops, not against conformance tests. Gas assumed sufficient (partial correctness). Circuit correctness assumed. Proof levels low, mid and high. About 2.5 months. | One contract; no generator; no interpreter | [read] nethermind.io/blog/who-verifies-the-zk-verifier-nethermind; nethermind.io/blog/we-verified-the-verifier-a-first-for-zero-knowledge-proof-systems. Line ratio (about 41:1) from SPEC §16.2's survey, not re-read. |
| Clear (Nethermind) | A Lean Yul model plus a Haskell VC generator. Example: Peano. Archived 9 Sep 2026. | Yul | VC generation | No | [read] github.com/nethermindeth/Clear |
| SoK: ZKP Security Tools and Verification (Kolozyan, Sorger, Hicks, Chaliasos; arXiv 2607.23752, v2 Dec 2026) | Survey. Calls the ZKsync EasyCrypt work the best verified-verifier result, with no soundness proved for its specification. The on-chain verifier is "largely unverified". ArkLib and VCVio are not bridged to production implementations. | — | — | None listed | [secondary: page summary of arxiv.org/html/2607.23752; first 100k characters] |
| SP1 (Succinct with Nethermind), RISC Zero (Nethermind) | Lean proofs of circuit chips (AddSub first; core RV64 chips planned) and of Zirgen circuits | Constraint systems, not the Solidity verifier | Lean, RISC-V Sail specification | No | [secondary] blog.succinct.xyz/nethermind-lean/; x.com/RiscZero/status/1892260221310878032 |
| Linea PlonkVerifier (generated from gnark) | Audits only. OpenZeppelin (Nov 2023) found that challenge `u` was not sampled randomly, allowing forged proofs; fixed. Diligence (2023): several critical issues. | Solidity with assembly, generated | Manual review | Generated, not verified | [secondary] openzeppelin.com/news/linea-verifier-audit-1; consensys.io/diligence/audits/2023/06/linea-plonk-verifier/ |
| PSE halo2-solidity-verifier | README: "has NOT been audited". Separate VK contract supported. No interpreter mentioned. Archived. | Generator | — | Generator, unverified | [read] github.com/privacy-scaling-explorations/halo2-solidity-verifier |
| Axiom snark-verifier | Trail of Bits audits (June and Oct 2023). No formal verification mentioned. | Generator | — | Generator, unverified | [read] github.com/axiom-crypto/snark-verifier |
| ArkLib | Lean library: interactive oracle reductions, sum-check, FRI, Plonk, KZG, and more. Standard axioms only. No stated link to Solidity, Yul or Rust. | Protocols | — | — | [read] github.com/Verified-zkEVM/ArkLib |
| Aztec Honk verifier | No formal verification found. | — | — | — | search, nothing found |
| IACR ePrint 2024/768 | Argues for verifying verifier contracts; notes most are Yul, Linea Solidity [secondary: snippet]. | — | — | — | eprint.iacr.org/2024/768 (403, not opened) |

**Answer.** No verified *generator* of verifiers was found, and no verified verifier with an
embedded bytecode interpreter. The verifiers with an interpreter (ours) or generated code
(halo2-solidity-verifier, snark-verifier, gnark export) are covered by audits only.

### Q5. Verifying a small VM or dispatch loop for all programs

| Example | Invariant structure | Well-formedness | Source |
|---|---|---|---|
| HOL-IMP `Compiler.thy` (Nipkow and Klein, *Concrete Semantics*) | `exec1` steps one instruction, defined only for `0 ≤ i < size P`. `exec` is its closure. Composition by `exec_appendR` and `exec_append_trans`, using relative jumps so code shifts. `acomp_correct`: compiled arithmetic leaves `aval a s` on the stack and ends at `size (acomp a)`. `ccomp_bigstep` by induction on big-step. | None needed: compiled code is well formed by construction, and the pc bound is part of `exec1` | [read] dists.isabelle.cit.tum.de/dist/library/HOL/HOL-IMP/Compiler.html |
| Jitterbug | A relation `σS ∼ctx σT` plus an invariant `Ictx`. Per-instruction obligation under `wf(codeS, ctx)` and `codeS[i] = insn`. Lean metatheorem. | `safe(codeS) ∧ wf(codeS, ctx)`: the BPF verifier's guarantees are assumed | [read] OSDI 2020 §4 |
| CertrBPF (Yuan et al., CAV 2022) | A Coq executable specification of the rBPF VM, refined to Clight with "the same stateful behavior". Isolation relies on the verifier's preflight checks and the VM's defensive runtime checks. | A verifier checks instruction syntax before the run | [secondary] link.springer.com/chapter/10.1007/978-3-031-13188-2_15; arxiv.org/pdf/2210.03432 |
| Mi-Cho-Coq, CakeML, WasmCert | Not opened (too large, or not looked up). | — | — |

Common pattern: a decidable `wf` checked before the run; an invariant that is a state relation
at instruction boundaries, indexed by pc; one lemma per instruction; one composition lemma. Our
`Qvm.wf` plus an abstract stack state per instruction (`q_sp`, `q_has_top` and defined slots,
known at each `k`) is that pattern, with the check's static state playing the role of `Ictx`.

### Q6. Cases where these approaches hit a wall

| Wall | Where | What they did | Bearing on us |
|---|---|---|---|
| Symbolic pc: evaluation explores every instruction or diverges | Serval §3.2, §4 [read] | `split-pc` before every fetch. An unconstrained pc is reported as a likely security bug. | Our pc is concrete by construction when `wf` holds. The check must *reject* (with a named error), never loop, when it does not. It does: `Except CErr`. |
| Optimised binaries 5x slower; no optimisations gives timeouts | Serval §6 [read] | More symbolic optimisations | Our cost is compiled evaluation of the check; see R2 below. |
| Bloated VCs, "hundreds of seconds" | Vale §3 [read] | A verified, custom VC generator; restricted normalisation | Already our design (a custom check, proved once). |
| Unrolling multiplies paths and gives only bounded guarantees | Kontrol [secondary]; hevm [secondary] | Loop invariants proved by induction | Not applicable to a concrete tape. Applies to coverage over symbolic `prog`, which needs the induction anyway. |
| Read-only content wrong because of linking | CompCert 2.5 [read] | Only definitive initialisers enter `romem` | `Linked` must fix the code bytes and length; see R5. |
| Kernel evaluation of a large check infeasible | our own SPEC §5.10 (35 s and 10 GB for 20,000 statements) | Coverage by triples; compiled check as a test (decision 25) | The unrolled interpreter adds prog.length iterations. Never make a per-key theorem depend on kernel evaluation of `gen`. |

No source was found where a check-follows-interpreter approach was abandoned for soundness
reasons.

---

## 3. What we could take

Ranked by expected effect on M2.

1. **Jitterbug's stepwise metatheorem as the shape of `interp_accepts`** (from Jitterbug §4).
   - **What.** Define `QBound k : SState`, the lower bound at the head of iteration `k`, as a
     function of the abstract machine state after `prog.take k` (stack depth, `q_has_top`,
     defined stack slots, `q_pc = base + offset k`). Prove one generic theorem: prologue
     obligation, plus `∀ instr, wfStep σa instr → Acc1 (QBound-of σa) (arm instr) (QBound-of
     (stepAbs σa instr))`, plus epilogue obligation, implies `Acc … (interp prog) …` for every
     `prog` with `Qvm.wf`. `Qvm.wf` should be literally `foldl` of `wfStep` over `stepAbs`.
   - **What it changes.** Arms become independent obligations, provable in parallel. The loop
     proof is written once, by induction on `prog`, via `Acc1.forN` with `T j := QBound j`.
   - **Effect.** Makes the M2 pass criterion "loop theorem for a symbolic program, no Yul" a
     fixed-cost item (estimate: one file of 150 to 250 lines) rather than per-program work.
2. **CompCert's per-primitive preservation lemmas for the ROM clause** (`romatch_store`,
   `romatch_storebytes`, `ec_readonly`).
   - **What.** One case lemma per memory-writing construct (`store`, `copyCd`, `copyM`, both
     call forms' output, the key load, `ret` if it writes): a write annotated `r[i..i+w)` with
     `r ≠ rom` leaves every still-defined ROM word's content unchanged.
   - **What it changes.** It makes explicit that the ROM invariant is the existing `DInv`
     specialised, with no new mechanism. It also finds any construct whose written range is
     not static (e.g. a call output sized by `returndatasize`).
   - **Effect.** Small, inside the sound proof. Prevents the one class of unsoundness CompCert
     avoids by permissions.
3. **CompCert's "definitive initialiser" rule, applied to bytes** (from `romem_for` and
   `definitive_initializer`).
   - **What.** The layout's ROM content lists only bytes the key load actually writes. The
     generator pads the payload so that every `mload(q_pc)` (32 bytes from the opcode byte) and
     every operand read lies inside written bytes. Alternatively, `rom` gets a variant
     `romByte a b` that requires only byte 0 to be defined and known, and erases to
     `byte(0, mload(a))`.
   - **What it changes.** It closes R1 below.
   - **Effect.** Possibly forces a byte difference from the Rust payload. The `romByte` variant
     avoids that.
4. **HOL-IMP's compiler lemmas for the quotient-expression-to-bytecode compiler.**
   - **What.** Relative offsets; `exec_append`-style sequencing of `Qvm.run` (`run_append`); a
     closed form `acomp_correct`: compiled code on stack `stk` ends with `eval e :: stk`.
   - **What it changes.** The algebra-side proof (PLAN Phase 5, last deliverable) gets a
     textbook shape.
   - **Effect.** Low risk. Probably about 100 lines for the basic instructions.
5. **Serval's "named failure" discipline.**
   - **What.** Give the check distinct `CErr` cases for "pc not static", "opcode byte differs
     from annotation", "operand differs", "inner-loop count not static". Add an unproved lint
     that runs `Qvm.wf` and the check on mutated bytecode (one flipped byte) and expects
     rejection.
   - **What it changes.** Debuggability; a negative test that the check really compares bytes
     ("no decoder" means nothing else does).
   - **Effect.** Small; catches an annotation path that never consults `rom`.
6. **Terminology from Leroy 2009.**
   - **What.** In SPEC §9 and §16, say "verified generator in Leroy's sense, built from untrusted
     planning code and verified validators (`checkL`, `Qvm.wf`, the fixpoint check)". Reserve
     "certifying" for emitting a certificate. Cite §2.2 of the CACM paper.
   - **Effect.** Precision only.
7. **CertrBPF's split between preflight verifier and defensive checks**, as a cross-check.
   - **What.** A test that Rust's offline stack check and `Qvm.wf` agree on the Nightfall and
     fixture programs, and on mutated programs.
   - **Effect.** Finds port drift in `wf`. Cheap.

**Do not take**

- **Serval's trusted interpreter-as-specification and SMT back end.** It makes the interpreter
  part of the trusted base, and it is bounded (no unbounded loops). Our check is proved sound
  against powdr's Yul semantics.
- **Bounded unrolling (hevm, Kontrol)** for the symbolic-program case. It gives a bounded
  guarantee. Coverage must hold for every well-formed program.
- **Vale's normalisation of the checker inside the kernel for a specific program.** SPEC §5.10
  measured kernel evaluation as infeasible at scale, and `native_decide` is excluded (§13.1).
  Keep the compiled check as a test (decision 25).
- **CompCert-style permissions in the memory model.** The EVM has none, and changing the vendored
  powdr semantics would break ADR 0005.
- **A hand proof of the dispatch loop against Yul** (the earlier Phase 5 plan). Nothing found
  argues for it over decision 47. Jitterbug and HOL-IMP do the for-all-programs part at the
  level of an abstract machine, which is where `interp_accepts` puts it.

---

## 4. Open risks the comparison raises

| # | Risk | Raised by | What would falsify it in the prototype (`formal/prototype-qvm`, at commit a268dc8e) |
|---|---|---|---|
| R1 | **Tail reads past the ROM region.** `byte(0, mload(q_pc))` reads 32 bytes. For the last 31 bytes of the program, part of the read lies past the bytes `extcodecopy` wrote. Those bytes are not "defined bytes of the region equal to `w`", so the check rejects, and `gen` fails on correct programs. Operand reads near the end have the same issue. | CompCert's definitive-initialiser rule; byte-level reading of §7.1 | Run the check on a well-formed program whose last instruction is within 31 bytes of the payload end, and whose region's last word was previously written by another region. If the check rejects, take idea 3. If it accepts, find out why (it should not). |
| R2 | **Cost of the unrolled interpreter in the compiled check.** Each of `prog.length` iterations must erase to the full `switch` (all used arms, including the circuit-specific native arms). Comparing erasures is O(switch size) per iteration, on top of the measured statements × entries cost. | Serval §6 (5x slowdown from code shape); SPEC §5.5 measurements | Time `gen` on the Nightfall bytecode length with the full arm set. Falsified if it exceeds, say, 60 s compiled, or if DSet entries grow with `k` (the stack region should keep them constant). |
| R3 | **"For every well-formed program" is not free.** Decision 47 removes the Yul proof, not the induction over programs. If `QBound k` cannot be stated as a function of an abstract machine state (e.g. because which slots are defined depends on more than stack depth), the loop proof degenerates into per-program reasoning. | Jitterbug Definition 4 and Theorem 1 | M2's pass criterion as written: `interp_accepts` for a symbolic `prog` over the kernel instructions, with no per-program lemma. Falsified if the proof needs a hypothesis that is not decidable by `Qvm.wf`. |
| R4 | **Writes with a non-static range overlapping the ROM region.** The invariant depends on the check killing overlapped words. A construct whose written range is not static breaks it silently, because there is no permission system behind it. Candidates: a precompile output sized at run time, `returndatacopy`, `mcopy` with a computed length. | CompCert `romatch_store` and `ec_readonly` | In the soundness proof's new ROM clause, list every write case. Falsified if any case needs an assumption beyond the annotation. Test: a layout where a call output region overlaps the ROM region; the check must reject the later `rom` read. |
| R5 | **`Linked` must fix length as well as bytes.** `extcodecopy` pads with zeros past the end of code. If `Linked` states only a prefix, or the copy uses offset 1 (as §7.1 writes: `extcodecopy(vk, VK_MPTR, 1, n)`) and `n` exceeds code size − 1, the ROM content is not the payload. | CompCert 2.5 const-global linking issue | Check that `Linked` implies `extcodesize(vk) ≥ n + 1` and states the bytes `[1, n+1)`. Test: deploy a truncated key contract in revm; the verifier must reject, or the `extcodehash` guard must catch it. |
| R6 | **Arms whose control depends on runtime values.** Any arm with a data-dependent branch (e.g. a native arm testing a field value) produces an `ifNZ` join inside iteration `k`. Joins cost entries (5,000 joins took 22 s in §5.5) and may make `q_sp` or the defined set unknown. Then the next opcode cannot be selected statically. | Serval's state merging on the pc | Inventory the native arms (permutation, lookup, gates) for data-dependent `if`. Falsified if any arm joins on a register the dispatch reads. |
| R7 | **Per-key headline theorem versus kernel evaluation.** fiat-crypto-style instantiation needs `gen I = .ok A` as a hypothesis. Discharging it in the kernel for the deployed key is infeasible (§5.10). The interpreter adds prog.length iterations to that. | Vale's reliance on normalisation; SPEC §5.10 | Not a falsifier, a statement check: confirm the headline stays conditional on `gen I = .ok A` and is never closed by kernel evaluation for Nightfall. |
| R8 | **Annotation and bytes compared, but not decoded.** "No decoder" means correctness rests on the check comparing every opcode and operand byte that the Yul arm reads. An arm that reads an operand with `mload` but whose annotation does not route through `rom` would be checked as an ordinary memory read of a "meaningful" slot. That is sound, but it loses the static value, and the following loop count becomes unknown. This is a completeness issue, not soundness. | Serval (concrete values maximise partial evaluation) | Mutation test (idea 5). Falsified if flipping an operand byte leaves the check accepting with unchanged annotations. |

---

## 5. Sources and access status

| Source | Status |
|---|---|
| Nelson et al., *Scaling symbolic evaluation for automated verification of systems code with Serval*, SOSP 2019. https://jamesbornholt.com/papers/serval-sosp19.pdf | Opened; full text read via pdftotext |
| Nelson et al., *Specification and verification in the field: Applying formal methods to BPF just-in-time compilers in the Linux kernel* (Jitterbug), OSDI 2020. https://files.usenix.org/s3fs-public/cdn/osdi20-nelson.pdf | Opened; §4 read |
| Fromherz et al., *A verified, efficient embedding of a verifiable assembly language*, POPL 2019. https://microsoft.com/en-us/research/uploads/prod/2018/12/popl19-vale.pdf | Opened; §3 read. The CMU mirror timed out. |
| Leroy, *Formal verification of a realistic compiler*, CACM 2009. https://xavierleroy.org/publi/compcert-CACM.pdf | Opened; §2.2 read |
| Leroy, *Formal certification of a compiler back-end*, POPL 2006 | Title only, from CACM references; not opened |
| CompCert `backend/ValueAnalysis.v`, `backend/ValueDomain.v`. https://github.com/AbsInt/CompCert | Opened (raw files); `romatch`, `loadv`, `romatch_store` read |
| CompCert `Changelog.md`. https://raw.githubusercontent.com/AbsInt/CompCert/master/Changelog.md | Opened; read via a summariser |
| Verasco | Not opened |
| Nethermind blogs: https://www.nethermind.io/blog/who-verifies-the-zk-verifier-nethermind and https://www.nethermind.io/blog/we-verified-the-verifier-a-first-for-zero-knowledge-proof-systems | Opened |
| Clear. https://github.com/nethermindeth/Clear | Opened (README) |
| Kolozyan et al., *SoK: ZKP Security Tools and Verification*, arXiv 2607.23752. https://arxiv.org/abs/2607.23752 ; https://arxiv.org/html/2607.23752 | Abstract opened; HTML first 100k characters, via a summariser |
| IACR ePrint 2024/768. https://eprint.iacr.org/2024/768 | 403, not opened; snippet only |
| Linea audits: https://www.openzeppelin.com/news/linea-verifier-audit-1 ; https://consensys.io/diligence/audits/2023/06/linea-plonk-verifier/ | Not opened; search summary only |
| halo2-solidity-verifier. https://github.com/privacy-scaling-explorations/halo2-solidity-verifier | Opened (README) |
| snark-verifier. https://github.com/axiom-crypto/snark-verifier | Opened (README) |
| ArkLib. https://github.com/Verified-zkEVM/ArkLib | Opened (README) |
| SP1 and Nethermind: https://blog.succinct.xyz/nethermind-lean/ ; RISC Zero: https://x.com/RiscZero/status/1892260221310878032 | Not opened; search summary only |
| hevm: https://hackage.haskell.org/package/hevm-0.55.1/changelog and CLI help on Hackage; https://hevm.dev/symbolic-execution-tutorial.html | Tutorial opened (no loop content); flags from search summary |
| Kontrol: https://docs.runtimeverification.com/kontrol/cheatsheets/kontrol-cheatsheet ; https://runtimeverification.com/blog/formally-verifying-loops-part-1 | Not opened; search summary only |
| De Angelis et al., arXiv 1309.5139. https://arxiv.org/abs/1309.5139 | Abstract opened |
| Lisitsa and Nemytykh, *Verification of Programs via Intermediate Interpretation*, VPT 2017. https://arxiv.org/abs/1708.09002 | Abstract opened |
| De Angelis et al., 2016 IASI report (the "removal of the interpreter" and Futamura wording) | Not opened; search snippet only |
| HOL-IMP `Compiler.thy`. https://isabelle.in.tum.de/dist/library/HOL/HOL-IMP/Compiler.html (redirects to dists.isabelle.cit.tum.de) | Opened |
| CertrBPF: https://link.springer.com/chapter/10.1007/978-3-031-13188-2_15 ; Femto-Containers https://arxiv.org/pdf/2210.03432 | Not opened; search summary only |
| Mi-Cho-Coq, CakeML, WasmCert, Bedrock2/Rupicola on table-driven code, Aztec Honk verifier | Not looked up or nothing found |

Privacy: the queries used only generic technical terms and the public names of the projects
above.
