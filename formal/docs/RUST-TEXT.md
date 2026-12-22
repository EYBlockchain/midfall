# Equality of the Lean generator's text with the Rust generator's: design

**Status: not pursued** (PLAN §3 decision 98). The files of the two generators are compared instead.
This is kept as a record of what a proof would take.

Written on 2026-12-22 by Fable 5.2 for PLAN §3 decision 98. The next section says what the first
experiment changed; where it and the rest differ, it is right. R is the repository root, F is
`R/formal`, S is a scratch folder that is not kept. Rust paths are under
`R/proofs/solidity-verifier/` at the pin `33281c58`. Each claim is marked **Fact** (with a file and
line, or a command) or **Judgement**.

## Result of stage 0 (2026-12-22), and what it changes

The experiment of §6 was done on the key contract. Both tests pass.

- **Test A.** A reader of 166 lines turns Rust's own template file into a Lean function. Its output is
  the Rust generator's key contract, byte for byte, on all 38 at hand (37 recorded, and Nightfall's).
- **Theorem B**, with the three standard axioms: for every plan of a key contract whose name is Rust's,
  the text of `gen` is the text of the template. Cost: 125 lines for the 31 template lines that are
  code (4 for each; the limit was 8), and 106 lines that serve every template. It takes 18 seconds.
- **Controls:** with one byte, one offset or one space changed in the template, the proof fails.

Three changes to the design follow.

1. **The theorem is proved byte for byte.** `gen` already prints Rust's exact bytes, and the proof has
   no use for the freedom to ignore white space and comments. So `codePieces` and `SameCode` (§1.2)
   and the assumption that solc ignores such differences are not needed, unless a later part cannot be
   proved without them. Two new trusted definitions and one assumption less.
2. **A template is compiled, not interpreted.** `askama% "file"` reads the file when Lean compiles, as
   askama does when Rust compiles, and gives a Lean function on a typed record. There is no
   environment of values; the kernel sees the function, and `#print` shows it to an auditor.
3. **Long texts stay cut into lines.** The kernel refuses to compare strings of several thousand
   characters. The proof's normal form has one string for each line, and that is enough.

**What it does not show:** the record that fills the template was written by hand here. In Rust,
16,500 lines compute it. Their model (stage 1) and the proofs about it (stage 3) are the bulk of the
work, and this experiment says little about their cost.

## 0. Summary

- **Target, as the user settled it:** for every key that the generator accepts, the Rust
  generator prints the same two texts, "ignoring whitespace and comments".
- **A theorem about the Rust program itself is not reachable today** (Judgement, §4a, §4c).
  It needs the Rust code as a Lean object made by a tool. No tool that can read this code is
  on this machine, and the two candidates cannot translate text formatting, which is what a
  generator of text mostly does.
- **The strongest statement that can be finished** is about `Rust.generate`, a Lean
  function written to follow the Rust source function by function, whose templates are the
  Rust template files themselves. Trust, in one sentence: *we prove that our generator
  prints the same code as a Lean transcription of the Rust generator; that the
  transcription behaves as the Rust program does is checked by people who read the two side
  by side and by running both on test keys, and is not proved.*
- **Recommended route:** (b) with the templates as data, in four stages (§5). Stage 2 gives
  the theorem for every accepted key with almost no proof, because the generator compares
  its own text with the transcription's and refuses when they differ. Stage 3 proves that it
  never refuses for that reason.
- **No confirmed difference between `gen` and Rust was found on an accepted key.** Four
  conditions were found without which the statement is false as first written (§3), and
  three places that this study could not close by reading (§8).

## 1. What "modulo formatting" means

### 1.1 The existing reader is too coarse

- **Fact.** `F/Midfall/Spec/Text.lean:93-101`: a token is a name, a number **by its
  value**, or a sign. `wordTok` (`:125-132`) replaces a constant's name by its value.
  So `0x20`, `32` and `WORD_BYTES` are one token.
- **Fact.** The same reader compares the Solidity lines around the assembly blocks as exact
  strings, indentation included (`expect`, `:262-265`; `readVerifier`, `:357-396`). So it is
  also too fine: it refuses a text that differs by one space in the shell.
- **So** it cannot serve. The user's sentence fixes names, the spelling of numbers, the
  order of declarations and empty blocks. A new relation is needed.

### 1.2 The relation (new trusted definition, about 40 lines)

```lean
namespace Midfall.Spec.RustText

/-- A piece of a text. Spellings are kept: `0x20` and `32` are different pieces. -/
inductive Piece
  | word (s : String)   -- a longest run of letters, digits, `_`, `$`, as written
  | sign (c : Char)     -- any other character that is not white space
  | str (s : String)    -- a string literal `"…"`, whole
  | live (s : String)   -- a comment that solc does not skip: it contains `@solidity`
  deriving DecidableEq

/-- White space: space, tab, carriage return, newline. -/
def isSpace (c : Char) : Bool := c = ' ' || c = '\t' || c = '\r' || c = '\n'

/-- The pieces of a text. A `//` outside a string starts a comment that ends at the line's
    end (the characters of `Text.isLineEnd`). An inert comment gives no piece. -/
def codePieces (text : String) : List Piece := …

/-- **The two texts are equal, ignoring white space and comments.** -/
def SameCode (s t : String) : Prop := codePieces s = codePieces t

end Midfall.Spec.RustText
```

- **Why comments that contain `@solidity` are kept.** solc reads
  `/// @solidity memory-safe-assembly` as an instruction. The existing reader already makes
  this distinction (`Text.isInert`, `Text.lean:224`). **Fact:** the 75 recorded files have
  no block comment `/*`, and only three string literals, `"memory-safe"`, `"invalid vk"`,
  `"invalid quotient"` (script in §9). A `/*` gives the signs `/` and `*`, so a text with a
  block comment is never called equal to one without: the relation errs on the strict side.
- **Cheap facts to prove with it:** it is an equivalence; `s = t → SameCode s t`. So the
  byte test of today implies it on every tested key, and the theorem never asks for more
  than the test did.
- **Test for the definition:** compare `codePieces` with solc's own scanner on the
  recorded files, as `tools/solctokens.py` does for the existing reader.

### 1.3 What the weaker relation makes easier, and what it does not

- **Easier. Fact:** 1,506 of the 3,705 template lines hold only a comment, and 196 are
  blank. In the 75 recorded files 34% of the bytes are comments and 29% are white space
  outside comments (script in §9). No proof is owed for them.
- **Easier.** The mechanics of register D4 (which blank lines survive, the four extra
  spaces of an included partial, padding that aligns arguments, no final newline) need no
  proof on the Lean side. `gen` may then also print a tidier text later without breaking
  the theorem.
- **Not easier: everything else.** Names, `0x0780` against `0x780`, decimal against hex,
  the order of constants, loops that are printed although they cannot run.
- **Not easier: the Rust side must still be modelled to the byte.** **Fact:** the Rust
  generator takes decisions on its own intermediate text. The choice of native gates adds
  `line.len() + 1` over printed lines (`src/lowering/quotient.rs:617-619`) and counts
  substrings such as `mload(` (`:622-637`); helpers are included by a search for `q_pow5(`
  in printed lines (`:93-118`); a cache is keyed by printed expressions
  (`quotient_numerator/yul_emit.rs:1113-1122`). A model that forgot white space inside
  would choose other gates.
- **Not easier: template trimming cannot be ignored.** A trim marker can pull a line of
  code up behind a `//` comment, which would delete it. D4 records the harmless direction
  (a comment pulled up behind `}`). So the template reader must be exact about line ends.
- **One new assumption comes with it.** With byte equality, the Rust text and `A`'s text
  are one string. With `SameCode` they may differ, so "solc compiles two texts with the
  same pieces to the same code" joins the list of §8 of ARCHITECTURE.md. The compiled
  bytecode may still differ in its last bytes, where solc puts a hash of the source file.
  **Judgement:** small and standard; and as long as the byte test passes it is not used.

## 2. The statements

```lean
namespace Midfall

/-- What the Rust generator is given: `try_new(params, vk, config)` then `render(options)`,
    built with a set of cargo features (`builder/api.rs:33-78`, `builder/render.rs:23-55`). -/
structure Rust.Input where
  vk : Halo2.VerifyingKey (Fr r) Bytes   -- the Reference port's key type; points as 128 bytes
  g2 : Bytes                             -- `params.g2()`
  sG2 : Bytes                            -- `params.s_g2()`
  config : Rust.GeneratorConfig          -- num_instances, num_committed_instances, accumulator
  options : Rust.RenderOptions           -- vk, quotient, diagnostics
  features : Rust.Features               -- truncated-challenges, outer-fewer-point-sets, …

/-- Why Rust gave no texts: a returned `GeneratorError`, or a panic, with its place. -/
inductive Rust.Failure | err (what : String) | panic (where_ : String)

/-- **The transcription of the Rust generator** (new, trusted, large; §4b). Release profile,
    64-bit `usize`, the hash as a parameter. Returns the verifier's and the key's text. -/
def Rust.generate (H : Halo2.Hash) : Rust.Input → Except Rust.Failure (String × String)

/-- **The Rust input that `I` stands for** (new, trusted, about 30 lines): one committed
    instance column, the options of `I.render`, the feature set of `Features.of I.render`. -/
def Rust.inputOf (I : Spec.GenInput) : Rust.Input

/-- **Rust text.** If the generator succeeds in the layout `pin`, the transcription of the
    Rust generator returns two texts, and they are the generator's, ignoring white space
    and comments. -/
def Statements.RustText (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : Spec.GenInput) (A : Spec.Artifacts),
    gen H I = .ok A → I.render.layout = .pin →
    ∃ v k, Rust.generate H (Rust.inputOf I) = .ok (v, k) ∧
      Spec.RustText.SameCode A.verifierSol v ∧ Spec.RustText.SameCode A.vkSol k

/-- Stage 2 (§5): the generator that compares its texts with the transcription's. -/
def genChecked : Generator := fun H I => do
  let A ← gen H I
  if I.render.layout = .raised then return A
  match Rust.generate H (Rust.inputOf I) with
  | .ok (v, k) =>
      if codePieces A.verifierSol = codePieces v ∧ codePieces A.vkSol = codePieces k
      then return A else throw ⟨"differs from the Rust generator's text"⟩
  | .error e => throw ⟨s!"the Rust generator gives no text: {repr e}"⟩

theorem genChecked_rustText : Statements.RustText genChecked     -- stage 2: by unfolding
theorem gen_rustText        : Statements.RustText gen            -- stage 3: the real work
```

New trusted definitions, all of them: `Piece`, `codePieces`, `SameCode`; `Rust.Input`,
`Rust.GeneratorConfig`, `Rust.RenderOptions`, `Rust.Features`, `Rust.Failure`,
`Rust.inputOf`; `Rust.generate` with what it uses: the template texts (data), the template
reader `Askama.render`, the model of Rust's number formatting `Rust.Fmt`, and those parts
of the Reference port that it calls (already trusted and audited: the key type, the degree
of the constraint system, the blinding rows, the queries).

What the statement does **not** say: anything for the layout `raised` (its text differs
from Rust's on purpose); anything about a debug build of Rust (§3); the converse.

## 3. Four conditions without which the statement is false

Found by writing the statement against the code. None is a bug of `gen`.

1. **Layout.** `raised` is not a Rust option (**Fact:** `Spec/Input.lean:70-82`). `gen`
   accepts it and prints other addresses and a guard. Hence `I.render.layout = .pin`.
2. **The hash.** `gen` prints two hashes made with its parameter `H`. Rust uses Keccak-256.
   Hence `Rust.generate` takes `H` too. That `H` is Keccak stays a fact of deployment, as
   in every other statement (`Statements.lean`, "What none of them says").
3. **The Rust build.** "The Rust generator" is not one function. **Facts:** its output
   reads cargo features at five places (`lib.rs:32,42,51,58`, `artifacts.rs:117,275`,
   `vk.rs:337`); it has 16 `debug_assert` sites that panic only in a debug build (for
   instance `layout/memory.rs:97-103`, `protocol/mod.rs:655`, `artifacts.rs:179`); the
   workspace profile sets `overflow-checks = false` for benches (`R/Cargo.toml:57-58`), and
   the default release build wraps where a debug build panics. The recorded outputs are
   from the release profile (`corpus/pin-outputs/MANIFEST.md:3`). Hence `Rust.generate` is
   the **release** build, and `Rust.Features` is part of its input.
4. **The width of `usize`.** `GenInput` counts in natural numbers; Rust in 64 bits on this
   machine and in 32 on others. Hence the model fixes 64 bits and uses Lean's `UInt64`,
   `UInt32`, `UInt16` with their wrapping arithmetic, which is what the release build does.
   A count that does not fit makes `Rust.inputOf` meaningless; `gen` already refuses such
   inputs through its table limits (**Judgement**, to be proved in stage 3).

## 4. The routes

Sizes used below. **Facts:** `src/` without `tests.rs`, `test.rs`, `evm.rs` has 22,510
lines, of which about 16,500 are outside test modules; in them about 350 `format!` and
`write!`, about 260 closures, about 370 iterator calls, about 480 `expect`, `unwrap`,
`assert`, `panic!`; one `RefCell` (`yul_emit.rs:57`); `HashMap` in 5 files (`S/count.sh`,
`S/tpl.sh`). `F/Midfall/Gen` and `F/Midfall/Ir/Blocks` together have 15,380 lines.

### 4a. Extraction of the Rust code by a tool (Aeneas with Charon; hax)

- **What becomes trusted:** the tool's translation; a hand-written Lean model of every
  library function the tool leaves opaque. **What stays tested:** those models.
- **Software: none of it is here. Fact:** `which charon aeneas cargo-hax opam nix` finds
  nothing; the only Rust toolchain is stable 1.90.0 without `rustc-dev`.
- **Fact (public pages, §7):** Aeneas "functionalizes a subset of safe Rust"; Charon wants
  the nightly `nightly-2026-11-25` with `rustc-dev`, `llvm-tools`, `rust-src`, `miri`;
  Aeneas is built with OCaml 5. hax forbids `&mut` in return types and under aliasing, and
  its README recommends going through Aeneas for Lean.
- **Checked against the actual code:**
  - *`format!`.* **Fact:** stable rustc lowers `format!("{:x}", n)` to
    `core::fmt::rt::Argument::new_lower_hex::<usize>(&n)`, then
    `Arguments::new_v1::<1, 1>(pieces, args)`, then `alloc::fmt::format` (experiment
    `S/mir/t.mir`). `Argument` hides its value behind a function pointer. No tool
    translates the body of `core::fmt`. All three calls would be opaque and modelled by
    hand, as would every `impl Display` (5 of them, `encoding/mod.rs:634`).
  - *askama.* The derive macro turns each template into one large `render_into` that calls
    `write!` on a `&mut impl fmt::Write`. Same problem, about 490 times.
  - *Closures and iterators.* About 260 closures. **Judgement** from the public pages:
    Aeneas's support is not announced as complete; hax models a fixed list of iterator
    methods in its own library, written for F*.
  - *`RefCell`* (`yul_emit.rs:57`, the cache of names): interior mutability, outside
    Aeneas's subset.
  - *`HashMap`, `HashSet`, `BTreeMap`, `ruint::U256`, `sha3`, `midnight-proofs`:* opaque,
    each a model by hand. `Expression::evaluate` takes six closures.
- **Would pass (Judgement):** `AccumulatorEncoding::validate_for_num_instances`
  (`api.rs:166-192`), `fixed_scalar_count` (`:196-211`), `limb7_index`
  (`vm/mod.rs:3518-3526`), `QuotientProgramBuilder::u16`, `u24`, `push_stack`, `pop_stack`
  (`vm/mod.rs:1758-1778`), most of the arithmetic of `layout/memory.rs`.
- **Would not pass (Judgement):** `fmt_hex` (`encoding/mod.rs:625`), the filters `hex` and
  `hex_padded` (`render/models.rs:907-926`), `estimate_native_yul_gas`
  (`quotient.rs:622`), `limb7_base_candidates` (`vm/mod.rs:3502`), all of `kzg/mod.rs`
  and `yul_emit.rs` (209 `format!`), both `render` functions.
- **Effort (Judgement):** not estimable before a trial; the models of `core::fmt`, of the
  iterators and of the maps are themselves a hand port of some thousand lines, and the
  functions that print would still not go through.
- **Main risk:** months spent to extract the arithmetic, which is the part least likely to
  be wrong, while the text stays hand-modelled. **Verdict:** not the main route; a later
  option for leaf functions (stage 4).

### 4b. A literal Lean model, audited line by line, and a theorem that `gen` equals it

- **How far `gen` already is such a port. Judgement:** its planner is a careful port with
  Rust line references (49 in `Plan/Protocol.lean`, 38 in `Quotient/Shapes.lean`), but it
  is not shaped like the Rust. Three examples. **Facts:** Rust computes the memory map
  with a phase allocator and a `BTreeMap` of cursors (`layout/memory.rs:347-361`), Lean
  with closed formulas (`Gen/MemoryMap.lean`, 387 lines against 1,062); Rust builds text
  from templates and strings, Lean from builders of annotated code and one printer
  (`Gen/Print.lean`); the quotient compiler works on a normal form that Rust does not have
  (PLAN §3 decision 55). And `gen` has no panics: each became an error or was left out
  (`Gen/MemoryMap.lean:41-44` says the map's validation is not ported).
- **So what the model adds.** A second rendition that an auditor can lay beside the Rust
  file, function for function; and a theorem that takes `gen`'s own structure out of what
  must be trusted for the text. **What it does not add:** it is written by the same team
  from the same reading. A misreading shared by both is found only by the tests of the
  model against the real program (§4d). This must be said wherever the theorem is cited.
- **Templates as data. Facts:** the templates use a small part of askama: `if`/`else`
  (131), `for` (30), `match`/`when` on `Option` (16), `let` (4), `include` (17),
  expressions (489) with the filters `hex` (277) and `hex_padded` (34), `loop.index0`,
  `loop.first`, `loop.last`, `+ * > != && || .len()`; 411 tags trim on the left, 4 on the
  right; one template comment (`S/tpl.sh`). The 3,705 lines then need **no hand port**:
  the files are embedded as they are, and a reader of about 500 lines gives them meaning.
  The model fills the record that the template reads (`Halo2Verifier`,
  `render/models.rs:420-555`; `Halo2VerifyingKey`, `:238-256`).
- **What must be written (Judgement, lines of Lean without documentation):**

  | Part | Lines |
  | --- | --- |
  | `codePieces`, `SameCode`, their lemmas | 150 |
  | Template syntax tree, reader, `Rust.Fmt` (`{:x}`, `{:#x}`, `{:0w$x}`, `{}`) | 700 |
  | Templates as data (generated from the files, checked against their hashes) | 0 by hand |
  | Model of plan and layout (`plan.rs`, `vk.rs`, `layout/`, `protocol/`, `abi/`, `encoding/`, `artifacts.rs`, `models.rs`; v1 options only) | 3,500 |
  | Model of the opening text (`kzg/mod.rs`) | 1,500 |
  | Model of the quotient (`quotient.rs`, `yul_emit.rs`, `vm/mod.rs`) | 4,500 |
  | Audit record, as `port-audit.md` | 1,000 |
  | Proof that `gen` equals it (stage 3) | 25,000 to 45,000 |

- **Trusted:** the model and its inputs (§2). **Tested:** model against Rust (§4d).
- **Main risk:** the quotient compiler. Rust prints identities as text and parses them
  back (register D1); the model must do the same, and the proof must relate that to the
  normal form. **Software:** none.

### 4c. A Lean semantics for MIR, as stable rustc can print it

- **Fact:** `rustc +1.90.0 --emit=mir` works here. Three small functions (19 lines of
  Rust, in the style of `fmt_hex` and `limb7_base_candidates`) give 344 lines of MIR
  (`S/mir/t.rs`, `t.mir`).
- **Fact:** that MIR calls `core::fmt::rt::Argument::new_lower_hex`, `format`, and the
  iterator and `HashSet` functions by name, without their bodies. They are in `std`, which
  is shipped compiled.
- **Judgement:** a proof about the program needs those bodies. They use raw pointers, the
  allocator and function pointers, so the semantics would be one of unsafe Rust. The
  printed MIR is not a stable format and has no parser in Lean. The generator's own MIR
  would be some hundred thousand lines. This is a research project of its own.
- **Trusted then:** the MIR semantics, the parser, rustc's later passes. **Verdict:** no.

### 4d. A much stronger test (kept only as support)

- **What:** many generated keys, both generators run, the pieces compared; and measured
  branch coverage of the Rust code on the accepted class.
- **What it establishes:** every branch of the Rust code was taken at least once with
  equal output. **What it does not:** equality on a key that takes the same branches with
  other numbers (a width that changes at `0x10000`, a count that crosses 255), nor on
  combinations of branches. It is not a proof, and the user asked for one.
- **Its place in the recommendation:** it is the evidence for the one thing that stays
  trusted, that `Rust.generate` is the Rust program. It should compare the **model**, not
  only `gen`, with Rust, and at more places than the final text: the render record, the
  memory map, the quotient program.
- **To write:** a Rust helper outside the crate that builds random small circuits through
  the public API, as `corpus/pin-outputs/helper/src/defects.rs` does, and exports them;
  about 600 lines of Rust and 300 of Lean. Internals have no public path (**Fact:**
  MANIFEST.md:23), so dumping the render record needs a scratch crate that includes the
  sources unmodified, as decision 61 already notes.
- **Software. Fact:** `-C instrument-coverage` is in stable rustc, but the reader of its
  output is not installed (`rustup component list --installed` has no `llvm-tools`); Apple
  ships `llvm-cov` 21 while rustc 1.90 uses LLVM 20.1.8, so it may or may not read the
  profile. Coverage may need one download (§7).

### 4e. Splits

- **Key contract proved, rest tested.** One template of 96 lines and `Gen/KeyContract.lean`
  (251 lines). Cheap, and it is the first experiment (§6). The key's *words* still come
  from the whole planner, so the proof covers the text around given words.
- **Templates and layout proved, Rust-built strings tested.** **Judgement:** it leaves out
  the half of the Yul that is most irregular (`kzg/mod.rs`, `quotient.rs`, `yul_emit.rs`)
  and so the part where a difference is most likely.
- **Equality checked at run time, proof by family later.** This is stage 2 and 3 below. It
  is the only split that gives the full statement for every accepted key at once.

## 5. Recommendation

Route (b), templates as data, with the generator checking itself until the proof is whole.
The project already works this way: `gen` refuses a contract whose text does not read back
as its tree (`Gen/Printable.lean`), and `gen_printedText` follows from that test
(`Proofs/Text/Stage.lean:97-99`); PLAN §3 decision 2 allows such a check when `Coverage`
proves that it passes.

| Stage | What is done | Exit test | Stop rule |
| --- | --- | --- | --- |
| 0 | The experiment of §6: template reader, key contract | The reader prints Rust's key contract byte for byte on all recorded keys; `SameCode` proved for every key plan | If the reader needs more than 800 lines, or the proof more than 8 lines per template line that is not a comment, revise the estimates of §4b before stage 1 |
| 1 | `Rust.generate` whole, for the v1 options, with every panic as a `Failure`; audit record; `midfall-corpus --rust-model` | The model's two texts equal Rust's **byte for byte** on the 23 circuits, on Nightfall's key, and on the four `defects` outputs; it returns `panic` on the inputs of F19 and on `ethereum-signature`-like refusals where Rust does | If a Rust function cannot be transcribed without a judgement call on Rust's library (sort stability, hash order), stop and write the case into the register |
| 2 | `genChecked`, `genChecked_rustText`; the eight statements other than `Coverage` moved to `genChecked` (each follows from `gen`'s, since `genChecked` returns `gen`'s result) | `RustText genChecked` with the three standard axioms; `genChecked` accepts all recorded keys and Nightfall's | None expected: this stage is small |
| 3 | `gen_rustText`, one block family at a time: key contract, constants and shell, transcript, key load, Lagrange, opening, quotient | Each family's lemma closes; at the end `genChecked = gen` on `pin`, so `Coverage genChecked` | If a family costs more than three times its estimate, keep the run-time check for it and say so in ARCHITECTURE.md §8 |
| 4 (optional, needs §7) | Charon and Aeneas on the leaf arithmetic; prove the model's functions equal to the extracted ones | The functions named in §4a extract and are proved equal | If fewer than half of them extract in a week, drop the stage |

- **Most assurance for least work: stage 2.** After stages 0 to 2 (about 11,000 lines,
  none of them a hard proof) the sentence "for every key the generator accepts, the Rust
  transcription prints the same code" is a theorem. What is open until stage 3 is only
  whether the generator might refuse a supported key because the texts differ; that is
  then tested, on the corpus and on the keys of §4d, and each such refusal would be a
  found difference, never a wrong contract.
- **Headline statements.** `Statements.RustText` is new, and `Coverage` for `genChecked`
  is open between stages 2 and 3. Both need the user's yes (decision 66). `gen` and its
  nine theorems do not change.
- **Rules for the model, so that the audit means something:**
  1. One Lean function for one Rust function, same name, same order of statements, the
     Rust lines in its docstring.
  2. Rust's integer types as `UInt64`, `UInt32`, `UInt16`, `UInt8`; `as` casts as
     truncations; `checked_` and `saturating_` operations as themselves.
  3. Every `expect`, `unwrap`, `assert!`, `panic!`, index out of range and division by zero
     returns `Failure.panic` with the Rust line. `debug_assert` is left out, with a note.
  4. `HashMap` and `HashSet` as lists of pairs, with a comment at each use that the Rust
     only looks up or sorts before it iterates. **Fact:** this holds at the pin for all of
     them (`limb7_base_candidates` sorts, `vm/mod.rs:3513`; `try_quotient_bilin7_row_subshape`
     sorts, `:3338-3339`; the others are only searched), and every unstable sort is on
     plain integers, where ties cannot be seen (`S/g.sh 'sort'`).
  5. No definition of `Gen/` may be used by the model. The Reference port's key type and
     its functions on the constraint system may, since they are audited already.
  6. The model is written by someone who has not written the matching part of `gen`, as
     far as the team allows; the audit by a third reader.
- **What must not be said:** that the Rust generator is verified, or that the equality is
  proved "for the Rust program". The sentence of §0 is the one to use.

## 6. The first experiment (no new software)

Goal: confirm or refute that templates can be data with a small reader, and measure what a
proof of `SameCode` costs per template line. Two to three days.

1. **Data.** `templates/contracts/Halo2VerifyingKey.sol` (96 lines). It uses `for` over
   tuples, `let`, `loop.index0`, `hex`, `hex_padded(4)`, `hex_padded(64)`, `.len()`, `+`,
   `*`, and left trims (lines 69-90).
2. **Syntax tree.** `inductive Node | text (s) | expr (e) (filter) | forIn (pat) (xs) (trimL
   trimR) (body) | letIn … | ifElse … | matchOpt … | includeAt …`. A script outside Lean
   cuts the file at `{{`, `{%`, `{#` and writes the tree as a Lean term with one string per
   line of text. A compiled test checks that printing the tree back gives the file, and
   that the file's SHA-256 is the pin's.
   **Fact, why not in the kernel:** `include_str` works in Lean 4.35 (6,478 characters
   read), but `decide +kernel` on a simple count over that string fails with "deep
   recursion" (`S/lean/T.lean`). So the text must reach the proofs as short strings.
3. **Reader.** `Askama.render : Env → List Node → Except String String` with askama 0.12's
   rule for `-`: remove all white space next to the tag on that side. `Rust.Fmt.lowerHex`,
   `hexPadded` as `render/models.rs:907-926`.
4. **Record.** `structure Rust.Halo2VerifyingKey` as `render/models.rs:238-256`, filled
   by hand from `gen`'s `KeyPlan` for this experiment only.
5. **Test A (the reader).** For every directory of `corpus/pin-outputs` with a key
   contract: `Askama.render` gives `Halo2VerifyingKey.sol` **byte for byte**. A failure
   here is a misunderstanding of askama and refutes nothing else.
6. **Theorem B.** For every `P : KeyPlan`:
   `SameCode (solText (keyLines P)) (render keyTemplate (envOf P))`. Method: a lemma
   `codePieces (a ++ b) = codePieces a ++ codePieces b` when `a` ends a line outside a
   comment; then one lemma for each loop body, by induction on the list.
7. **Measure:** lines of the reader; lines of proof per template line that is not a
   comment; whether the labels printed in comments (`// {{ name }}`) could be dropped from
   `KeyPlan.labels` afterwards (they can if `SameCode` is the target).
8. **Confirms** the recommendation if A passes on all keys and B closes within 8 proof
   lines per code line. **Refutes** it if askama's trimming needs cases the reader cannot
   state simply, or if `codePieces` does not split at line ends as step 6 needs.

## 7. Downloads (only for stage 4 and for measured coverage; nothing was downloaded)

| What | Source | Size |
| --- | --- | --- |
| Rust `nightly-2026-11-25` with `rustc-dev`, `llvm-tools`, `rust-src`, `miri` (Charon's pin, file `charon/rust-toolchain`) | `rustup toolchain install`, from static.rust-lang.org | not stated on the pages read; several hundred MB (Judgement) |
| Charon, source | github.com/AeneasVerif/charon, at the commit in Aeneas's file `charon-pin` | not stated |
| OCaml 5 (the README's example is 5.3.0) through opam, and Aeneas's opam dependencies | opam.ocaml.org | not stated |
| Aeneas, source, with its Lean library | github.com/AeneasVerif/aeneas | not stated |
| For coverage only: the rustup component `llvm-tools` for stable 1.90.0 | `rustup component add llvm-tools` | not stated |

**Risk to check before any download (Judgement):** Aeneas's Lean library fixes its own
Lean and Mathlib versions; F is on Lean 4.35.0 with its own Mathlib. If they differ, the
extracted code lives in a separate Lean project and cannot be imported by F.

## 8. Places where `gen` and Rust could print different texts

Looked for by reading, in the places the brief names. How: `S/count.sh`, `S/g.sh`, and
reading the Rust beside the Lean.

**No difference found:**

| Place | What was checked | Result |
| --- | --- | --- |
| Order of `HashMap` iteration | every map and set in non-test code (`encoding/mod.rs:235-260`, `quotient.rs:311-395,464`, `yul_emit.rs:57`, `vm/mod.rs:1078-1079,1811,2678,2862,3206-3388`) | **Fact:** none is iterated without a sort; all others are looked up only |
| Sorts | every sort call of non-test code | **Fact:** unstable sorts are on integers only; the two stable sorts with a key (`quotient.rs:512`, `kzg/mod.rs:399`) break ties by index |
| Number formats | `hex`, `hex_padded`, `fmt_hex`, `{:#x}` against `NumFmt.show` (`Gen/Print.lean:50-60`), at 0 and at odd digit counts | **Fact:** same strings; `hex_padded` at 0 with pad 2 gives `0x00` on both sides |
| Narrowing casts | all 12 `as u8/u16/u32` of non-test code | **Fact:** ten are asserted or bounded by a loop in Rust; two cut an address to 32 bits unchecked (`vm/mod.rs:2442,2451`, register F33). Lean returns an error in each case (`Compact.lean:66`, decision 69) |
| Native gate choice | `quotient.rs:464-598` against `Quotient/Choice.lean`, line by line: budget, table order, tie-breaks, uncompacted bytes | **Fact:** same; the index shift (Lean numbers all gates, Rust the remaining ones) does not change any comparison |
| Accumulator checks | `api.rs:166-239` against `PlanError.accumulator` | **Fact:** `saturating_add` and natural-number `+` agree below 2^64 |

**Not closed by this study (each is caught by stage 2's run-time comparison):**

1. **Rust panics that `gen` has no counterpart for.** **Fact:** `gen` does not port the
   map's own validation (`Gen/MemoryMap.lean:41-44`; Rust `layout/memory.rs:942-1026`,
   in particular `self.map.validate()` at `:1022`), and `Halo2Verifier::validate_layout`
   (`render/models.rs:727-840`) and `validate_generator_invariants` (`plan.rs:241-307`) run
   before any text is returned. If one of them fails on a key that `gen` accepts, Rust
   prints nothing and `gen` prints a contract. No input is known. **Judgement:** unlikely
   on supported keys, since `gen`'s check of the code excludes overlaps; but it is exactly
   the kind of difference a byte test on 23 keys cannot see. Inputs to try first: keys
   near the limits of `Supported` (173 public inputs and blinding rows; the largest
   opening windows).
2. **The two fixpoints** (`vk.rs:182-222`, at most 8 rounds; `vk.rs:363-379`, at most 3;
   register C3). Rust panics when the cap is reached. To check in stage 1: that `gen`
   refuses whenever the model's loop does not settle, not only that both settle on the
   corpus. Input to try: a quotient program whose length puts an address just above
   `0xffff`, where an operand gets one byte wider (inventory H8).
3. **Widths.** `GenInput.config.numInstances` and the accumulator's `offset` are natural
   numbers. `gen` bounds them only through other checks. If some accepted input had a
   count of 2^64 or more, no Rust input would match it. **Judgement:** excluded by the
   Lagrange table limit of 173; to be a lemma of stage 3.

**Differences by design, now conditions of the statement (§3):** the layout `raised`; a
hash other than Keccak-256; a debug build of Rust; a 32-bit target.

## 9. How the numbers were obtained, and what was not done

- `S/count.sh`, `S/g.sh PATTERN`: counts and searches over `src/` without `tests.rs`,
  `test.rs`, `evm.rs`. Inline test modules are included in some counts; where it matters
  the text says "about".
- `S/tpl.sh`: the template constructs and the `format!` counts per file.
- Comment and white-space shares: a Python script over the 75 `.sol` files of
  `F/corpus/pin-outputs` (all `Halo2Verif*.sol`, and `defects/`): 6,394,974 bytes, 2,158,122
  in `//` comments, 1,872,319 white space outside comments, no `/*`, three string literals.
- `S/mir/`: the MIR experiment. `S/lean/T.lean`: the `include_str` experiment.
- Public pages read: the READMEs of AeneasVerif/aeneas, AeneasVerif/charon and cryspen/hax,
  and `charon/rust-toolchain`. No project detail was sent; no file was downloaded.
- **Not done:** no run of the Rust generator on a new key; no audit of `validate_layout`
  or `map.validate` against `gen`'s checks (item 1 of §8); no trial of Aeneas, Charon or
  hax; the estimates of §4b are judgement, to be corrected by stage 0.
