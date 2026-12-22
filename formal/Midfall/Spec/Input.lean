import Midfall.Reference.Exec.VerifyingKey
import Midfall.Reference.Exec.Accumulator
import Midfall.Reference.Exec.Kzg.Params
import Midfall.Reference.Exec.Native
import Midfall.Spec.Assumptions.Eip2537
import Midfall.Spec.Assumptions.TwoAdicity

/-!
# Midfall.Spec.Input: what the generator reads, and what the bytes in it mean

## Purpose
The input of the certified generator `gen : Hash → GenInput → Except GenError Artifacts`, and
the hypothesis `Decodes` that ties the bytes in that input to the abstract key and SRS points the
Reference verifier is stated over. Both are part of the trusted statement (SPEC §2.1, §2.6), so
each field says which Rust input it mirrors and whether the v1 profile fixes its value. Layer:
the statements (SPEC §3, top). Imported by `Spec/Shell.lean` and `Spec/Supported.lean`.

Group elements are bytes here, because the generator prints them: every G1 point is its 128-byte
EIP-2537 padded encoding, every G2 point its 256-byte one. Field elements are `Fr r`, the
BLS12-381 scalar field.

## Main definitions
* `LayoutMode`, `lowBase`: the two layouts of the low memory regions (SPEC §9.1, §12.1; PLAN §3,
  decision 33). `pin` reproduces the Rust output; `raised` keeps solc's memory-safe promise.
* `QuotientLowering`: the two ways to evaluate the identities (ADR 0009).
* `RenderVk`, `RenderQuotient`, `RenderDiagnostics`, `RenderOptions`: the render options
  (`api.rs:434-489`) plus the one cargo feature v1 leaves open, `truncated-challenges`, plus the
  layout mode, which the Rust generator does not have.
* `RenderOptions.inV1`: the v1 profile's values of the render options. Both layout modes are in
  v1.
* `Features.of`: the Reference verifier's `Features` for a render.
* `GeneratorConfig`: the constructor configuration (`api.rs:407-415`), minus the field v1 fixes.
* `RawSrs`: the two SRS points the generator reads from `ParamsKZG`.
* `GenInput`: everything the generator reads. `GenInput.ni`, `GenInput.layoutBase`: the number
  of public inputs and the base of the low regions it asks for.
* `g1GeneratorWords`, `g1GeneratorEip`: the G1 base point the generator prints. It is a constant,
  not an input.
* `g2NegEip`: negation of an EIP-2537 G2 encoding, on bytes (what the generator does to `s·G2`).
* `VerifyingKey.mapG`: a key with every commitment passed through a function.
* `Decodes`: the input is the image of an abstract key and SRS under the codecs.
* `RustConstants`: the Reference verifier runs with Rust's field constants (PLAN §3 decision 68).

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None is made here. `Decodes` is a hypothesis of the algebra theorem (SPEC §2.4); it is stated in
the encoding direction (input = encoder applied to abstract data), so no decoder is needed.

## References
SPEC §2.1, §2.4, §2.6, §9.1, §12.1. Rust: `proofs/solidity-verifier/src/` at commit `33281c58`.
The `raised` base `0x1000` is the one of the Rust fix on the branch `origin/misc-fixes` (register
F14), which is not in the pinned commit.
-/

set_option autoImplicit false

namespace Midfall.Spec

open Midfall Midfall.Halo2 Midfall.Assumptions

/-! ### Layout mode (SPEC §9.1, §12.1) -/

/-- Where the low memory regions of the generated verifier start: the transcript buffer and the
    return word, the accumulator batch frame, the final pairing frame, and the constructor's
    self-test scratch. A departure from the Rust generator (SPEC §9.1, departure 2; PLAN §3,
    decision 33; register F14). Both values are in v1. -/
inductive LayoutMode
  /-- The low regions start at `0x80`, as in the Rust generator at the pin. The output is byte
      for byte the Rust output. solc's memory-safe promise then holds only if solc reserves no
      memory for spilled stack variables, which is tested per artifact
      (`formal/tools/spillcheck`), not proved. -/
  | pin
  /-- The low regions start at `0x1000`, and the main block begins with a guard that reverts
      when the free-memory pointer is above that base. The default. The base value `0x1000` is
      the one of `origin/misc-fixes`, but the placement of the frames is the pin's, moved up
      uniformly by `0x1000 - 0x80` (PLAN §3 decision 39): the batch frame at base + `0x80`, the
      final pairing frame at base + `0x280`, as at the pin relative to `0x80`. -/
  | raised
  deriving DecidableEq, Repr

/-- The byte address at which the low regions start, for each layout mode (SPEC §9.1). For
    `raised`, `0x1000` as on `origin/misc-fixes`; the frames are placed as at the pin, moved up
    uniformly (PLAN §3 decision 39). -/
def lowBase : LayoutMode → Nat
  | .pin => 0x80
  | .raised => 0x1000

/-! ### Render options -/

/-- Where the verifying-key payload lives.
    Mirrors `enum RenderVk` (`proofs/solidity-verifier/src/api.rs:434-443`). The Rust default is
    `Embedded`. **v1 fixes `separate`**: the payload is the runtime code of
    `Halo2VerifyingKey.sol`, read with `extcodecopy`. -/
inductive RenderVk
  /-- `RenderVk::Embedded` (`api.rs:439-440`): the payload is written into memory by `mstore`s
      in the verifier itself. Not in v1. -/
  | embedded
  /-- `RenderVk::Separate` (`api.rs:441-442`): the verifier plus `Halo2VerifyingKey.sol`, linked
      through the immutable `AUTHORIZED_VK`. The v1 value. -/
  | separate
  deriving DecidableEq, Repr

/-- How the quotient numerator is evaluated.
    Mirrors `enum RenderQuotient` (`api.rs:445-458`). **v1 fixes `inline`** (the quotient VM is
    embedded in the verifier; `Halo2QuotientEvaluator.sol` comes later). -/
inductive RenderQuotient
  /-- `RenderQuotient::Inline` (`api.rs:449-450`). The v1 value. -/
  | inline
  /-- `RenderQuotient::ExternalPinned { runtime_len, codehash }` (`api.rs:452-457`): a separately
      deployed evaluator, pinned by runtime length and code hash. Not in v1. -/
  | externalPinned (runtimeLen : Nat) (codehash : BitVec 256)
  deriving DecidableEq, Repr

/-- Diagnostic output switches.
    Mirrors `struct RenderDiagnostics` (`api.rs:460-467`). Its `Default` reads the cargo features
    `solidity-trace` and `solidity-gas-checkpoints` (`api.rs:469-478`, `lib.rs:32`, `lib.rs:42`);
    here the values are explicit. **v1 fixes both to `false`.** -/
structure RenderDiagnostics where
  /-- `trace` (`api.rs:463-464`): emit trace logs. When on, `verifyProof` also loses `view`
      (`templates/contracts/Halo2Verifier.sol:66`). v1: `false`. -/
  trace : Bool
  /-- `gas_checkpoints` (`api.rs:465-466`): emit `LOG1 gas()` checkpoints. v1: `false`. -/
  gasCheckpoints : Bool
  deriving DecidableEq, Repr

/-- **How the verifier evaluates the identities of the circuit** (Rust `QuotientLowering`, `api.rs`
    on the branch `quotient-hybrid`, commit `d5a7e306`; the pin has only `vm`). The two contracts
    accept the same proofs; they differ in code size and in gas. -/
inductive QuotientLowering
  /-- The key contract has a program, and the verifier has an interpreter for it. The default. -/
  | vm
  /-- The verifier has a Yul function for each gate identity, and the key contract has only a table
      of constants. -/
  | direct
  deriving DecidableEq, Repr

/-- The render options, plus the one cargo feature that changes the output and that v1 leaves
    open.
    Mirrors `struct RenderOptions` (`api.rs:480-489`, the argument of
    `SolidityGenerator::render`, `builder/render.rs:23`). The cargo features that change the output
    are compile-time switches in Rust; the Lean generator has no build configuration, so the one
    v1 keeps open is a field here and the others are fixed (see `Features.of`). -/
structure RenderOptions where
  /-- `vk` (`api.rs:483-484`). v1: `.separate`. -/
  vk : RenderVk
  /-- `quotient` (`api.rs:485-486`). v1: `.inline`. -/
  quotient : RenderQuotient
  /-- `diagnostics` (`api.rs:487-488`). v1: both switches off. -/
  diagnostics : RenderDiagnostics
  /-- Cargo feature `truncated-challenges` (`Cargo.toml:73`), read by the generator at
      `lowering/artifacts.rs:117` (KZG multi-open computations) and `:275` (template flag).
      Truncates `x3`, and the `x1` and `x4` powers at their point of use, to 128 bits.
      **Not fixed by v1: either value.** -/
  truncatedChallenges : Bool
  /-- Where the low memory regions start (`LayoutMode`, SPEC §9.1). Not a Rust option: the Rust
      generator at the pin always uses `pin`. **Not fixed by v1: either value.** -/
  layout : LayoutMode
  /-- How the identities are evaluated (`quotient_lowering`). **Not fixed by v1: either value.** -/
  quotientLowering : QuotientLowering := .vm
  deriving DecidableEq, Repr

/-- Whether the render options are the v1 profile's: separate verifying-key contract, embedded
    quotient, no diagnostics. `truncatedChallenges`, `layout` and `quotientLowering` are free. -/
def RenderOptions.inV1 (o : RenderOptions) : Bool :=
  o.vk == .separate && o.quotient == .inline && o.diagnostics == ⟨false, false⟩

/-- The Reference verifier's feature set for a render.

    * `committedInstances` is always on: the crate's dependency line enables it on
      `midnight-proofs` unconditionally (`Cargo.toml:9`).
    * `truncatedChallenges` is the render's.
    * `outerFewerPointSets` (`Cargo.toml:82`, read at `lowering/vk.rs:337`) and
      `outerSingleHCommitment` (`Cargo.toml:87`, read at `lowering/protocol/mod.rs:348`) are off:
      v1 fixes both, so neither is a field of `RenderOptions`. -/
def _root_.Midfall.Halo2.Features.of (o : RenderOptions) : Features where
  committedInstances := true
  truncatedChallenges := o.truncatedChallenges
  outerFewerPointSets := false
  outerSingleHCommitment := false

/-! ### Configuration -/

/-- The generator's configuration.
    Mirrors `struct GeneratorConfig` (`api.rs:407-415`), the third argument of
    `SolidityGenerator::try_new` (`builder/api.rs:33-37`). The Rust field
    `num_committed_instances` (`api.rs:411-412`) is **fixed by v1 to 1** and is not a field: the
    generator rejects every other value (`builder/api.rs:85-114`, error
    `UnsupportedInstanceColumnShape`), so the key must have exactly two instance columns. -/
structure GeneratorConfig where
  /-- `num_instances` (`api.rs:409-410`): the number of public inputs (non-committed instance
      words) `verifyProof` takes. Printed as the VK header word 1, as the expected length of the
      `instances` array, and in the exact-calldata-size check (`partials/verifier/VkLoading.yul:82,
      103, 109`). This is the Reference's `ni`. **Not fixed by v1.** -/
  numInstances : Nat
  /-- `accumulator` (`api.rs:413-414`): the public accumulator encoding, or `none`. The port's
      `AccumulatorEncoding` (`Reference/Exec/Accumulator.lean:181`) mirrors `api.rs:44-54`.
      Printed as VK header words 7-10 and as the accumulator helpers. **v1 allows `none`,
      point-and-scalar and point-pair**, with 7 limbs of 56 bits (`api.rs:170-180`); the generator
      rejects other limb shapes and tails that do not fit (`api.rs:166-239`). -/
  accumulator : Option AccumulatorEncoding

/-! ### The SRS -/

/-- The SRS points the generator reads from `params : &ParamsKZG<Bls12>` (the first argument of
    `SolidityGenerator::try_new`, `builder/api.rs:33-37`). It reads exactly two
    (`lowering/vk.rs:74-75`); nothing else of `params` is read by the generator.

    The G1 base point is NOT read: the generator prints the canonical generator
    (`lowering/vk.rs:73`, because `params.g[0]` is crate-private). It is `g1GeneratorEip` below. -/
structure RawSrs where
  /-- `params.g2()` (`lowering/vk.rs:74`), as its 256-byte EIP-2537 encoding: x.c0, x.c1, y.c0,
      y.c1, each 16 zero bytes then 48 big-endian bytes (`lowering/encoding/mod.rs:856-882`).
      Printed unchanged as VK header words 16-23 (`G2_BASE`). **Not fixed by v1** (for the
      Midnight SRS it is the canonical G2 generator). -/
  g2 : Bytes
  /-- `params.s_g2()` (`lowering/vk.rs:75`), as its 256-byte EIP-2537 encoding, same layout. The
      generator prints its NEGATION, `-s·G2`, as VK header words 24-31 (`NEG_S_G2_BASE`); see
      `g2NegEip`. **Not fixed by v1.** -/
  sG2 : Bytes

/-! ### The input -/

/-- Everything the generator reads (SPEC §2.1).

    The Rust generator is `SolidityGenerator::try_new(params, vk, config)`
    (`builder/api.rs:33-78`) followed by `render(options)` (`builder/render.rs:23-55`). Cargo
    features that change the output are folded into `render` (see `RenderOptions` and
    `Features.of`). Environment variables (`SOLC`, `SOLC_OPTIMIZE_RUNS`,
    `HALO2_SOLIDITY_ALLOW_UNPINNED_SOLC`, `evm.rs:90-181`) only drive the test harness's solc
    and change no generated text, so they are not inputs. -/
structure GenInput where
  /-- `vk : &VerifyingKey<Fq, KZGCommitmentScheme<Bls12>>` (`builder/api.rs:35`), with each
      commitment as its 128-byte EIP-2537 encoding (`lowering/encoding/mod.rs:834-848`: x_hi,
      x_lo, y_hi, y_lo; the identity is 128 zero bytes). The generator reads the domain
      (`k`, `omega`, `omega_inv`), `transcript_repr`, the constraint system, the fixed
      commitments and the permutation commitments (`lowering/vk.rs:37-55`, `:147-156`).
      **Not fixed by v1.** -/
  vk : VerifyingKey (Fr r) Bytes
  /-- The two SRS points the generator reads (`lowering/vk.rs:74-75`). **Not fixed by v1.** -/
  srs : RawSrs
  /-- `config : GeneratorConfig` (`builder/api.rs:36`), minus the field v1 fixes. -/
  config : GeneratorConfig
  /-- `options : RenderOptions` (`builder/render.rs:23`), plus the open cargo feature. -/
  render : RenderOptions

/-- The number of public inputs the generated contract takes: the Reference's `ni`. -/
def GenInput.ni (I : GenInput) : Nat := I.config.numInstances

/-- The byte address at which the generated verifier's low memory regions start: `0x80` for the
    `pin` layout, `0x1000` for `raised` (SPEC §9.1). The window `[0x80, layoutBase)` is the
    memory `memory_safe` says the main block never touches. -/
def GenInput.layoutBase (I : GenInput) : Nat := lowBase I.render.layout

/-! ### The printed constant G1 base point -/

/-- The four words of the BLS12-381 G1 generator in EIP-2537 padded form (x_hi, x_lo, y_hi,
    y_lo): `g1_to_u256s(G1Affine::generator())` (`lowering/vk.rs:73`, `:76`), printed as VK header
    words 12-15 (`G1_BASE`). Read off the deployed key contract
    (`Halo2VerifyingKeyFee12345B8.sol`, payload words 12-15) and equal to EIP-2537's H1 and to
    `Midfall.Yul.katG1GenWords` (checked by `rfl` below). -/
def g1GeneratorWords : List Nat :=
  [0x0000000000000000000000000000000017f1d3a73197d7942695638c4fa9ac0f,
   0xc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb,
   0x0000000000000000000000000000000008b3f481e3aaa0f1a09e30ed741d8ae4,
   0xfcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1]

example : g1GeneratorWords = Midfall.Yul.katG1GenWords := rfl

/-- The 128 bytes of `g1GeneratorWords`. -/
def g1GeneratorEip : Bytes := Midfall.Yul.bytesOfWords g1GeneratorWords

/-! ### Negation of a G2 encoding -/

/-- Negation on the 256-byte EIP-2537 encoding of a G2 point: keep x, replace each coefficient
    `c` of y by `(p - c) mod p`. On the all-zero encoding (the identity) it returns the all-zero
    encoding; on bytes that are not a canonical encoding it returns them unchanged.

    This is what the generator does to `params.s_g2()` before printing it: `-(s·G2)` in the
    group, then `g2_to_u256s` (`lowering/vk.rs:75`, `:78`); for an affine point negation is
    `(x, y) ↦ (x, -y)`, and the identity encodes as zeros (`lowering/encoding/mod.rs:857-860`). -/
def g2NegEip (b : Bytes) : Bytes :=
  match Midfall.Yul.g2Of? b with
  | some (x, (y0, y1)) =>
      Midfall.Yul.g2PointBytes (x, ((Midfall.Yul.blsP - y0) % Midfall.Yul.blsP,
        (Midfall.Yul.blsP - y1) % Midfall.Yul.blsP))
  | none => b

/-! ### Keys over another group -/

/-- The key with every commitment passed through `f`, and nothing else changed: the fixed
    commitments (`VerifyingKey.fixedCommitments`) and the permutation commitments
    (`VerifyingKey.permutation.commitments`) are the only places the key's group parameter
    occurs. -/
def _root_.Midfall.Halo2.VerifyingKey.mapG {F A B : Type} (f : A → B)
    (vk : VerifyingKey F A) : VerifyingKey F B where
  domain := vk.domain
  fixedCommitments := vk.fixedCommitments.map f
  permutation := ⟨vk.permutation.commitments.map f⟩
  cs := vk.cs
  csDegree := vk.csDegree
  transcriptRepr := vk.transcriptRepr

/-! ### What the bytes mean -/

variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The bytes in the input encode the abstract key and SRS** (SPEC §2.6, `Decodes`).

    Stated in the encoding direction: each byte string in `I` is the encoder's image of an
    abstract value, `E.g1.toEip` for G1 and `c₂.toEip` for G2. `vk` and `params` are the values
    the Reference verifier is run with (`Reference.Accepts E H F params vk …`).

    Read: the generator was given the key `vk` with its commitments encoded; the G1 base point it
    prints is the pairing's distinguished generator `P.g₁` (the one the Reference uses for `-G`);
    the SRS `g2` is the inverse of the Reference's `nG2Prepared`; the SRS `s_g2` is the
    Reference's `sG2Prepared`; and negating its encoding gives the encoding of its inverse.

    The last clause is a codec law at one point. It is here because the generator prints
    `-s·G2`, computed on bytes, and the theorems need those bytes to be an encoder image. If a
    G2 negation law is added to `G2Enc` (or to `Eip2537.Holds`), the clause can be dropped. -/
structure Decodes (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : Assumptions.G2Enc G₂) (I : GenInput)
    (vk : VerifyingKey (Fr r) G₁) (params : ParamsVerifierKZG G₁ G₂) : Prop where
  /-- The raw key is `vk` with every commitment encoded. -/
  key : I.vk = vk.mapG E.g1.toEip
  /-- The printed G1 base point encodes the Reference's generator. -/
  g1Base : g1GeneratorEip = E.g1.toEip P.g₁
  /-- The SRS `g2` encodes the point whose inverse the Reference pairs against
      (`ParamsVerifierKZG.ofParams` sets `nG2Prepared := g2⁻¹`). -/
  g2 : I.srs.g2 = c₂.toEip params.nG2Prepared⁻¹
  /-- The SRS `s_g2` encodes the Reference's `sG2Prepared`. -/
  sG2 : I.srs.sG2 = c₂.toEip params.sG2Prepared
  /-- Negating the encoding of `sG2Prepared` on bytes gives the encoding of its inverse. -/
  negSG2 : g2NegEip (c₂.toEip params.sG2Prepared) = c₂.toEip params.sG2Prepared⁻¹

/-- **The Reference verifier runs with Rust's field constants** (PLAN §3 decision 68).

    `VerifierEnv` leaves two things open that the Rust verifier fixes: the constants of the scalar
    field and `F::DELTA`. The generated contract contains Rust's `DELTA`, and truncates challenges
    to half of the field's 255 bits. For another `delta`, the permutation identities of the
    Reference differ from the contract's, so the two do not accept the same proofs. -/
structure RustConstants (E : VerifierEnv r G₁ G₂ Gₜ) : Prop where
  /-- The field's constants are BLS12-381's (`ff::PrimeField` for `midnight_curves::Fq`). The
      verifier reads only `numBits`, the width of a truncated challenge. -/
  field : E.field = frFc
  /-- `F::DELTA` is Rust's (`curves/src/bls12_381/fq.rs:490-499`). -/
  delta : E.delta = frDelta

end Midfall.Spec
