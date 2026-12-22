import Midfall.Spec.Verdict
import Midfall.Spec.Supported
import Midfall.Spec.Text
import Midfall.Spec.Precompiles
import Midfall.Spec.Exclusions
import Midfall.Reference.Accepts

/-!
# Midfall.Statements: what the project proves, as statements

## Purpose
The reading guide of the project (SPEC §2, §13.4). Every headline statement is here as a
proposition about a generator `gen`, with every object it mentions quantified explicitly. None
is proved in this file. The theorems `Statements.X Midfall.gen`, one for each statement about the
certified generator `Midfall.gen`, are listed in `Midfall/Proofs/Main.lean`. Two small theorems are
proved here, to show that the statements fit together as SPEC §2.4 says. Layer: the top of SPEC §3.

An auditor who reads only this file should be able to tell what the project claims. The symbols
it uses are defined in the files listed under References; each is described below in words.

## The objects (SPEC §2.1, §2.2)
* `H : Halo2.Hash`: the hash, any function from bytes to 32 bytes. It is the transcript hash of
  the Rust verifier and the `keccak256` of the EVM. That it is Keccak-256 is a deployment fact,
  not a hypothesis: every statement holds for every `H`.
* `I : Spec.GenInput`: what the generator reads (the verifying key with its commitments as
  EIP-2537 bytes, two SRS points, the number of public inputs and the accumulator encoding, the
  render options including the layout mode `pin` or `raised`).
* `A : Spec.Artifacts`: what it returns (two Solidity texts, the annotated code and its context,
  the two assembly blocks, the key contract's payload).
* `W : ExecEnv`: the chain state the call runs in (accounts' code, balances, storage, and the
  verifier's immutable).
* `P : Ir.Precompiles`: the precompiles, any function from address and input bytes to output
  bytes or failure.
* `call : Spec.Call`: the calldata and the value.
* `fmp : U256`: the free-memory pointer solc compiles into the contract's first instruction,
  `0x80` plus the memory it reserves for variables it moves off the stack. The generator does
  not know it, so every statement is for every value of it. Only the `raised` layout reads it
  (its guard), and there the statements that need it at or below the base of the layout say so
  as a hypothesis (PLAN §3, decision 43).
* `Contract.Accepts A fmp W P H call`: some run of the deployed verifier (the Solidity shell
  model around the two assembly blocks, in the vendored Yul semantics) returns the ABI word
  `true`.
* `Contract.AcceptsDespiteFailures …`: the same when every precompile call may also fail.
* `Meaning.Accepts A fmp W P H call`: the calldata selects `verifyProof`, and the meaning of the
  generated code (a function on words, with no Yul in it; the first assembly block, then the
  main one) returns `true`. SPEC writes it `A.run (Env.of W P H call) = .accept`, as the meaning
  of the main block alone; with that reading `Lowering` and `Algebra` are both false, because
  the main block reads neither the selector nor the ABI head (`Midfall.Spec.Verdict` gives the
  counterexample).
* `Reference.Accepts E H F params vk ni acc cd`: the Rust verifier accepts some native proof
  with exactly `ni` public inputs, `cd` is the calldata the contract expects for it, and the
  accumulator carried in the public inputs passes Rust's check.
* In every statement `F := Features.of I.render`, `ni := I.ni`, `acc := I.config.accumulator`,
  and the scalar field is BLS12-381's, `r`. The group types `G₁ G₂ Gₜ` and their pairing are
  abstract (ADR 0004); `E` bundles the G1 codec and the field constants of the Reference.

## Main definitions
* `GenError`, `Generator`: the type of a generator.
* `WindowUntouched World lo hi b`: started in a chain state satisfying `World`, the Yul block `b`
  neither reads nor writes memory in `[lo, hi)`.
* `Statements.Lowering`, `Statements.Algebra`, `Statements.CertifiedGenerator`,
  `Statements.Coverage`, `Statements.FailureMonotone`, `Statements.GuardFailsClosed`,
  `Statements.SoundDespiteFailures`, `Statements.MemorySafe`, `Statements.PrintedText`: the
  statements.

## Main statements
How to read each one (SPEC §2.4):
* **Lowering.** Take any input on which the generator succeeds and any chain state in which the
  two generated contracts are deployed and linked. Then a call returns `true` exactly when it
  carries no value and the program's meaning says accept. It holds for every behaviour of the
  precompiles and of the hash. It says nothing about whether accepting is right. "Does not
  return `true`" covers every other ending: revert, invalid opcode, returning anything else.
  Assumes `Linked`. Proved in `Midfall/Proofs/Lowering/` (SPEC §4, §5, §12).
* **Algebra.** Suppose the precompiles implement the curve and the pairing, and the bytes in the
  input encode the abstract verifying key. Then the meaning says accept exactly when the Rust
  verifier accepts the proof that the calldata encodes, unless the call is excluded. It never
  mentions Yul, memory addresses or gas. The exclusions are the three events of SPEC §2.5 and
  nothing else. Assumes `Decodes`, `HonestPrecompiles`, `Eip2537.Holds`, `Linked`, dummy
  queries off, Rust's field constants (`RustConstants`), and, for the `raised` layout, the
  free-memory pointer at or below the layout's base. Proved in `Midfall/Proofs/Algebra/`
  (SPEC §10, `docs/STAGES.md`).
* **CertifiedGenerator.** The two above, composed: a call returns `true` exactly when it carries
  no value and the Rust verifier accepts, unless excluded. This is the sentence a user of the
  contract relies on. Proved here from the two (`certifiedGenerator_of`).
* **Coverage.** The generator does not fail on a supported input. Without it the other statements
  could be empty: a generator that always fails satisfies them. `Supported` is a condition on
  the input alone. Proved in `Midfall/Proofs/Coverage/` (SPEC §11, `docs/COVERAGE.md`).
* **FailureMonotone.** If some run returns `true` in a world where every precompile call may
  fail, then the call returns `true` in the world where none fails. So a failed call (for
  instance one that ran out of gas) can turn acceptance into rejection and never the reverse.
  No cryptographic assumption. Proved in `Midfall/Proofs/Lowering/` (SPEC §3.3).
* **GuardFailsClosed** (PLAN §3 decision 43). For the `raised` layout, if solc reserved memory
  beyond the layout's base, the contract returns `true` on no call. Proved from Lowering and the
  meaning of the guard.
* **SoundDespiteFailures.** Returning `true`, whatever the gas and whatever solc reserved,
  implies that the Rust verifier accepts, unless excluded. Proved here from FailureMonotone,
  CertifiedGenerator and GuardFailsClosed (`soundDespiteFailures_of`).
* **MemorySafe** (PLAN §3 decisions 34 and 56). In a linked deployment the main assembly block
  neither reads nor writes memory between `0x80` and the base of the low regions.
  With the free-memory pointer at or below that base, this is what solc's `memory-safe`
  annotation asks for. For `pin` the window is empty and the statement says nothing. Proved with
  the lowering invariant (SPEC §12.1).
* **PrintedText** (PLAN §3 decisions 59 and 75). The two Solidity texts that the generator returns
  say what the other statements speak of: a reader, defined without the printer, finds in them the
  shell, the two Yul blocks and the key contract's payload. Without it, a generator that prints
  another contract than the one it proves would satisfy all the others.

**What the statements are about, and the compiler hazard F14.** Every statement is about the Yul
that the contract's text means. solc promises to compile a `memory-safe` block as that Yul only
if the block leaves `[0x80, fmp)` alone, where solc keeps the variables it moved.
* For `raised`, MemorySafe and the bound `fmp ≤ 0x1000` give that, and above the bound the
  contract accepts nothing (GuardFailsClosed).
* For `pin`, the layout starts at `0x80`, so the block uses that range whenever solc reserved
  any of it. The statements still hold of the Yul, for every `fmp`; that the compiled contract
  behaves as the Yul is then checked per compiled contract by `formal/tools/spillcheck`, not
  proved. The deployed Nightfall verifier is such a contract.

**What none of them says.**
* How much gas a call needs: an accepted proof gives `true` only on a call with enough gas.
* Anything about the constructor or the deployment; in particular not that the verifier's code is
  below the chain's size limit (EIP-170).
* That `H` is Keccak-256. The generator runs with the Keccak it is given; with a wrong one the
  key's code hash is wrong and the contract cannot be deployed.
* That the text is the Rust generator's, byte for byte: a test, for `pin`, on recorded circuits.
* That the contracts deployed for Nightfall are outputs of `gen`. The recorded test prints them
  with the same printer from records written by hand, and checks their blocks; `gen` has not been
  run on Nightfall's key, because that input is not in this repository.
* Anything about the Rust verifier with its dummy queries on, or with another committed instance
  than the identity.

## Proof strategy
The two proved theorems are compositions: introduce every object and hypothesis, apply the
component statements, and rewrite one equivalence with the other.

## Assumptions
None is made in this file. The statements' hypotheses are the named assumptions of SPEC §2.6:
`Linked` (`Midfall.Spec.Shell`), `Decodes` (`Midfall.Spec.Input`), `G1CodecLaws`
(`Midfall.Spec.Assumptions.Codec`), `HonestPrecompiles` (`Midfall.Spec.Precompiles`),
`Eip2537.Holds` (`Midfall.Spec.Assumptions.Eip2537`), the
dummy-query switch of the Reference fixed off, and for the `raised` layout the bound on the
free-memory pointer (`fmp.toNat ≤ I.layoutBase`: solc reserved at most `0xf80` bytes). Trusted
outside every statement: the shell model and solc (SPEC §12.1; for `pin`, with the per-contract
test above), the port's fidelity to the Rust verifier (SPEC §2.3), the Keccak link.

## References
SPEC §2 (statements), §9.1 (layout modes), §12 and §12.1 (shell, guard, `memory_safe`), §13.4
(documentation); PLAN §3, decisions 29 to 34 and 43. Definitions: `Midfall.Spec.Input`,
`Midfall.Spec.Shell`, `Midfall.Spec.Verdict`, `Midfall.Spec.Precompiles`,
`Midfall.Spec.Supported`, `Midfall.Spec.Exclusions` (`Reference.Excluded`),
`Midfall.Reference.Accepts` (`Reference.Accepts`).
-/

set_option autoImplicit false

namespace Midfall

open YulSemantics
open YulSemantics.EVM hiding Layout
open Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir (Precompiles)

/-! ### Generators -/

/-- Why a generator refused an input. Only a reason in words: no statement distinguishes the
    kinds of failure. -/
structure GenError where
  /-- The reason, for the user. -/
  reason : String

/-- **A generator**: from the hash and the input, either an error or the artifacts. The hash is
    an argument because the generator prints hashes (the key contract's code hash) and must use
    the same function as the contract and the Rust verifier. -/
abbrev Generator := Halo2.Hash → GenInput → Except GenError Artifacts

/-! ### Memory windows -/

/-- Two EVM states are equal except possibly in the bytes of memory in `[lo, hi)`. -/
def AgreeOutside (lo hi : Nat) (st₁ st₂ : EvmState) : Prop :=
  st₂ = { st₁ with memory := st₂.memory } ∧
    ∀ a, (a < lo ∨ hi ≤ a) → st₂.memory a = st₁.memory a

/-- **Started in a chain state satisfying `World`, the Yul block `b` never writes memory in
    `[lo, hi)`, and how it ends does not depend on those bytes** (SPEC §12.1).

    Stated on runs of `b` as a block, with no enclosing function, in the ordinary world of every
    precompile function `P` (calls answered exactly by `P`, `gas()` any word, no contract
    creation). The start is any state `st` of a call frame that has not halted and whose chain
    state satisfies `World`, with exactly the variables the shell hands to the main block
    (`Shell.entryVars`, read from `st`'s own chain state):
    * (a) **no write**: every run ends with every byte of the window as it was at the start;
    * (b) **no dependence**: if a second start state differs from the first only inside the
      window, then for every run from the first there is a run from the second with the same
      outcome that halts the same way: the same kind of halt and the same returned bytes.

    Why this is what solc needs: solc keeps its own variables in the window. (a) says the block
    does not destroy them. (b) says the block behaves the same whatever they hold.

    Why there is a `World`: the main block may copy another contract's code to memory and decide
    its next step from the copy (the quotient interpreter reads its instructions that way). What
    such a block writes depends on that code, so nothing can be promised for an arbitrary chain
    state. `Statements.MemorySafe` takes `Linked A`.

    What it does not capture:
    * the rest of the end state. (b) compares how the run halts, not memory, storage or logs
      after it. The block is the last thing `verifyProof` runs, so nothing reads them.
    * an access whose effect cannot be observed, such as a read whose value is discarded, or a
      write that restores the byte it overwrote. solc's promise is syntactic and forbids those
      too; a block with such accesses satisfies this definition.
    * runs that do not terminate (the semantics is big-step), and memory below `lo` (Solidity's
      scratch space and the free-memory pointer, which the block may use).

    An earlier form asked that the two end states agree everywhere outside the window. That
    does not follow from the lowering invariant, which determines memory only on the layout's
    meaningful slots; this form does. -/
def WindowUntouched (World : ExecEnv → Prop) (lo hi : Nat) (b : Block EVM.Op) : Prop :=
  (∀ (P : Precompiles) (st : EvmState) (V' : List (String × U256)) (st' : EvmState)
      (o : Outcome),
    st.halted = none → World st.env →
    ExecStmt (evmWithExternal (Midfall.Ir.ordinaryCalls P) ExternalCreates.none
      ExternalGas.any) [] (Shell.entryVars st.env) st (.block b) V' st' o →
    ∀ a, lo ≤ a → a < hi → st'.memory a = st.memory a) ∧
  (∀ (P : Precompiles) (st₁ st₂ : EvmState), st₁.halted = none → World st₁.env →
    AgreeOutside lo hi st₁ st₂ →
    ∀ (V' : List (String × U256)) (st₁' : EvmState) (o : Outcome),
      ExecStmt (evmWithExternal (Midfall.Ir.ordinaryCalls P) ExternalCreates.none
        ExternalGas.any) [] (Shell.entryVars st₁.env) st₁ (.block b) V' st₁' o →
      ∃ (V'' : List (String × U256)) (st₂' : EvmState),
        ExecStmt (evmWithExternal (Midfall.Ir.ordinaryCalls P) ExternalCreates.none
          ExternalGas.any) [] (Shell.entryVars st₁.env) st₂ (.block b) V'' st₂' o ∧
          st₂'.halted = st₁'.halted)

/-! ### The statements -/

namespace Statements

/-- **Lowering** (SPEC §2.4, `lowering`).

    In words: for every hash, input, output, chain state, precompile function and call, if the
    generator succeeds and the two contracts are linked, then the contract returns `true` exactly
    when the call carries no value and the generated code's meaning accepts.

    Hypotheses:
    * `gen H I = .ok A`: the statement is about the generator's own output.
    * `Linked A W`: the key contract's code is at the immutable's address, which is not 1.
      Without it the contract reads some other code as its key, and the getter could return the
      bytes of `true` (address 1).

    No assumption on `P`, `H` or `fmp`: they are any functions and any word.

    What it does not say: whether accepting is right (that is `Algebra`).

    Instance, once `gen` has been run on the Nightfall input (see "What none of them says" above):
    on any chain where the two contracts it returns are deployed and linked, a call with value is
    rejected, and a call without value is accepted exactly when the meaning of the generated code
    accepts its calldata. -/
def Lowering (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W →
    (Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ Meaning.Accepts A fmp W P H call)

/-- **Algebra** (SPEC §2.4, `algebra`).

    In words: for every model of the curve and the pairing, every codec, key, SRS, pairing oracle
    and every hash, input, output, chain state, precompile function and call: if the generator
    succeeds, the contracts are linked, the Reference runs with dummy queries off, the input's
    bytes encode the abstract key and SRS, the precompiles are the honest EIP-2537 model, that
    model agrees with the abstract group and pairing, and the call is not excluded, then the
    generated code's meaning accepts exactly when the Rust verifier accepts the calldata.

    Hypotheses:
    * `gen H I = .ok A`.
    * `Linked A W`: **not in SPEC §2.4's `algebra`**. The code first checks the size and the hash of
      the code at the immutable's address, and the meaning reads both from the chain state. Without
      `Linked` they may be another contract's: the meaning then rejects calls that Rust accepts.
      (The key's bytes themselves come from the layout, not from the chain; `Lowering` is where
      `Linked` makes the two equal.)
    * `E.dummyQueries = false`: the Reference's dummy-query switch off (SPEC §2.3: "the
      statements fix it to `false`"). With dummy queries on, the Rust verifier reads a different
      proof layout from the one the generator plans.
    * `RustConstants E`: the Reference runs with Rust's field constants and Rust's `F::DELTA`
      (PLAN §3 decision 68, approved by the user). `E` leaves them open, and the contract
      contains one `DELTA`: with another one, the Reference checks other permutation identities.
    * `Decodes E c₂ I vk params`: the bytes in `I` encode `vk` and `params`.
    * `G1CodecLaws E.g1`: the laws of the point codec `E.g1`, which is a parameter: in both
      forms (128 bytes in calldata, 48 bytes in a native proof) decoding an encoding gives the
      point back, the identity is 128 zero bytes, a point's encoding has the EIP-2537 frame
      shape. The law for the 48-byte form was added with the user's approval (PLAN §3 decision
      75); without it the statement is false for a codec that loses a point.
      **Not written in SPEC §2.4's `algebra`**; the proved facts about the exclusions already
      need them (`Midfall.Spec.Exclusions`).
    * `HonestPrecompiles P product`: `P` is the byte-level EIP-2537/EIP-198 model with pairing
      oracle `product` (SPEC writes `P.product`).
    * `Eip2537.Holds E.g1 c₂ product`: that model agrees with the abstract group and pairing.
    * `¬ Reference.Excluded …`: none of the three events A1, A2, A3 of SPEC §2.5.
    * `I.render.layout = .raised → fmp.toNat ≤ I.layoutBase`: for the `raised` layout, the
      free-memory pointer solc compiled in is at or below the base of the layout (PLAN §3,
      decision 43). The meaning needs it: above the base the guard rejects every call
      (`GuardFailsClosed`). For `pin` nothing is asked: the pinned code does not read the
      pointer, so its meaning is the same for every `fmp`.

    What it does not say: anything about Yul, memory or gas.

    Instance: the Nightfall input has 19 public inputs and a point-pair accumulator in the
    last eight of them. Take a call whose calldata is the conversion of a native proof that the
    Rust verifier accepts with 19 public inputs, and whose accumulator passes its pairing check.
    If none of the three events occurs on that calldata, the meaning returns `true`. -/
def Algebra (gen : Generator) : Prop :=
  ∀ {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
    [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
    [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
    (params : ParamsVerifierKZG G₁ G₂) (product : Midfall.Yul.PairingProduct)
    (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → E.dummyQueries = false → RustConstants E →
    Decodes E c₂ I vk params → G1CodecLaws E.g1 → HonestPrecompiles P product →
    Eip2537.Holds E.g1 c₂ product →
    ¬ Reference.Excluded E H (Features.of I.render) params vk I.ni I.config.accumulator
      call.calldata →
    (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) →
    (Meaning.Accepts A fmp W P H call ↔
      Reference.Accepts E H (Features.of I.render) params vk I.ni I.config.accumulator
        call.calldata)

/-- **Certified generator** (SPEC §2.4, `certified_generator`): the headline.

    In words: under the hypotheses of `Lowering` and `Algebra` together, the deployed contract
    returns `true` on a call exactly when the call carries no value and the Rust verifier accepts
    the proof the calldata encodes, unless the call is one of the three excluded events.

    Hypotheses: those of `Algebra` (which include `Linked`, the one hypothesis of `Lowering`);
    see there for each. The last one is the compiler hazard F14 as a condition on a contract
    compiled from the `raised` layout: solc's reserved memory ends at or below the layout.

    About `pin`: the statement holds for every `fmp`, of the Yul the text means. That the
    compiled contract behaves as that Yul is outside solc's promise when solc reserved memory
    (the module docstring says why) and is checked per contract by `formal/tools/spillcheck`.

    What it does not say: anything about a world where precompile calls fail (see
    `SoundDespiteFailures`); how much gas an accepted proof needs; that the excluded events are
    rare (SPEC §2.5 says why each one is).

    Instance: the Nightfall verifier, deployed and linked, returns `true` on a value-free call
    exactly when its calldata is the conversion of a native proof the Rust verifier accepts with
    the right number of public inputs and an accumulator that passes its check, unless Rust panics
    on a zero lookup denominator (A1), accepts a proof whose evaluation challenge is in the domain
    (A2), or rejects a pair of failed pairing checks that cancel in the contract's one batched
    check (A3). -/
def CertifiedGenerator (gen : Generator) : Prop :=
  ∀ {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
    [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
    [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
    (params : ParamsVerifierKZG G₁ G₂) (product : Midfall.Yul.PairingProduct)
    (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → E.dummyQueries = false → RustConstants E →
    Decodes E c₂ I vk params → G1CodecLaws E.g1 → HonestPrecompiles P product →
    Eip2537.Holds E.g1 c₂ product →
    ¬ Reference.Excluded E H (Features.of I.render) params vk I.ni I.config.accumulator
      call.calldata →
    (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) →
    (Contract.Accepts A fmp W P H call ↔
      call.value = 0 ∧
        Reference.Accepts E H (Features.of I.render) params vk I.ni I.config.accumulator
          call.calldata)

/-- **Coverage** (SPEC §2.4, `coverage`).

    In words: for every hash and every supported input, the generator succeeds.

    Hypothesis `Supported I`: a condition on the input alone (`Midfall.Spec.Supported`), so it
    can be checked before generating (`midfall-corpus --supported` does it for the recorded
    circuits). A condition too many makes the generator refuse more keys; it never makes it print a
    wrong contract.

    What it does not say: that the output is the Rust output (that is a test, for `pin`).

    Instance: 23 of the 25 recorded circuits satisfy `Supported`. The Nightfall input is expected
    to; it has not been tested, because the input is not in this repository. -/
def Coverage (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput), Supported I → ∃ A, gen H I = .ok A

/-- **Failure monotonicity** (SPEC §2.4, `failure_monotone`).

    In words: if, in a world where every precompile call may fail and `gas()` may report
    anything, some run of the deployed contract returns `true`, then the call returns `true` in
    the world where no precompile call fails. Returning `true` never depends on a precompile call
    having failed.

    Hypotheses: `gen H I = .ok A` and `Linked A W`, as in `Lowering`. No cryptographic
    assumption.

    What it does not say: that a call given little gas is accepted (a failure may turn
    acceptance into rejection).

    Instance: a Nightfall call that returns `true` with too little gas forwarded to some
    pairing check would also return `true` with every call succeeding. -/
def FailureMonotone (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W →
    Contract.AcceptsDespiteFailures A fmp W P H call → Contract.Accepts A fmp W P H call

/-- **The guard fails closed** (SPEC §12.1; PLAN §3, decision 43).

    In words: for the `raised` layout, if the free-memory pointer solc compiled in is above the
    base of the layout, the contract returns `true` on no call.

    Why it is a statement: `CertifiedGenerator` assumes the pointer is at or below the base.
    This says what happens otherwise: nothing is accepted, so a contract compiled with too much
    reserved memory is useless and not unsound. It is what lets `SoundDespiteFailures` drop that
    assumption for `raised`.

    Hypotheses: `gen H I = .ok A`; `Linked A W`, only because the proof goes through `Lowering`;
    the layout is `raised`; the pointer is above the base.

    What it does not say: anything for `pin`, which has no guard.

    Instance: the Nightfall verifier rendered `raised` and compiled by a solc that reserved
    `0x1000` bytes for moved variables rejects every call. -/
def GuardFailsClosed (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → I.render.layout = .raised → I.layoutBase < fmp.toNat →
    ¬ Contract.Accepts A fmp W P H call

/-- **Sound despite failures** (SPEC §2.4, `sound_despite_failures`).

    In words: under the hypotheses of `CertifiedGenerator`, if some run returns `true` in the
    world where precompile calls may fail (so: whatever the gas), then the Rust verifier accepts
    the calldata.

    Hypotheses: those of `CertifiedGenerator` without the bound on the free-memory pointer: for
    `raised` the guard rejects every call when the bound fails, and `pin` never needed it.
    SPEC §2.5 notes that only A1 and A3 need to be excluded for this direction; the statement
    excludes all three, as SPEC §2.4 writes it.

    What it does not say: the converse (an accepted proof may still be rejected for lack of
    gas).

    Instance: if the Nightfall verifier returns `true` on chain, the Rust verifier accepts the
    proof, unless A1 or A3 (A2 is a proof that Rust accepts). -/
def SoundDespiteFailures (gen : Generator) : Prop :=
  ∀ {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
    [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
    [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
    (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
    (params : ParamsVerifierKZG G₁ G₂) (product : Midfall.Yul.PairingProduct)
    (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → E.dummyQueries = false → RustConstants E →
    Decodes E c₂ I vk params → G1CodecLaws E.g1 → HonestPrecompiles P product →
    Eip2537.Holds E.g1 c₂ product →
    ¬ Reference.Excluded E H (Features.of I.render) params vk I.ni I.config.accumulator
      call.calldata →
    Contract.AcceptsDespiteFailures A fmp W P H call →
    Reference.Accepts E H (Features.of I.render) params vk I.ni I.config.accumulator
      call.calldata

/-- **Memory safety** (SPEC §12.1, `memory_safe`; PLAN §3, decisions 34 and 56).

    In words: for every hash and input on which the generator succeeds, in every chain state where
    the verifier is linked to its key contract, the main assembly block neither reads nor writes
    memory in `[0x80, I.layoutBase)` (`WindowUntouched`).

    Why: the block is marked `memory-safe`, which allows solc to keep the variables it moves
    off the stack in memory from `0x80` up to the free-memory pointer `fmp`, and obliges the
    block to leave that range alone. This statement says the block never touches
    `[0x80, I.layoutBase)`. So when `fmp.toNat ≤ I.layoutBase`, which `CertifiedGenerator`
    assumes for `raised`, the block keeps its side of the promise. For `raised` the guard, the
    first statement of the block, reverts when the bound fails (`GuardFailsClosed`), having
    read only the pointer. For `pin` the window is empty and the statement says nothing: the
    promise is kept only if solc reserved nothing, and otherwise the compiled contract is
    checked by a test (`formal/tools/spillcheck`).

    Hypotheses: `gen H I = .ok A`, and `Linked A` of the chain state the block starts in. None on
    the precompiles or the call.

    Why `Linked`: with the embedded quotient program, the main block copies the key contract's
    code to memory and interprets part of it. What the interpreter writes is known only when that
    code is the payload the generator printed. The block does check the code's hash before the
    copy, but "same hash, hence same code" is collision resistance, which no statement assumes.
    `Lowering` and `CertifiedGenerator` assume `Linked` too, so the statement covers every
    deployment they cover.

    What it does not say: anything about a verifier whose address immutable points to other code;
    that solc reserves no more than the free pointer allows (that is solc's side of the promise,
    trusted); anything about memory below `0x80`.

    Instance: for the Nightfall input rendered `raised` and linked to its key, no run of the main
    block changes or depends on the bytes `0x80 … 0xfff`. -/
def MemorySafe (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput) (A : Artifacts),
    gen H I = .ok A → WindowUntouched (Linked A) 0x80 I.layoutBase A.main

/-- **Printed text** (PLAN §3 decisions 59 and 75).

    In words: whatever the generator returns, its two texts say what the other statements speak of
    (`Spec.Text.Printed`): the verifier's text is the contract written out in `readVerifier`, with
    the tokens of `A.headGuard` and `A.main` as its two assembly blocks, and the key contract's text
    deploys `0xfe` followed by `A.payload`.

    Hypothesis: `gen H I = .ok A` only.

    What it does not say: that solc reads the text as the reader does (trusted; the module docstring
    of `Midfall.Spec.Text` says why it should be believed); that the text is the Rust generator's,
    byte for byte (a test).

    Instance: `readVerifier` of the deployed Nightfall verifier gives the tokens of the verified
    Nightfall trees (test `midfall-printed-text`). -/
def PrintedText (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput) (A : Artifacts), gen H I = .ok A → Text.Printed A

end Statements

/-! ### The statements fit together -/

/-- **Lowering and Algebra give the headline.**

    In words: for any generator, if `Statements.Lowering` and `Statements.Algebra` hold, so does
    `Statements.CertifiedGenerator`.

    Hypotheses: the two statements. No other.

    What it does not say: that either holds of any generator.

    Used by: the final assembly of the headline theorem for `Midfall.gen`. -/
theorem certifiedGenerator_of {gen : Generator} (hL : Statements.Lowering gen)
    (hA : Statements.Algebra gen) : Statements.CertifiedGenerator gen := by
  -- Rewrite the meaning in Lowering's conclusion by Algebra's equivalence.
  intro G₁ G₂ Gₜ _ _ _ _ _ _ _ _ _ _ E c₂ vk params product H I A fmp W P call hgen hlink hE
    hconst hvk hcodec hP hholds hx hfmp
  rw [hL H I A fmp W P call hgen hlink,
    hA E c₂ vk params product H I A fmp W P call hgen hlink hE hconst hvk hcodec hP hholds hx
      hfmp]

/-- **Failure monotonicity, the headline and the guard give soundness whatever the gas.**

    In words: for any generator, if `Statements.FailureMonotone`,
    `Statements.CertifiedGenerator` and `Statements.GuardFailsClosed` hold, so does
    `Statements.SoundDespiteFailures`.

    Hypotheses: the three statements. No other.

    What it does not say: that any of them holds of any generator.

    Proof: a run that returns `true` despite failures gives one without failures. If the
    headline's condition on the free-memory pointer holds (always for `pin`), the headline
    applies. Otherwise the layout is `raised` and the pointer is above the base, and the guard
    statement says no call returns `true`.

    Used by: the final assembly of the on-chain reading of SPEC §2.4. -/
theorem soundDespiteFailures_of {gen : Generator} (hM : Statements.FailureMonotone gen)
    (hC : Statements.CertifiedGenerator gen) (hG : Statements.GuardFailsClosed gen) :
    Statements.SoundDespiteFailures gen := by
  -- A run returning `true` despite failures gives one without failures. If the headline's
  -- condition on the free-memory pointer holds, the headline turns the run into the
  -- Reference's acceptance. Otherwise the layout is `raised` with the pointer above the base,
  -- and the guard says no such run exists.
  intro G₁ G₂ Gₜ _ _ _ _ _ _ _ _ _ _ E c₂ vk params product H I A fmp W P call hgen hlink hE
    hconst hvk hcodec hP hholds hx hacc
  have hrun := hM H I A fmp W P call hgen hlink hacc
  by_cases hfmp : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase
  · exact ((hC E c₂ vk params product H I A fmp W P call hgen hlink hE hconst hvk hcodec hP
      hholds hx hfmp).mp hrun).2
  · have hraised : I.render.layout = .raised := Classical.byContradiction fun h =>
      hfmp fun h' => absurd h' h
    have hlt : I.layoutBase < fmp.toNat := Nat.lt_of_not_le fun h => hfmp fun _ => h
    exact absurd hrun (hG H I A fmp W P call hgen hlink hraised hlt)

end Midfall
