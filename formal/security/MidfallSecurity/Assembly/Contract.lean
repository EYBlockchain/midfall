import MidfallSecurity.Statements
import MidfallSecurity.Assembly.Layers
import Midfall.Statements

/-!
# Layer F, W7.F2: T7 at the contract (from the generated contract to T3)

## What this file is
The contract-level soundness theorem `contract_sound` (SPEC §7.6, chapter F §3.7 and G9). It
composes the main package's `Midfall.Statements.SoundDespiteFailuresZeroSafe` with layer F's
`contractSoundCore_of_soundCore`, which turns T3 (`Statements.SoundCore`) into T7
(`Statements.ContractSoundCore`).

## What it is for
`Statements.ContractSoundCore` starts from `ZeroSafe.Accepts`, the verdict of the zero-safe
verifier on bytes. `SoundDespiteFailuresZeroSafe` is what the main package proves about the
generated contract: an accepted call of the contract yields `S.ZeroSafeAccepts H I cd` unless the
two failing pairing checks cancel (event A3). `contract_sound` applies the two in sequence and
unpacks the result into the public inputs, the messages, the zero-safe run on their wire form,
and T3's `Outcome` for every choice of coefficients.

## Where it sits
Imports `MidfallSecurity.Statements` (`ContractSoundCore`, `SoundCore`, `Outcome`),
`MidfallSecurity.Assembly.Layers` (`contractSoundCore_of_soundCore`) and `Midfall.Statements`
(the main package's `SoundDespiteFailuresZeroSafe` and `Setting`). Imported by nothing yet; the
headline file `Assembly/Headline.lean` is to use `contract_sound` for T7.

## The main declarations
* `envOk_of_faithful`: `Core.EnvOk` follows from the `Faithful` hypotheses of a setting (the
  field-size bound, the point-codec laws, dummy queries off, committed instances on).
* `contract_sound`: the contract corollary. For a setting `S`, a layer record `L` at the
  BLS12-381 scalar field `r` and its groups, and `SoundCore L`, if the generator accepts `I` and
  the contract can return `true` on `call` (despite failures), with the setting faithful, no A3
  on the zero-safe run, and the key/setup/input conditions of T7, then `call.calldata` carries
  public inputs `inst` of size `I.ni` and messages `ms` on which the zero-safe verifier accepts
  the wire form `msgsWire S.E ms`, and T3's `Outcome` holds for every coefficient assignment `ρ`.

## How to read it
First `envOk_of_faithful`, then `contract_sound`. The main package theorem is taken as the
hypothesis `hSound : SoundDespiteFailuresZeroSafe gen`: the theorem in the main package,
`Midfall.Proofs.gen_soundDespiteFailuresZeroSafe`, is not in the available build of
`Midfall.Proofs.Main` (the main package's oleans in this worktree stop before
`Proofs/ZeroSafe/Statements.lean`), and the security package never builds the main package. The
statement is the same with `gen := Midfall.gen` and that theorem supplied by the caller.

## What it does not do
* It does not prove `SoundDespiteFailuresZeroSafe gen` itself.
* It does not mention the accumulator fold `T5` (`Statements.DeferredCheckSound`) or T6: the
  accumulator check that the contract's verdict carries (`accumulatorOk` in `ZeroSafe.Accepts`,
  the separate `KzgAcc.check` of the accumulator read from the public inputs) is passed through
  from the main package's conclusion. A3, the only remaining interaction between the proof's and
  the accumulator's pairing checks, is the explicit hypothesis
  `¬ S.ZeroSafeAccPairingCancels H I call.calldata`.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open YulSemantics
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Spec
open Midfall.Ir (Precompiles)
open Midfall.Security

/-- **`EnvOk` from the hypotheses of a faithful setting.** In words: the four conditions of
    `Core.EnvOk` for `Features.of I.render` are consequences of `S.Faithful I P`: the scalar
    field fits in 32 bytes (`r ≤ 2^256`), the point codec is lawful, the dummy queries are off,
    and committed instances are on. Used by `contract_sound` to apply T7 without an extra
    `EnvOk` hypothesis.

    * Hypotheses: `h`, the setting is faithful to the input and the precompiles.
    * Does not say: anything about `DeltaOf`, `SrsOf` or `KeyOf`, which remain hypotheses of
      `contract_sound`.
    * Proof: the three non-numeric fields are the corresponding fields of `h`; `r ≤ 2^256` is
      the arithmetic bound on BLS12-381's scalar field; `committedInstances` is definitionally
      `true` in `Features.of`. -/
theorem envOk_of_faithful {S : Setting} {I : GenInput} {Pc : Precompiles}
    (h : S.Faithful I Pc) : EnvOk S.E (Features.of I.render) where
  small := by
    -- `r` is 255 bits; the comparison reduces as arithmetic on the numeral.
    norm_num [Midfall.Assumptions.r]
  codec := h.codec
  dummy := h.noDummies
  committed := rfl

/-- **T7 at the contract** (SPEC §7.6, chapter F §3.7, gap G9): the composition of the main
    package's `SoundDespiteFailuresZeroSafe` with layer F's `contractSoundCore_of_soundCore`.

    In words: fix a generator `gen` for which `SoundDespiteFailuresZeroSafe` holds (in the main
    package, `gen` is `Midfall.gen`), a setting `S` for the BLS12-381 scalar field `r`, a layer
    record `L` for `S`'s groups, and T3's `SoundCore L`. Take an input `I` on which the
    generator succeeds with artifacts `A`, a linked deployment `W`, a faithful precompile model
    `Pc`, and a call `call` on which the contract can return `true` despite failures. Suppose
    A3 (`ZeroSafeAccPairingCancels`) does not occur on the zero-safe run, the inputs satisfy
    T3's hypotheses (`DeltaOf`, `SrsOf`, `KeyOf`, at most `C.n` public inputs and fewer than
    `2^31`), and the polynomial coefficients are represented under the setup secret `τ` with
    `N` powers. Then `call.calldata` carries public inputs `inst` of size `I.ni` and messages
    `ms` such that the zero-safe verifier accepts the wire form `msgsWire S.E ms` on `inst`,
    and for every representation `ρ` T3's `Outcome` holds at the challenges the record derives.
    * Hypotheses: `hSound`, `SoundDespiteFailuresZeroSafe gen`; `h3`, `SoundCore L`;
    `hgen : gen H I = .ok A`; `hlink : Linked A W`; `hfaith : S.Faithful I Pc`;
    `hnoA3 : ¬ S.ZeroSafeAccPairingCancels H I call.calldata`;
    `hacc : Contract.AcceptsDespiteFailures A fmp W Pc H call`;
    `hD : DeltaOf S.E C`; `hSrs : SrsOf τ S.params`; `hK : KeyOf C (Features.of I.render) τ N S.vk`;
    `hni : I.ni ≤ C.n`; `hni31 : I.ni < 2 ^ 31`. `EnvOk` is derived from `hfaith`
    (`envOk_of_faithful`).
    * Does not say: that `SoundDespiteFailuresZeroSafe gen` holds for the deployed generator
      (main package), nor T3 itself (`SoundCore L`), nor anything about T5/T6 (the accumulator
      check is inside `ZeroSafe.Accepts` from `hSound`, and T5 is not used here).
    * Proof: `hSound` gives `S.ZeroSafeAccepts H I call.calldata`, which is
      `ZeroSafe.Accepts S.E H (Features.of I.render) S.params S.vk I.ni I.config.accumulator
      call.calldata` definitionally; apply `contractSoundCore_of_soundCore L h3` with
      `EnvOk` from `envOk_of_faithful`. -/
theorem contract_sound (gen : Generator)
    (hSound : Midfall.Statements.SoundDespiteFailuresZeroSafe gen)
    (S : Setting)
    (L : Layers Midfall.Assumptions.r S.G₁ S.G₂ S.Gₜ)
    (h3 : Statements.SoundCore L) :
    ∀ (H : Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
      (Pc : Precompiles) (call : Call) (C : Circuit (Fr Midfall.Assumptions.r))
      (τ : Fr Midfall.Assumptions.r) (N : ℕ),
      gen H I = .ok A → Linked A W → S.Faithful I Pc →
      ¬ S.ZeroSafeAccPairingCancels H I call.calldata →
      Contract.AcceptsDespiteFailures A fmp W Pc H call →
      DeltaOf S.E C → SrsOf (P := S.pairing) τ S.params →
      KeyOf (P := S.pairing) C (Features.of I.render) τ N S.vk →
      I.ni ≤ C.n → I.ni < 2 ^ 31 →
      ∃ (inst : Array (Fr Midfall.Assumptions.r))
        (ms : List (Msg (Fr Midfall.Assumptions.r) S.G₁)),
        inst.size = I.ni ∧
        verifyVia (Gₜ := S.Gₜ) zeroSafePartials S.E H (Features.of I.render) S.params S.vk
            inst (msgsWire S.E ms) = .ok () ∧
        ms.map Msg.slot = schedule S.vk (Features.of I.render) ∧
        ∀ ρ : Reps (P := S.pairing) τ N ms,
          Outcome L S.E C (Features.of I.render) S.vk τ N inst ms ρ
            (L.challenges H S.E (Features.of I.render) S.vk inst ms) := by
  intro H I A fmp W Pc call C τ N hgen hlink hfaith hnoA3 hacc hD hSrs hK hni hni31
  -- Step 1: the main package's theorem gives the zero-safe verdict on the calldata.
  have hzs : ZeroSafe.Accepts S.E H (Features.of I.render) S.params S.vk I.ni
      I.config.accumulator call.calldata :=
    hSound S H I A fmp W Pc call hgen hlink hfaith hnoA3 hacc
  -- Step 2: `contractSoundCore_of_soundCore` turns that verdict into T3's conclusion.
  exact contractSoundCore_of_soundCore L h3 S.E H (Features.of I.render) S.params S.vk
    I.ni I.config.accumulator call.calldata τ N C
    (envOk_of_faithful hfaith) hD hSrs hK hni hni31 hzs

end Midfall.Security.Assembly
