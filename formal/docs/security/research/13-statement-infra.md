# 13. Statement infrastructure, house rules, non-vacuity assets

Research report for the specification of a security layer on the Reference verifier.
Tree read: `W = /Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`
(commit `41295e8a`). All paths below are relative to `W/formal/` unless they start with `/`.
Nothing was built and no file of `W` or `L` was changed. Every claim is from reading, with two
exceptions that are marked where they occur: tables computed from the recorded JSON files by
read-only one-line scripts (§3(b)), and one timing run of a test program that was already built
(§3(b), "How long"). Where I could not verify something I say so; §7 collects those points.

Status of this file: complete (sections 1 to 7). §6 is the short list of findings.

---

## 1. How the existing headline statements are phrased

### 1.1 The type-class context and the parameters every Reference function takes

Every file of the Reference layer opens with the same `variable` block. Copy from
`Midfall/Reference/Verdict.lean:73-77` (identical in `Accepts.lean:53-57`,
`Exec/Native.lean:68-73`, `Spec/Exclusions.lean:126-130`, `Spec/Input.lean:309-312` at `p := r`):

```lean
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
```

* `Fr p := ZMod p` (`Midfall/Reference/Common/Curve.lean:46`, `abbrev`, namespace `Midfall`).
* `PrimeOrderWith` is ArkLib's (`import ArkLib.Data.GroupTheory.PrimeOrder`, `Curve.lean:3`).
* `AdmissiblePairing` (`Curve.lean:51-80`, namespace `Midfall`): fields `e : (Additive G₁) →ₗ[ZMod p]
  (Additive G₂) →ₗ[ZMod p] (Additive Gₜ)`, `g₁ : G₁`, `g₂ : G₂`, `hG₁ : g₁ ≠ 1`, `hG₂ : g₂ ≠ 1`,
  `hNonDeg : e (Additive.ofMul g₁) (Additive.ofMul g₂) ≠ 0`, `decEqG₁ : DecidableEq G₁`,
  `decEqGₜ : DecidableEq Gₜ`. Its docstring says it is "shaped like the parameters of ArkLib's KZG,
  so that ArkLib's theorems apply to it" and cites `ArkLib/Commitments/Functional/KZG/Basic.lean:47-52`.
  Groups are **multiplicative** (`Group`), with the module structure on `Additive G`. `p` is an
  `outParam`, `Gₜ` is an `outParam`. The universe is `Type` (not `Type*`) at every use site.
* The groups are `Type`-valued parameters, never a concrete curve (ADR 0004, "No concrete BLS12-381:
  the algebra is abstract", `lakefile.toml:14-15`).

The parameters of the verifier, in the order of `Reference.verify` (`Verdict.lean:88-90`):

| Name | Type | Defined at |
| --- | --- | --- |
| `E` | `VerifierEnv p G₁ G₂ Gₜ` (fields `g1 : G1Codec G₁`, `field : FieldConsts (Fr p)`, `delta : Fr p`, `dummyQueries : Bool`) | `Reference/Exec/Native.lean:77-106` |
| `H` | `Hash := Bytes → H256` | `Reference/Exec/Native.lean:110` |
| `F` | `Features` (fields `committedInstances`, `truncatedChallenges`, `outerFewerPointSets`, `outerSingleHCommitment`) | `Reference/Exec/Features.lean:47` |
| `params` | `ParamsVerifierKZG G₁ G₂` (fields `sG2`, `nG2Prepared`, `sG2Prepared : G₂`) | `Reference/Exec/Kzg/Params.lean:46-52` |
| `vk` | `VerifyingKey (Fr p) G₁` (fields `domain`, `fixedCommitments`, `permutation`, `cs : ConstraintSystem Fr`, `csDegree`, `transcriptRepr`) | `Reference/Exec/VerifyingKey.lean:61-78` |
| `inst` | `Array (Fr p)` (one public-input column) | |
| `π` | `Bytes` (native proof: 48-byte compressed points, 32-byte LE scalars) | |

`Gₜ` is a phantom of `DualMSM`, so every call names it: `verify (Gₜ := Gₜ) E H F params vk inst π`.

### 1.2 The Reference verdict (the right-hand side of everything)

`Midfall/Reference/Verdict.lean:88-94`, namespace `Midfall.Reference`:

```lean
def verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit := do
  let (g, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
    (Transcript.initWithHash H π)
  t.assertEmpty
  unless DualMSM.check g params do throw (Fault.error Error.opening)
```

So `verify` = run `prepare` on one proof, with **one committed instance equal to the identity
(`[[1]]`)** and **one public-input column** `inst`; require all bytes read; check the pairing.
`verify_keccak` (`Verdict.lean:143-147`): at `H = keccak256` it is the port's `verifyNative`, by `rfl`.
Acceptance is `= .ok ()`. The error type `Fault` distinguishes `Fault.error e` (Rust `Err`) from
`Fault.panic site` (Rust panic) (`Reference/Exec/Error.lean:72-87`).

Companions in the same file:
* `readMsgs E H F vk inst π : Option (List (Msg (Fr p) G₁))` (`Verdict.lean:102-114`): the messages
  the run read, taken from the transcript's read log.
* `repack E H F vk inst π : Option Bytes` (`Verdict.lean:121-124`): contract calldata.
* `AcceptsProof E H F params vk cd : Prop` (`Verdict.lean:136-140`).
* `verify_iff_msgs` (`Verdict.lean:228-233`):
  ```lean
  theorem verify_iff_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
      (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
      (π : Bytes) (hc : E.g1.compressedRoundtrip) :
      verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
      ∃ ms, readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()
  ```
  This is **the existing bytes-to-messages refinement step, for every hash**. A security layer
  should start from `verifyMsgs`/`prepareMsgs` and reach `verify` through this theorem; its one
  hypothesis is the codec law `E.g1.compressedRoundtrip` (`Common/Codec.lean:136-137`), which is a
  field of `G1CodecLaws` (`Spec/Assumptions/Codec.lean`).

The full verdict, `Midfall/Reference/Accepts.lean:88-95`:

```lean
def Accepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) : Prop :=
  ∃ (π : Bytes) (inst : Array (Fr p)),
    inst.size = ni ∧
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ∧
    repack (Gₜ := Gₜ) E H F vk inst π = some cd ∧
    accumulatorOk E params vk acc inst
```

`accumulatorOk` (`Reference/AccumulatorVerdict.lean:338-345`):

```lean
def accumulatorOk (E : VerifierEnv p G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (acc : Option AccumulatorEncoding) (inst : Array (Fr p)) :
    Prop :=
  match acc with
  | none => True
  | some enc => ∃ a : KzgAcc (Fr p) G₁ G₂ Gₜ,
      readAcc E.g1 vk enc inst = some a ∧
        KzgAcc.check a params (selfVkFixedBases (P := P) vk) = .ok true
```

Message form of the full verdict, `accepts_iff` (`Accepts.lean:144-153`), again under
`hc : E.g1.compressedRoundtrip`:

```lean
    Accepts E H F params vk ni acc cd ↔
      ∃ (π : Bytes) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)),
        inst.size = ni ∧
        readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () ∧
        cd = calldataOf E.g1 ms (inst.toList.map frWord) ∧
        accumulatorOk E params vk acc inst
```

Other theorems there: `accepts_none_iff` (`:109`), `accepts_imp_acceptsProof` (`:124`).

**Facts about `Accepts` that the security layer must respect**
* The existential over `(π, inst)` is shared by all four conjuncts: the public inputs of the
  accumulator check are the ones `verify` accepted.
* `inst` is one column (`Array (Fr p)`); the committed instance is fixed to the identity. A
  soundness statement "about `Reference.verify`" is therefore about halo2 proofs with **exactly
  two instance columns, the first committed with commitment 1, the second holding `inst`**
  (`Supported.instanceColumns : I.vk.cs.numInstanceColumns = 2`, `Spec/Supported.lean:306`;
  `Statements.lean:170-171` "Anything about the Rust verifier with … another committed instance
  than the identity" is listed as not covered).
* The accumulator's fixed bases are read from `vk` itself (`selfVkFixedBases vk`,
  `AccumulatorVerdict.lean:232-238`: `-G = P.g₁⁻¹`, then the key's fixed and permutation
  commitments, name-ascending). So `accumulatorOk` is about an accumulator for the **same** key
  ("self_vk"), which is the shape of an IVC step.

### 1.3 `Setting` and `Setting.Faithful`

`Midfall/Spec/Setting.lean:66-91`, namespace `Midfall.Spec`; opens `Midfall.Halo2 Midfall.Assumptions`:

```lean
structure Setting where
  {G₁ : Type} {G₂ : Type} {Gₜ : Type}
  [group₁ : Group G₁] [group₂ : Group G₂] [groupₜ : Group Gₜ]
  [order₁ : PrimeOrderWith G₁ r] [order₂ : PrimeOrderWith G₂ r] [orderₜ : PrimeOrderWith Gₜ r]
  [module₁ : Module (ZMod r) (Additive G₁)] [module₂ : Module (ZMod r) (Additive G₂)]
  [moduleₜ : Module (ZMod r) (Additive Gₜ)] [pairing : AdmissiblePairing G₁ G₂ Gₜ]
  E : VerifierEnv r G₁ G₂ Gₜ
  c₂ : G2Enc G₂
  vk : VerifyingKey (Fr r) G₁
  params : ParamsVerifierKZG G₁ G₂
  product : Midfall.Yul.PairingProduct

attribute [instance] Setting.group₁ Setting.group₂ Setting.groupₜ Setting.order₁ Setting.order₂
  Setting.orderₜ Setting.module₁ Setting.module₂ Setting.moduleₜ Setting.pairing
```

**The scalar field of a `Setting` is fixed to `r`**, `Midfall.Assumptions.r : ℕ :=
BLS12_381.scalarFieldSize` (`Spec/Assumptions/Pairing.lean:56`, an `abbrev`; CompPoly provides
`Fact (Nat.Prime scalarFieldSize)`; `fr_eq_compPoly : Fr r = BLS12_381.ScalarField := rfl`,
`:63`). The Reference functions are generic in `p`; only the Spec layer fixes `p := r` ("because the
generated text contains that modulus", SPEC §2.4 line 439-440).

`Setting.Faithful` (`Setting.lean:98-116`):

```lean
structure Faithful (S : Setting) (I : GenInput) (P : Precompiles) : Prop where
  noDummies : S.E.dummyQueries = false
  constants : RustConstants S.E
  input : Decodes S.E S.c₂ I S.vk S.params
  codec : G1CodecLaws S.E.g1
  honest : HonestPrecompiles P S.product
  curve : Eip2537.Holds S.E.g1 S.c₂ S.product
```

The definitions that the headline uses (`Setting.lean:118-153`), with
`variable (S : Setting) (H : Halo2.Hash) (I : GenInput) (cd : Bytes)`:

```lean
def RustAccepts : Prop :=
  Reference.Accepts S.E H (Features.of I.render) S.params S.vk I.ni I.config.accumulator cd
def LookupZeroDenominator : Prop :=
  Reference.LookupZeroDenominator (Gₜ := S.Gₜ) S.E H (Features.of I.render) S.vk I.ni cd
def EvalChallengeInDomain : Prop :=
  Reference.EvalChallengeInDomain S.E H (Features.of I.render) S.params S.vk I.ni
    I.config.accumulator cd
def AccPairingCancels : Prop :=
  Reference.AccPairingCancels S.E H (Features.of I.render) S.params S.vk I.ni
    I.config.accumulator cd
def Excluded : Prop :=
  S.LookupZeroDenominator H I cd ∨ S.EvalChallengeInDomain H I cd ∨ S.AccPairingCancels H I cd
theorem rustAccepts_of_evalChallengeInDomain (h : S.EvalChallengeInDomain H I cd) :
    S.RustAccepts H I cd
```

So in a headline, the instantiation of the Reference parameters is always
`E := S.E`, `F := Features.of I.render`, `params := S.params`, `vk := S.vk`, `ni := I.ni`,
`acc := I.config.accumulator`, and `H` universally quantified.
`Features.of` (`Spec/Input.lean:179-183`) sets `committedInstances := true`,
`truncatedChallenges := o.truncatedChallenges`, `outerFewerPointSets := false`,
`outerSingleHCommitment := false`.

Relevant fields of `Faithful` for a security layer (the others are about bytes and the EVM):
* `noDummies : S.E.dummyQueries = false` — the KZG multi-open has no dummy queries.
* `constants : RustConstants S.E` (`Spec/Input.lean:348-353`): `E.field = frFc`, `E.delta = frDelta`.
  The permutation argument reads `E.delta`; a soundness lemma for the permutation argument needs
  the cosets `delta^i · H` to be disjoint, which is a property of `frDelta` at `r` (see
  `Spec/Assumptions/TwoAdicity.lean`, not read in full).
* `codec : G1CodecLaws S.E.g1` — gives `compressedRoundtrip`, hence `verify_iff_msgs`.
* `input : Decodes S.E S.c₂ I S.vk S.params` (`Spec/Input.lean:328-340`) — ties `params` to the
  SRS: `I.srs.g2 = c₂.toEip params.nG2Prepared⁻¹`, `I.srs.sG2 = c₂.toEip params.sG2Prepared`, and
  `g1GeneratorEip = E.g1.toEip P.g₁`. **Nothing in `Faithful` says that `params.sG2Prepared` is
  `τ • g₂` for a secret `τ`, that `params.nG2Prepared = P.g₂⁻¹`, or that `vk`'s commitments are KZG
  commitments of a circuit's polynomials.** Those are exactly the new hypotheses of the security
  layer (the SRS predicate and `KeyOf circuit vk`).

### 1.4 The generator input

`Midfall/Spec/Input.lean:235-248`:

```lean
structure GenInput where
  vk : VerifyingKey (Fr r) Bytes     -- commitments as 128-byte EIP-2537 bytes
  srs : RawSrs                       -- g2, sG2 as 256-byte EIP-2537 bytes
  config : GeneratorConfig           -- numInstances : Nat, accumulator : Option AccumulatorEncoding
  render : RenderOptions             -- vk, quotient, diagnostics, truncatedChallenges, layout, quotientLowering
def GenInput.ni (I : GenInput) : Nat := I.config.numInstances
```

`Supported I` (`Spec/Supported.lean:297-397`) is the class on which `gen` succeeds. Fields that bear
on a security statement: `advice : 0 < numAdviceColumns`; `instanceColumns : numInstanceColumns = 2`;
`instanceQueriesCur`; `accumulator`/`accNoTail` (v1: no fixed-base scalar tail:
`I.ni = enc.offset + accPayloadWords enc.kind`); `keyShape : KeyFits I`; `domain : orderExactly
I.vk.domain.omega (2 ^ k) ∧ omega * omegaInv = 1 ∧ barycentricWeight * 2^k = 1`; `challengePhase`
(challenges are allowed, each in an existing phase); `permutation : PermutationRead`; `degree :
I.vk.cs.degree.toOption = some I.vk.csDegree`; `lookups` (chunkable); `blinding`; `counts`;
`rotations : RotationsApart`; `opening : OpeningFits`; `adviceOpened`; `pointSetsFixed`;
`lagrange`; `firstRun`; `gateReads`; `size`; `quotient`; `compiler`.

Note the second, older shape predicate `VerifyingKey.WellFormed vk F`
(`Reference/Exec/VerifyingKey.lean:154-…`), which has `singlePhase : vk.cs.numChallenges = 0`. Its
docstring says "No theorem in this file uses the structure; `Spec/Supported.lean` lists it among the
conditions not yet part of `Supported`". **It must not be reused as the hypothesis of the general
(multi-phase) theorem**: it forbids challenges. It is usable only for the "plain corollary".

### 1.5 The contract's verdict

`Midfall/Spec/Shell.lean:373-377` and `:383-387` (read after the first draft of this section):

```lean
def Contract.Accepts (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles)
    (H : Halo2.Hash) (call : Call) : Prop :=
  ∃ V' st', Run (evmWithExternal (Midfall.Ir.ordinaryCalls P) ExternalCreates.none
      ExternalGas.any) (Shell.code A fmp) (Shell.callState W H call) V' st' .halt ∧
    st'.halted = some (.ret, abiTrue)

def Contract.AcceptsDespiteFailures (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (H : Halo2.Hash) (call : Call) : Prop :=
  ∃ V' st', Run (evmWithExternal (Midfall.Ir.mayFail P) ExternalCreates.none
      ExternalGas.any) (Shell.code A fmp) (Shell.callState W H call) V' st' .halt ∧
    st'.halted = some (.ret, abiTrue)
```

Other objects of that file: `structure Artifacts` (`:77`), `structure Call` (`:293`),
`structure Linked` (`:351`). `Meaning.Accepts` is `Midfall/Spec/Verdict.lean:142-146`.

### 1.6 The main statements (all in `Midfall/Statements.lean`, namespace `Midfall.Statements`)

Each statement is a `def … (gen : Generator) : Prop`, with every object universally quantified
inside. `Generator := Halo2.Hash → GenInput → Except GenError Artifacts` (`Statements.lean:216`).

```lean
-- Statements.lean:348-353   (the security statement)
def SoundDespiteFailures (gen : Generator) : Prop :=
  ∀ (S : Setting) (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → S.Faithful I P →
    ¬ S.LookupZeroDenominator H I call.calldata → ¬ S.AccPairingCancels H I call.calldata →
    Contract.AcceptsDespiteFailures A fmp W P H call → S.RustAccepts H I call.calldata

-- Statements.lean:397-402
def SoundDespiteFailuresZeroSafe (gen : Generator) : Prop :=
  ∀ (S : Setting) (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → S.Faithful I P →
    ¬ S.ZeroSafeAccPairingCancels H I call.calldata →
    Contract.AcceptsDespiteFailures A fmp W P H call → S.ZeroSafeAccepts H I call.calldata

-- Statements.lean:522-527   (the headline)
def CertifiedGenerator (gen : Generator) : Prop :=
  ∀ (S : Setting) (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → S.Faithful I P → ¬ S.Excluded H I call.calldata →
    (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) →
    (Contract.Accepts A fmp W P H call ↔ call.value = 0 ∧ S.RustAccepts H I call.calldata)

-- Statements.lean:491-496
def Algebra (gen : Generator) : Prop :=
  ∀ (S : Setting) (H : Halo2.Hash) (I : GenInput) (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (call : Call),
    gen H I = .ok A → Linked A W → S.Faithful I P → ¬ S.Excluded H I call.calldata →
    (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) →
    (Meaning.Accepts A fmp W P H call ↔ S.RustAccepts H I call.calldata)

-- Statements.lean:609-610
def Coverage (gen : Generator) : Prop :=
  ∀ (H : Halo2.Hash) (I : GenInput), Supported I → ∃ A, gen H I = .ok A
```

Others, same form: `Lowering` (`:424`), `EveryRunAgrees` (`:451`), `CertifiedGeneratorZeroSafe`
(`:551`), `CertifiedText` (`:579`), `FailureMonotone` (`:627`), `GuardFailsClosed` (`:650`),
`MemorySafe` (`:688`), `MemorySafeDespiteFailures` (`:718`), `PrintedText` (`:737`).
Two compositions are proved in the statement file for any `gen`: `certifiedGenerator_of` (`:754`)
and `soundDespiteFailures_of` (`:777`).

The proofs for `Midfall.gen` are in `Midfall/Proofs/Main.lean` (`gen_certified : Statements.
CertifiedGenerator gen`, `gen_soundDespiteFailures`, `gen_soundDespiteFailuresZeroSafe`, …), and
`Midfall/Proofs/Headline.lean:58-71` pins each type with one line of the form
`example : Statements.SoundDespiteFailures Midfall.gen := gen_soundDespiteFailures`. The gate
(`tools/gates.py`) reads the statement names from `Statements.lean` and fails if one has no such
line; both files are in the `TRUSTED` list of the gate (fingerprints recorded).

The exclusions (`Midfall/Spec/Exclusions.lean`, namespace `Midfall.Reference`):
`Carries` (`:641-646`), `LookupZeroDenominator` A1 (`:711-719`), `EvalChallengeInDomain` A2
(`:746-753`), `PairingCancelsOn` (`:762-780`), `AccPairingCancels` A3 (`:808-812`), `Excluded`
(`:818-823`). Sanity theorems: `accPairingCancels_none` (`:828`), `accPairingCancels_both_fail`
(`:863`), `accepts_of_evalChallengeInDomain` (`:881`), `verify_of_lookupPanic` (`:891`),
`not_accepts_of_accPairingCancels` (`:1267`), `not_accepts_of_lookupZeroDenominator` (`:1305`).

The zero-safe verifier is `Midfall/Reference/ZeroSafe.lean` (384 lines) with events in
`Midfall/Spec/ZeroSafeEvents.lean`; `S.ZeroSafeAccepts H I cd` is `S.RustAccepts` for the verifier
with `logup.rs:460`'s inversion replaced by a product.

### 1.7 How a security layer must be phrased so that "the contract accepts ⟹ knowledge-soundness
conclusion" composes

The chain that already exists is

```
Contract.AcceptsDespiteFailures A fmp W P H call
   ⟹ (gen_soundDespiteFailures; hyps: gen H I = .ok A, Linked A W, S.Faithful I P, ¬A1, ¬A3)
S.RustAccepts H I call.calldata
   = Reference.Accepts S.E H (Features.of I.render) S.params S.vk I.ni I.config.accumulator cd
   = ∃ π inst, inst.size = I.ni ∧ Reference.verify S.E H F S.params S.vk inst π = .ok ()
               ∧ Reference.repack … = some cd ∧ accumulatorOk S.E S.params S.vk acc inst
```

So the new layer composes if and only if its soundness conclusion has as its premise exactly
(a) `Reference.verify (Gₜ := Gₜ) E H F params vk inst π = .ok ()` and, for the accumulator part,
(b) `accumulatorOk E params vk acc inst`, **with the same `E H F params vk inst`**, and the same
type-class context. Concretely:

1. **Same binder block.** State the layer generically in `p` with the `variable` block of §1.1
   (so that it is also true at a toy prime, which is what makes non-vacuity examples possible), and
   let the corollary instantiate `p := r` through `S : Setting`. Do not introduce a second pairing
   class: use `AdmissiblePairing G₁ G₂ Gₜ` and bridge to ArkLib's KZG parameters with a lemma, as
   `Curve.lean` intends.
2. **Same arguments, same order**: `(E) (H) (F) (params) (vk) (inst) (π)`. `F`, `ni`, `acc` are free
   in the Reference layer and are instantiated by `Features.of I.render`, `I.ni`,
   `I.config.accumulator` only in the corollary.
3. **The hash.** Every existing statement is `∀ H : Hash`; "that `H` is Keccak-256 is a deployment
   fact, not a hypothesis" (`Statements.lean:22-24`). A ROM statement cannot be `∀ H`: it is a
   probability over `H`. This is the one real mismatch. Two ways to keep composition:
   * *Pointwise/deterministic core* (composes verbatim): prove, for every fixed `H`, a statement of
     the form `verify … = .ok () → Extracted ∨ Bad H π inst`, where `Bad` is an explicitly defined
     event on the run (a challenge fell in a small set, or an AGM/KZG break is exhibited), exactly
     in the style of `Excluded`. This composes with `SoundDespiteFailures` by modus ponens and gives
     `Contract.AcceptsDespiteFailures … → Extracted ∨ Bad ∨ A1 ∨ A3`.
   * *Probabilistic wrapper*: a separate theorem, in VCVio's oracle-computation monad, that bounds
     `Pr[Bad]` over a random `H` for an algebraic adversary with `q` queries. It is stated about the
     same `Bad`, so the two parts meet in one definition.
   The existing development already does precisely this split for the exclusions: counts proved in
   `Midfall/Proofs/Rarity.lean` (`a2_count`, `a3_atMostOne`, `a1_beta_count`, `a1_x_count`), "the
   step from counts to odds" not proved (SPEC §2.5 "Why a prover cannot use the events";
   `Statements.lean:168-169`). The new layer is the place where that step gets proved.
4. **A1 and the panic.** `Reference.verify` returns `.error (Fault.panic …)` on a zero lookup
   denominator, so `verify … = .ok ()` already excludes A1; soundness of the Rust verifier itself
   needs no A1 exclusion. But the contract-level corollary goes through either
   `SoundDespiteFailures` (hypothesis `¬A1`, which a prover can violate at will, SPEC §2.5 "A1
   itself is not rare") or `SoundDespiteFailuresZeroSafe` (no A1, conclusion `S.ZeroSafeAccepts`).
   `Statements.lean:80-83`: "SoundDespiteFailuresZeroSafe is the one to rely on". **Therefore the
   lookup soundness lemma should be proved for the zero-safe verifier** (`Reference/ZeroSafe.lean`)
   **and the Rust `verify` obtained as a corollary** via `zeroSafe_accepts_of_accepts`
   (`Midfall/Proofs/ZeroSafe/Bridges.lean:295-298`, read:
   `theorem zeroSafe_accepts_of_accepts (E) (H) (F) (params) (vk) (ni) (acc) (cd)
   (h : Accepts E H F params vk ni acc cd) : ZeroSafe.Accepts E H F params vk ni acc cd`, no
   hypothesis; the converse is `accepts_or_a1_of_zeroSafe` at `:318-322`, with conclusion
   `Accepts … ∨ LookupZeroDenominator …` under `E.dummyQueries = false`; the statement-level
   bridge is `soundDespiteFailures_of_zeroSafe`, `Midfall/Proofs/ZeroSafe/Statements.lean:50`).
   `Statements.lean:166-167` lists as *not covered* "That the zero-safe verifier is sound as a proof
   system on a call in A1" — this is the exact gap the new layer closes, and the LogUp lemma must be
   stated with partial products multiplied out and denominators possibly zero.
5. **A3.** The contract batches the proof's pairing check and the accumulator's with
   `α = batchAlpha H …`. The corollary keeps `¬A3` as a hypothesis, or the new ROM layer bounds
   `Pr[A3]` (`a3_atMostOne` gives the count: at most one `α`). This is a natural extra lemma of the
   Fiat–Shamir layer and removes the last unexplained exclusion.
6. **A2** needs nothing: `rustAccepts_of_evalChallengeInDomain`. But the PIOP lemmas (vanishing
   argument, Lagrange evaluation of the instance) divide by `x^n − 1`; in A2 the Rust verifier goes
   on with `l_i(x)` computed by a `batch_invert` that leaves zero as zero. The abstract verifier
   must model that, or `x^n = 1` must be one of the `Bad` events (count `n`, `a2_count`).
7. **The key.** The existing statements take `vk` as given. The new hypothesis is `KeyOf circuit vk`
   (decision 6), plus an SRS predicate on `params` (and on the hidden G1 powers the commitments are
   made with). `Decodes` (§1.3) is where `params` meets the bytes of the SRS; `KeyOf` and the SRS
   predicate should be stated on `S.vk`/`S.params` so that the corollary is literally
   `S.Faithful I P → KeyOf C S.vk → SrsOf srs S.params → …`.
8. **`inst` and the statement.** In `Accepts`, `inst` is existential. The knowledge-soundness
   conclusion must be existential in the same way: "there are `π inst` with `inst.size = I.ni`,
   `repack … = some cd`, and (a witness for `inst` exists ∨ Bad)". The public inputs are determined
   by the calldata (`carries_inst_eq`, `Exclusions.lean:1228`), so the corollary can also be stated
   "for the `inst` the calldata carries".
9. **Form.** Follow the house form: a `def Statements.X … : Prop` with all binders explicit, proved
   elsewhere, and a line in a `Headline.lean` that pins the type.

A shape that satisfies all of the above (sketch only; names are proposals):

```lean
namespace Midfall.Security
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type} … [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Deterministic core, for every hash. -/
theorem verify_sound_or_bad (E) (H : Hash) (F) (params) (vk) (C : Circuit (Fr p))
    (hkey : KeyOf C vk) (hsrs : SrsOf srs params) (henv : EnvOk E) (hF : F.committedInstances = true)
    (inst : Array (Fr p)) (π : Bytes) (rep : AlgebraicRep srs vk π) :
    Reference.verify (Gₜ := Gₜ) E H F params vk inst π = .ok () →
      (∃ w, C.Satisfied inst (challengesOf …) w) ∨ BadChallenge E H F vk inst π rep ∨ KzgBreak srs rep

/-- Contract-level corollary at `p := r`. -/
def Statements.ContractKnowledgeSound (gen : Generator) : Prop :=
  ∀ (S : Setting) (H) (I) (A) (fmp) (W) (P) (call) (C : Circuit (Fr r)),
    gen H I = .ok A → Linked A W → S.Faithful I P → KeyOf C S.vk → SrsOf … S.params →
    ¬ S.ZeroSafeAccPairingCancels H I call.calldata →
    Contract.AcceptsDespiteFailures A fmp W P H call →
    ∃ π inst, inst.size = I.ni ∧ Reference.repack S.E H (Features.of I.render) S.vk inst π = some call.calldata ∧
      (… extracted witness for inst …  ∨  Bad …)
```

**Parameters and context the new statements must share with the old ones** (summary):
`p` with `[Fact (Nat.Prime p)]` (instantiated at `Midfall.Assumptions.r`); `G₁ G₂ Gₜ : Type` with the
ten instances of §1.1; `E : VerifierEnv p G₁ G₂ Gₜ`; `H : Halo2.Hash`; `F : Features`;
`params : ParamsVerifierKZG G₁ G₂`; `vk : VerifyingKey (Fr p) G₁`; `inst : Array (Fr p)`;
`π : Bytes`; and for the accumulator `acc : Option AccumulatorEncoding`, `ni : Nat`.


---

## 2. The house rules

Sources: `docs/SPEC.md` §13 (lines 2039-2146), `docs/PLAN.md` §3, §5, §6, §7, §9,
`docs/contract-improvements.md`, `docs/TRUSTED-DEFINITIONS.md`, `tools/gates.py` (the docstring at
lines 2-49 is the authoritative list of what is enforced), `README.md` ("Checks").

### 2.1 Proof discipline (SPEC §13.1 to §13.3)

**§13.1 Rules** (lines 2041-2051). Rules 1 to 6 are about Yul block proofs and do not bind a
security layer. The two that do:

* Rule 7: "No `native_decide` and no `bv_decide` under the generic theorems, since both add axioms;
  no `sorry`; no axiom outside the allowed list. Word facts use `omega` and `bv_omega`."
* Rule 8: "The statement file changes only with your approval."

The allowed axioms are `propext`, `Classical.choice`, `Quot.sound` (`tools/gates.py:63`,
`STANDARD`). `decide +kernel` is used in the tree for large-number facts and adds no axiom
(e.g. `Proofs/Witness/Curves.lean:40`, `Proofs/Witness/Main.lean:104`). Where even that is too slow,
the house practice is a `Bool` definition plus `#guard` (compiled evaluation at build time), with a
comment saying why it is not a theorem (`Spec/Assumptions/Pairing.lean:78-87`, `pBaseKats_ok`).

**What the gate enforces mechanically** (`tools/gates.py`, quoted from its docstring and code):

1. Text of `Midfall/`: none of `sorry`, `admit`, `native_decide`, `sorryAx`, a line starting with
   `axiom` (`UNPROVED`, line 82); none of `skipKernelTC`, `addDeclWithoutChecking`, `addDeclCore`,
   `unsafe`, `implemented_by`, `extern`, `csimp`, `opaque`, `partial`, any `debug.` option
   (`UNCHECKED`, lines 83-84). "None of these words is in the code of `Midfall/` today, so there are
   no exceptions." Comments and strings are stripped before the search.
   **Consequence for the new work: `opaque` and `partial` are forbidden words.** An "opaque random
   oracle" or an `opaque` adversary type cannot be written that way; use a parameter or a structure.
2. Lines of at most 100 characters, except in the ported files (`Midfall/Reference/`,
   `Midfall/Spec/Assumptions/`, `Midfall/Spec/Externals.lean`) (`PORTED`, line 62; line 187).
3. Every file has a module docstring (`/-!`), line 188. The names listed under
   `## Main definitions` and `## Main statements` of every header must exist in the file (or the
   bullet must name the file where they are), and every backticked Lean path or module name in a
   docstring must exist (`tools/names.py`). A header that lists a lemma that does not exist fails.
4. Import rules (lines 189-194): a file of `Midfall/Gen`, `Ir`, `Reference`, `Spec` may not import
   `Midfall.Proofs.*`; a file of `Midfall/Reference/` may not import `Midfall.Ir`, `Midfall.Gen`,
   `Midfall.Yul` or `YulSemantics`.
5. Every `.lean` file under `Midfall/` must be imported by the library (`axiom_walk`, lines
   241-243: "not imported by the library").
6. Trusted files are fingerprinted (`TRUSTED`, lines 77-80: `Midfall/Statements.lean`,
   `Midfall/Proofs/Headline.lean`, **all of `Midfall/Spec` and `Midfall/Reference`**, five files of
   `Midfall/Ir`, `vendor/yul-semantics`, `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`).
   A change to any of them fails with "changed: needs the user's approval" until
   `--accept-statements` is run. **Adding a file to `Midfall/Spec/` or `Midfall/Reference/`, or
   changing `lakefile.toml` (e.g. a new `lean_lib` target), therefore needs the user's approval.**
7. Every definition in `namespace Statements` of `Midfall/Statements.lean` must have a line
   `example : Statements.X Midfall.gen := …` in `Midfall/Proofs/Headline.lean` (`headline()`, lines
   155-165; the regex is `^example : Statements\.(\S+) Midfall\.gen :=`). **A statement that is not
   about a generator cannot be put in `namespace Statements` of that file without changing the
   gate.** The security statements about `Reference.verify` therefore need their own statement file
   and their own pinned-headline file (and, to be gated, an extension of `headline()`).
8. The build's `#print axioms` reports must name only the three standard axioms, and
   `tools/AxiomWalk.lean` walks every declaration of the library (not only those listed in
   `Midfall/Proofs/Checks.lean`). `--recheck` sends every declaration to the kernel again.
9. No declaration may join the set that "no statement's proof, no example, no test program, no
   theorem printed by `Checks.lean`" reaches (`tools/Reach.lean` against `tools/unused.txt`, which
   may only shrink; PLAN §3 decision 121). **A lemma library that is not yet used by a headline
   fails this gate** unless each lemma is reached from a `#print axioms` line in `Checks.lean`, an
   `example`, or a test.

**How assumptions are stated.** Never as `axiom`. Always as a named `Prop`-valued structure or
definition that is a *hypothesis* of the theorems, placed under `Midfall/Spec/Assumptions/` or
`Midfall/Spec/`, e.g. `G1CodecLaws`, `Eip2537.Holds`, `HonestPrecompiles`, `Decodes`,
`RustConstants`, bundled in `Setting.Faithful`. SPEC §13.4 (line 2121-2122): "Each named assumption
says what in the real world it stands for, cites its source (for a precompile, the EIP and section),
and says what would break if it were false." PLAN §3 decision 23: "Relations between them become
named hypotheses only where a proof needs one." What can be decided from the input is *checked by
the generator*, not assumed (decision 37, the domain condition). And every bundle of assumptions
gets a satisfiability theorem (`exists_faithful`, `hypotheses_hold`; decision 101/105).
ADR 0005/`port-audit` note: the baseline's `Assumptions/CurvePairing.lean` "(five axioms, unused by
the port)" was deliberately left out (SPEC §15 line 2189).

**§13.2 Measure** (line 2053-2055): CI reports proof lines per emitted line, per block.

**§13.3 When a proof does not close** (lines 2057-2062), verbatim:
1. Classify: proof gap, wrong meaning, port error, generator bug, contract bug.
2. Build a falsifier: a Lean `example` with concrete values, or a call replayed in revm.
3. Log it in the bug register with the evidence and a severity.
4. Then decide: fix the Lean side, add an approved exclusion, or narrow the supported class.

Together with SPEC §1 goal 2 (line 18-21): "A statement is never weakened silently to make a proof
close." And PLAN §6 (lines 2137-2143), the three exit checks of every phase: **Documented**,
**Findings logged**, **No silent weakening** ("Any change to a statement went through your
approval").

### 2.2 The documentation standard (SPEC §13.4, lines 2064-2131)

"Documentation is part of the deliverable. An undocumented theorem is not finished, and a comment
that claims more than the statement proves is a defect of the same rank as a `sorry`."

* **Every file** opens with a module docstring `/-! … -/` with six headings:

  | Heading | Content |
  | --- | --- |
  | Purpose | What the file is for, and which layer of §3 it belongs to |
  | Main definitions | Each one in a line of plain words |
  | Main statements | Each theorem in plain words, without Lean notation |
  | Proof strategy | How the main proofs go: the induction, the invariant, the key lemmas |
  | Assumptions | What is assumed or trusted here, or "none" |
  | References | The SPEC section; the Rust file and lines, or the template, at the pin |

  In practice the files add a seventh heading, **`## Not covered`**, when relevant (e.g.
  `Spec/Setting.lean:34`, `Spec/Supported.lean:68`, `Proofs/Headline.lean:41`,
  `Proofs/Main.lean:49`), and write "None (definitions only)." / "Not applicable." where a heading
  is empty. Title line: `# Midfall.<Module.Path>: <one-line description>`.
* **Every declaration** has a docstring: definitions, structures and each field, inductive types
  and each constructor, theorems, non-trivial instances. "It says what the thing means, not what
  its type is." A definition ported from Rust cites the Rust path and lines and states any
  difference; a definition that implements a departure or touches a bug-register entry cites it.
* **Every theorem a reviewer audits** has, in this order: (1) the statement in plain words;
  (2) each hypothesis and why it is needed, with the counterexample without it when one is known;
  (3) what the theorem does not say; (4) where it is used. These are "the headline theorems, the
  soundness theorem of the check, every acceptance triple and meaning lemma of a builder, every
  theorem exported from a directory, and every named assumption". An auxiliary lemma has one or
  two lines: what it says and where it is used (PLAN §3 decision 9). In the tree the four parts are
  written as bullets `* Statement:`, `* Hypothesis …:`, `* Does not say:`, `* Used by:` (see
  `Verdict.lean:210-227`) or as paragraphs "In words: … Hypotheses: … What it does not say: …
  Instance: …" (`Statements.lean`).
* **Every proof longer than a few lines** opens with a strategy comment: the plan as numbered steps
  with matching step markers in the proof; the invariant in words for a loop; what is inducted on
  and what was generalised; the lemmas that carry the argument. "Comments explain why. They do not
  narrate what the next tactic does."
* **The statement file** is a reading guide: each headline's docstring "defines or links every
  symbol, lists what is assumed and what is excluded, says what a reviewer should check, and gives
  one worked instance." (`Statements.lean` has an `Instance:` paragraph on every statement, and a
  section "**What none of them says.**")
* **Each named assumption**: what it stands for in the real world, its source, what breaks if false.
* **Each directory** has a `README.md` with a map of its files and a reading order (present:
  `Midfall/Reference/README.md`, `Midfall/Spec/README.md`, `Midfall/Proofs/README.md`,
  `Midfall/Gen/README.md`, `Midfall/Ir/README.md`, `Midfall/Examples/README.md`, `test/*/README.md`
  for bench, nightfall, qvm, text. **Missing:** `test/conformance`, `test/corpus`,
  `test/accumulator`, `test/functions` have no README; the user's brief assumed they had.)
* Enforcement listed in §13.4: `linter.missingDocs` on with warnings failing CI; a script failing
  when a file lacks the module docstring or a heading; a statement's docstring updated in the same
  change; API docs built as HTML. **As found:** `lakefile.toml:7-9` sets only `pp.unicode.fun` and
  `autoImplicit = false`; I found no `linter.missingDocs` option in `lakefile.toml` or
  `tools/gates.py`. The gate checks that a `/-!` exists and that the names in the two "Main"
  sections exist; I did not find a check of all six headings. So the docstring-per-declaration rule
  is a convention enforced by review (and by the user's standing instruction: "Formal code is
  copiously documented … per SPEC §13.4"), not by the build.
* Style of prose observed everywhere: short declarative sentences, plain words, no Lean notation in
  the "in words" readings, explicit "What it does not say", dates on decisions, and the marks
  **Fact** / **Judgement** in planning documents (`docs/SKELETON.md:27-28`).

### 2.3 Testing before proving (SPEC §13.5, lines 2133-2146)

"A wrong meaning or a wrong signature should be found in seconds by a test, not after days in a
proof. Tests never stand in for a proof and no theorem cites one." The table lists block execution,
replay, replay with the curve, static footprint, mutation. "A failing test is handled like a proof
that does not close (§13.3): classify, then log."

For the security layer this means: before a PIOP lemma is proved for all fields, its statement is
*evaluated* on a toy instance (a `#guard` or `example … := by decide` at a small prime), including
a **mutation**: the same check on a wrong witness must fail. The existing tests all carry controls
(§3(d) below).

### 2.4 The decision log (PLAN §3, lines 77-1765; 165 entries)

Header (lines 79-81): "On 2026-12-21 you asked me to proceed on my own judgement, following what
the design sessions settled. Each decision I take that you did not is listed here, so you can
overturn it."

Format of an entry, as practised from about entry 100 on (e.g. 157, lines 1672-1687):

```
157. **<Title sentence in bold>** (<date>, my decision, for veto; <what it touches: "two new
    statements and two new trusted files" / "register, F14" / "SPEC.md §x">).
    - **Why:** …
    - **What:** …
    - **Rejected:** / **The alternative,** … (and why not)
    - **Consequence:** / **Cost:** …
    - **Not claimed:** …
```

Rules visible in the entries: numbered consecutively, never renumbered; who decided is said
("my decision, for veto" / "decided by the user: "<quote>"" / "approved by the user (date:
"<quote>")"); a decision that **changes an approved statement or a trusted definition says so in
bold** ("**This changes approved headline statements; it is open to veto like the others.**",
entry 43; "This changes a definition inside a statement you approved, so it is the entry to check
first", entry 11); later corrections refer back ("corrects decision 33", "reverses one point of
decision 111"). The user's standing instruction (memory): work proceeds autonomously, "decide from
the grilling vision, log each decision in PLAN §3 for veto".

### 2.5 The bug register (`docs/contract-improvements.md`, 2,147 lines)

Header rules (lines 7-32):
* "**The Rust generator is not changed by this work.** A bug is fixed in the Lean generator, or kept
  as a named exclusion, and recorded here for whoever maintains the Rust side."
* "An entry is "read in code" until its status says otherwise. *Reproduced* means that a run showed
  it; *proved* names the theorem."
* How an entry gets here: (1) something does not close or a pass reads something suspicious;
  (2) classify: verdict difference, generator bug, hardening, assurance gap, structure, hygiene;
  (3) attach a falsifier when one exists; (4) severity and status; (5) "**Every entry says how it
  was found** … in a "Found by" bullet: which activity turned it up, what gave it away, and how it
  was confirmed if it was. An entry without it is incomplete."
* Severity: **high** = a bad proof could be accepted; **medium** = honest proofs rejected, or a
  check that does not check what it claims; **low** = latent, unreachable with today's keys;
  **info** = design or documentation.

Layout: one table "Register" with columns `| ID | Title | Kind | Severity | Status |`, then one
`### <ID>. <Title>` section per entry, grouped by letter (A verdict differences, B same verdict but
worth making explicit, C hard to prove, D generator structure, F generator bugs and hazards,
E deployment hygiene; G, H, I exist too: reviews and gates). Bullets used in an entry:
**Found by:**, **Rust:**, **Contract:**, **Direction:**, **Proved:** / **Checked:** / **Seen:**,
**Who can reach it:**, **Effect:**, **Fixed by (date), in Lean only:**, **Not proved:**,
**Suggested change:** / **Better:**.

Entries the security layer must cite or will change the status of: **A1** (zero lookup
denominator; "Not proved: that the zero-safe verifier is sound as a proof system on such a call"),
**A2**, **A3**, **A5** (Rust verifier panics on honest proofs when a fixed column is opened at two
rotations or none), **B2** (point validation is indirect), **B5** (identity flag frees the
coordinate words), **B6** ("The verifier does not check the key representation or the decider"),
**D2** (G1 generator assumed), **D6** ("Nobody checks the setup's secret point": the secret of the
test setup is in `corpus/pin-outputs/*/params.json`; with a known secret proofs can be forged and
the theorems still hold), **F8** (fixed bases sorted by name string), **F12** (truncation is a
build switch), **F13** (dummy queries).

### 2.6 The trusted-definitions document (`docs/TRUSTED-DEFINITIONS.md`, 1,167 lines)

"*Generated by `tools/gates.py` from `tools/TrustedClosure.lean`; do not edit.*" It is the list of
every definition that the statements of `Midfall/Statements.lean` depend on, computed by walking
types and definition values from the statements (not proofs). Layout:

1. Preamble: what the list is and how to read a row.
2. `## Totals`: a table `| | modules | declarations | constants | lines | of them code |` (today:
   `Midfall` 50 modules, 598 declarations, 1,516 constants, 7,804 lines, 3,709 of code;
   `YulSemantics` 5 / 97 / 420 / 1,329 / 846), and the count of outside constants ("451 constants of
   other packages … (Init 345, Mathlib 100, ArkLib 3, CompPoly 3)", each hashed in
   `tools/trusted-definitions.txt`).
3. `## Coverage`: the modules reached only through `Supported` (not fingerprinted; an error there
   "cannot make a wrong contract").
4. `## The definitions, by module`: per module a line "`path`: N declarations, L lines, C of them
   code" and a table `| name | lines | where |` with a link `file:line`.

The hand-written trust list is elsewhere: PLAN §9 (§5 below), `docs/reviews.md` R4 §4 ("What is
trusted", seven numbered items and a "**Not claimed:**" paragraph), `docs/ARCHITECTURE.md` §8
(not read), SPEC §2.6 (the table of named assumptions `| Name | Used by | Content |`).

### 2.7 Outline of SPEC.md (3,264 lines) and PLAN.md (2,639 lines)

SPEC.md: status line and companions; then
`1 Goals` · `2 Statements` (`2.1 Objects`, `2.2 The contract's verdict`, `2.3 The Reference
verifier's verdict` with "Which Rust verifier this is", `2.4 Theorems`, `2.5 Exclusions` with "The
two directions" and "Why a prover cannot use the events", `2.6 Named assumptions`) · `3 Layers`
(`3.1 How the headline theorem is assembled`, `3.2 What is proved per piece of code`, `3.3 How
failure_monotone is proved`) · `4 The Yul layer` · `5 The code type, its meaning and its check`
(5.1-5.10) · `6 Block inventory` · `7 Quotient numerator` · `8 Multi-open` · `9 The generator` ·
`10 The algebra theorem` · `11 Coverage` · `12 Shell and deployment` · `13 Proof discipline`
(13.1 Rules, 13.2 Measure, 13.3 When a proof does not close, 13.4 Documentation, 13.5 Testing
before proving) · `14 Modules` · `15 What is reused from formal/baseline` · `16 Other projects:
contrast and what we take` (16.1-16.10) · `17 Open points` (numbered list, each closed in place
with a date) · `18 Prototype` (rounds, each "what was shown" with measurements).

A SPEC for the security layer that mirrors it would have: 1 Goals; 2 Statements (objects; the
relation; the abstract protocol; theorems, each with its Lean text and a "how to read each one"
list; bad events/exclusions with "why a prover cannot use them"; named assumptions as a table
`Name | Used by | Content`); 3 Layers (diagram + table `Layer | Objects | Proved how` + "how the
headline is assembled" as numbered steps); one section per argument; proof discipline (by
reference); modules; what is reused (ArkLib/VCVio/CompPoly, with "state found" and "decision"
columns, as §15); other projects: contrast; open points; prototype.

PLAN.md: `1 What is delivered` (a table `Result | Kind | Says`, kinds "proved, exact" / "proved,
with exclusions" / "tested in CI" / "maintained throughout") · `2 Fixed points` (pin, profile,
toolchain, branch, answers from the grillings with dates) · `3 Decisions taken without asking` ·
`4 Who does what` (table `Work | Model`: Fable 5.2 for statements/engine design/first lemma of
each kind/invariants/review; Opus 5.6 for reading Rust, inventories, ports, repeating an
established pattern, harnesses; "you" for approvals) · `5 Structure of the code and the proofs`
(5.1 Design rules, 5.2 File tree, 5.3 Import layers, 5.4 What the generator calls, 5.5 What proves
what, 5.6 Constructs, 5.7 Standard techniques one per need, 5.8 What changing one thing costs,
5.9 Size budget) · `6 Phases` · `7 Order and parallelism` (7.1 Review points and early trials, 7.2
The skeleton pass) · `8 Risks` (table `Risk | Sign | Response`) · `9 What stays trusted at the
end`.

### 2.8 How a phase is described (PLAN §6)

Preamble (lines 2135-2143): "Sizes are my judgement (S, M, L, XL) and are replaced by measurements
after milestone M1. Every phase has three exit checks that are not repeated below: **Documented**
…, **Findings logged** …, **No silent weakening** …".

Each phase is `### Phase N. <Name>` followed by bullets, in this vocabulary:
* **Goal:** (one sentence; Phase 0 has it explicitly);
* **Deliverables:** (a list of artefacts: files, theorems, tests, documents);
* **Exit:** (a test that can be observed: "builds with no `sorry` and no extra axioms; … reviewed
  critically (are the statements the intended ones, are they non-vacuous, do the comments match
  what is proved); a written list of what was awkward"; "conformance passes on the whole corpus;
  review table complete"; "headline theorem closed; every further disagreement found is either a
  new named exclusion you approved or a note in `contract-improvements.md`");
* **Depends on:** Phase k. / **Can start** as soon as …;
* **Size:** S | M | L | XL;
* later amended in place with dated **Status (date):** / **Done (date):** / **Blocked here:** /
  **Found so far:** paragraphs.
Inputs are not a separate bullet; they appear under "Depends on" and in the deliverables.

Milestones (M1 vertical slice, M2, M3) carry numeric pass criteria set before they start, and
trials "end at a theorem, not a sketch: no `sorry`, only the standard axioms, no hypothesis that
hides the difficulty"; "If a trial fails (it needs a changed statement or a new assumption, or
costs more than twice its estimate, which is written down before it starts), it stops, and the
design is revised before anything is built on it" (§7.1, lines 2584-2589). Review points R1-R4:
"**Only R4 stops the work**"; R4 = "The statement file, the exclusions and the list of trusted
assumptions are final, before the headline proofs are assembled".

### 2.9 The precedent for "docs + compiled skeleton" (PLAN §3 decision 64, §7.2;
`docs/SKELETON.md`)

Decision 64 (lines 668-672): "The pass writes the missing definitions and every intermediate
theorem in Lean, with the proofs left as `sorry`, and derives the headline theorems from them. **It
lives outside the main library, which stays free of `sorry`.** Its design is `docs/SKELETON.md`".
§7.2: "**Done when** the headline statements are derived in Lean from the skeleton's intermediate
statements, every remaining `sorry` is one named task with its files and dependencies … **What it
does not show:** that each task is provable. The trials of §7.1 test that."

`docs/SKELETON.md` (1,054 lines) marks every item **[elaborated]** (Lean accepted it, "in a copy of
the tree that is not kept, in the folder `Skeleton/` (six files)"; "Derived" = proof complete with
no `sorry` of its own) or **[sketch]** (written in the document only), and every claim **Fact**
(read in a file or measured by a command given there) or **Judgement** ("my conclusion; it can be
wrong and is the first thing a reviewer should attack"). §1.2 of it gives the exact commands that
compiled the skeleton (`lake env lean Skeleton/Main.lean`, one file at a time, outside the
library's targets).

**So the rule for this session's deliverable is fixed by precedent:** the compiled skeleton goes in
a folder outside `Midfall/` (e.g. `formal/Skeleton/Security/`), compiled with `lake env lean`
against the built library, with `sorry` allowed only there; each `sorry` is one named task; the
headline corollaries are *derived* from the intermediate statements with no `sorry` of their own.
It must not be added to `lakefile.toml` (a trusted file) nor imported by `Midfall.lean`.
User decision 7 of this task ("no theorem with `sorry` in its proof closure may be used") is about
*library* theorems (ArkLib/VCVio): every imported theorem the plan relies on must be checked with
`#print axioms` for `sorryAx`.

---

## 3. Non-vacuity assets

Summary first. **Fact:** nowhere in the tree is there a kernel-checked instance of
`Reference.verify … = .ok ()`. Accepted runs of the whole verifier exist only as *compiled test
runs* on BLS12-381 with a pairing written in Lean and group laws left out by `unsafe` code
(`test/accumulator/`). The library's own toy fixtures (`Fr 17`, `Fr 1009`, a `Nat` codec) run
single functions, never `prepare` plus the pairing check. The proved satisfiability theorem
(`hypotheses_hold`) exhibits a call with **empty calldata** and says so. So the new layer must
bring its own accepted instance; §3(a) says what it can be built from.

### 3(a) A computable toy setting

**What exists.**

| Asset | Where | What it is | Limits |
| --- | --- | --- | --- |
| `Toy`, `toyE`, `instance : AdmissiblePairing Toy Toy Toy`, `toyCodec`, `toyEnv` | `test/corpus/ToyPairing.lean:38-84` (namespace `Midfall.Corpus`, library `CorpusTest`) | `Toy := Multiplicative (ZMod r)`; a point is its discrete logarithm; pairing = product of logarithms; generators = logarithm 1; codec = the logarithm in 48 / 128 big-endian bytes; `toyEnv : VerifierEnv r Toy Toy Toy` with `frFc`, `frDelta`, `dummyQueries := false`. **All instance fields are proved** (`PrimeOrderWith Toy r`, `Module`, bilinearity, non-degeneracy): no `unsafe`, no `sorry`. | In the *test* tree, not in `Midfall/`. Fixed at `p = r` (255-bit), so kernel `decide` on it is expensive. Whether `toyCodec` satisfies `G1CodecLaws` is stated nowhere (**not verified by me**; its `toEip` is the logarithm in 128 bytes, not `16 zero ‖ x ‖ 16 zero ‖ y`, so I expect it does not). |
| `runChecks`, `disagreeChecks`, `zeroCheck`, `mergeChecks` | `test/corpus/ScheduleMain.lean:113-228` | Run **`prepareMsgs (Gₜ := Toy) toyEnv keccak256 F vk inst ms`** and `readMsgs` on every recorded key, on *pseudo-random* messages of the scheduled kinds (`randomMsgs`), with the key's commitments replaced by hashes (`toyKey`). Check "the run succeeds", the three schedule facts, and two rejections. | It runs `prepare`, **not the final pairing check**: nothing is accepted. It is a compiled program (`midfall-schedule`), not a `#guard`. |
| `natG1Codec`, `traceCs`, `traceVk`, `traceProof`, `peCs`, `peVk`, `cqCs`, `cqVk`, `raCs`, `raVk`, … | `Midfall/Reference/Exec/Verifier.lean:402-631`, `:1124-1448` | Fixtures at **`Fr 17`** with `G₁ := Nat` (a codec, **not a group**). | `Nat` has no `Group`/`AdmissiblePairing` instance, so `verify` cannot even be stated on them. |
| `Pt := Multiplicative (ZMod 17)`, `codec`, `count : Hash` | `Midfall/Examples/TranscriptWalk.lean:40-53` | A toy group at `p = 17` and **a toy hash** (`fun b => BitVec.ofNat 256 b.size`), in the library; used to `#guard` the typed transcript walk. | Codec does not decode (`ofCompressed? := fun _ => none`); no pairing instance. |
| `Witness.logPairing`, `Witness.Killed`, `Witness.curveCodec` | `Midfall/Proofs/Witness/{Group,Bytes,Main}.lean` | The only `AdmissiblePairing` construction **inside `Midfall/`**: real BLS12-381 points, pairing from discrete logarithms. | `noncomputable` (discrete log, `Function.partialInv`): cannot be evaluated. |
| `Pt1`, `Pt2`, `PtT`, `curves`, `ate` | `test/accumulator/{Curves,AtePairing}.lean` | Real curve and ate pairing, executable. | Laws are `lcProof` in `unsafe` instances; `curves` is `@[implemented_by curvesImpl] opaque`. "For Lean `curves I` is an unknown setting" (`Curves.lean:22-27`). Usable for runs only, never for a theorem. `unsafe`, `opaque`, `implemented_by` are forbidden words in `Midfall/`. |

**Known-answer `#guard`s in `Midfall/Reference/Exec/*.lean`.** There are 300 `#guard` lines in
`Midfall/` (counted with `grep -rh '^ *#guard'`); in the port: `Verifier.lean` 22, `Kzg/Utils.lean`
9, `Accumulator.lean` 9, `Kzg/MultiOpen.lean` 8, `Permutation.lean` 7, `Logup.lean` 6,
`Circuit.lean` 6, `Trash.lean` 4, `TranscriptLog.lean` 4, `Arith.lean` 4, `Domain.lean` 3,
`VerifyingKey.lean` 2, `Linearization.lean` 2, `Transcript.lean` 1, and `Reference/ZeroSafe.lean`
7. What they run (names as in the files):

* `Verifier.lean:531,576-577,625-631,1435-1448`: `partiallyEvaluate_kats_ok`,
  `phaseInterleave_kats_ok`, `multiProofPartiallyEvaluate_kats_ok`,
  `committedInstancesOff_kats_ok`, `parseTrace_kats_ok`, `parseTrace_short_kats_ok`,
  `parseTrace_shape_kats_ok`, `r14Insert/Panic/Wrap_kats_ok`, `listInsertAt_kats_ok`,
  `i32Abs_kats_ok`, `collectQueries*_kats_ok` (4), `raChallenges/Window/InstanceEval/EmptyWindow
  _kats_ok`, `lagrangeTriple_kats_ok`. These run `parseTrace`, `partiallyEvaluateIdentities`,
  `collectQueries`, `readAlgebra`, `lagrangeTriple`: **stages, not the verifier.**
* `Logup.lean:455-460` (`readKats_ok`, `queriesKats_ok`, `expressionsKats_ok`,
  `expressionsPanic_kats_ok`, `virtualSelector_kats_ok`, `zipTruncation_kats_ok`),
  `Permutation.lean:638-644` (`readProductCommitments_kats_ok`, `committedEvaluate_kats_ok`,
  `queries_kats_ok`, `asI32_kats_ok`, `commonQueries_kats_ok`, `expressions_kats_ok`,
  `expressionsLazy_kats_ok`), `Trash.lean:270-273`, `Linearization.lean:183-184`,
  `Kzg/MultiOpen.lean:456,544-550` (`moFEvalOne/Two/Reverse/Panic_ok`, `moVCalcTrunc_ok`,
  `moTruncatedPowers_ok`: "the part visible without a curve", `MultiOpen.lean:405-409`),
  `Kzg/Utils.lean:431-439`, `Accumulator.lean:1062-1069,1620` (limb and layout codecs).
* **None runs `Verifier.prepare`, `verifyNative`, `verifyMsgs` or `Reference.verify`.** (Checked
  by `grep` for these names against `kat|guard|example|decide` in `Midfall/Examples` and
  `Midfall/Reference/Exec`: no hit.) `MultiOpen.lean:405-407` says why: the squeeze order "is not
  checked here", because an end-to-end check needs a curve "and this file has none".

**What would have to be added** (Judgement; none of it was compiled by me, since I may not build).

1. *A library-grade toy pairing, generic in the prime.* Move the content of
   `test/corpus/ToyPairing.lean` into the security layer as
   `ToyGroup p := Multiplicative (ZMod p)` with `instance [Fact p.Prime] : AdmissiblePairing
   (ToyGroup p) (ToyGroup p) (ToyGroup p)`; the proofs in `ToyPairing.lean:41-65` use `p = r` only
   through `Nat.card_zmod` and `one_ne_zero`. About 60 lines. `Reference.verify` is generic in `p`
   (binder `{p : ℕ} [Fact (Nat.Prime p)]`), so it can then be stated at a small prime. For a
   domain of size `2^k` and its extended domain the field needs 2-adicity at least `extendedK`:
   `p = 17` gives 4, `p = 97` gives 5, `p = 193` gives 6, `p = 257` gives 8, `p = 65537` gives 16.
   The existing fixtures use `EvaluationDomain.new fc17 3 2` (`n = 4`) and `Fr 1009`
   (2-adicity 4).
2. *The SRS inside the toy.* `ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd τ)` for a chosen `τ`:
   in the toy the trapdoor is visible by construction, a commitment to `f` is the scalar `f(τ)`,
   and `DualMSM.check` (`Exec/Kzg/Msm.lean:269-279`: `e(left, sG2) + e(right, nG2) = 0`) is one
   equation in `ZMod p`.
3. *A toy hash.* `H` is a parameter (`Halo2.Hash`, `Exec/Native.lean:110`). With `keccak256` an
   evaluation is compiled-only in practice; with a toy hash like `TranscriptWalk.count` a kernel
   evaluation becomes thinkable.
4. *An accepted transcript.* Two different things, both useful, and they must not be confused:
   * **(i) A trapdoor forgery (cheap, about 30 lines; shows that the premise is satisfiable and
     that the AGM / unknown-`τ` hypothesis is necessary).** In `multiPrepare` the opening proof
     `pi` is the last message read, after `x4` (`Exec/Kzg/MultiOpen.lean:349-379`: left side
     `[π]`, right side `finalCom + x3·π − v·G`), and `prepareMsgs` succeeds on arbitrary messages
     of the scheduled kinds (that is what `ScheduleMain.runChecks` "the run succeeds" tests on
     all recorded keys). So in the toy, for any messages, `π := (C − v) / (τ − x3)` makes
     `verify` return `.ok ()`. This is finding D6 ("with a setup whose secret is known anyone can
     forge proofs, and the Rust verifier accepts them too") as a Lean computation. It gives
     `∃ π, verify toyEnv H F params vk inst π = .ok ()` **for a statement with no witness**, hence
     a machine-checked counterexample to soundness without the hypothesis: the §13.4
     "counterexample without it". I derived this by reading the two files; **I did not run it.**
   * **(ii) An honest toy transcript (needed for the non-vacuity of the *conclusion* and of
     verifier-side completeness).** One fixed tiny circuit (one advice column, one gate; later one
     each with a permutation, a lookup, a trash argument, a challenge) with explicit polynomials
     over `ZMod p`, committed as `f(τ)`. There is no prover in Lean (decision 3 keeps it out), so
     this is a *hand-built witness family* for one circuit, not a prover port: the advice
     polynomial, the quotient limbs by one polynomial division, the opening quotients. Size
     (Judgement): 200 to 400 lines for the gate-only circuit; each further argument (permutation
     product, LogUp helper, multiplicity and accumulator, trash) adds its own polynomials. The
     all-zero witness on a circuit whose gates vanish at zero keeps most of them constant.
5. *How it is checked.* House options, in order of strength:
   * `#guard verify … == .ok ()` in the file (compiled evaluation at build; the practice of every
     KAT in the port). Gives no theorem.
   * `example : verify … = .ok () := by decide +kernel` (a kernel-checked instance; the practice
     of `Midfall/Examples`, "the check is decided by `decide +kernel`", and of
     `Witness.generator_computed`). **Not verified** that the kernel can reduce the whole
     `verify` (it runs `StateT`/`Except` over arrays, `batchInvert`, and the hash); this is the
     first prototype to run. A toy hash and `p ≤ 257` are the levers.
   * The principled route, independent of evaluation: prove *verifier-side completeness* in
     general ("if the messages are the commitments and evaluations of polynomials that satisfy the
     identities, `verify` accepts") and instantiate it with the family of (ii). The accepted
     instance is then a corollary, and the `#guard` is its test before the proof (§13.5).

### 3(b) Conformance bundles and the recorded corpus

**What is recorded** (`formal/corpus/`, `README.md` "Layout"):

| Folder | Content | Runs the whole port? |
| --- | --- | --- |
| `conformance/poseidon` (F0, Filecoin SRS, trapdoor unknown), `conformance/poseidon-testsrs` (F1, `unsafe_setup(6, seed 0x5eed)`, trapdoor exported), `conformance/ivc` (generator inputs and outputs only, **no proof**) | `vk.json`, `cs.json`, `params.json`, `instances.json`, `proof.bin`, `trace.json`, (F1: `calldata.bin`, `evm.json`, `mutations.json`, `manifest.sha256`) | **No.** `midfall-conformance` replays the transcript: 327 compared values per bundle. `corpus/conformance/README.md`: "It does not run the Lean port's `prepare` or `verify`". The point codec there (`test/conformance/Conformance/Bls12_381.lean`) is "real base-field arithmetic … NOT a group". |
| `pin-outputs/` (34 directories, 25 with their own `vk.json`) | Per circuit: the Rust generator's two `.sol`, `vk.json`, `cs.json`, `params.json` (**with `trapdoor_s_be_hex`**, "PUBLIC test SRS; no soundness"), `generator_config.json`, `proof_evaluation_counts.json`, quotient program files | Inputs only |
| `plain-proofs/` | 698 calls for 18 keys without accumulator: "one valid proof, and copies of it with one place changed", with Rust's verdicts | **Yes** (`midfall-accumulator-proofs`) |
| `accumulator-proofs/` | 120 calls for 3 keys with an accumulator, 15 accepted (2 + 6 + 7) | **Yes** |
| `generated/` | 53 kept keys (of 370 generated), `calls/` for 50, Rust's verdicts | **Yes**, "run by hand" (6.7 h for 170 keys) |
| `function-runs/` | 200 runs of each of 19 single Rust functions on random inputs, and 76 planted errors | single functions |
| `nightfall-key/` | how to rebuild the deployed key; Nightfall's four proofs (78 calls) are **not stored** | yes, when the key is present |
| `native-verify/` | a Rust program settling finding A5 | Rust only |

**Parameters of the circuits in `pin-outputs`** (computed by me from each `vk.json`, `cs.json`,
`generator_config.json`; every key has `num_instance_columns = 2`, one committed instance column,
`truncated_challenges = true` except `poseidon--no-truncated-challenges`):

| Circuit | k | advice | fixed | public inputs | gates (polys) | lookups | trash | perm. columns | challenges | advice phases | cs degree | blinding | accumulator |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| bitcoin-signature | 15 | 9 | 42 | 37 | 22 (39) | 3 | 0 | 12 | 0 | 1 | 5 | 9 | none |
| ecc-ops | 11 | 9 | 22 | 2 | 8 (18) | 1 | 1 | 10 | 0 | 1 | 5 | 8 | none |
| ethereum-signature (Rust panics, A5) | 15 | 10 | 38 | 37 | 18 (29) | 6 | 0 | 13 | 0 | 1 | 5 | 13 | none |
| hybrid-mt | 13 | 8 | 34 | 1 | 16 (28) | 2 | 1 | 9 | 0 | 1 | 5 | 9 | none |
| ivc-decider | 20 | 15 | 27 | 16 | 11 (29) | 2 | 1 | 18 | 0 | 1 | 5 | 9 | PointAndScalar (text only; no proof recorded) |
| membership | 14 | 8 | 19 | 2 | 5 (11) | 1 | 1 | 8 | 0 | 1 | 5 | 8 | none |
| native-gadget | 11 | 5 | 17 | 1 | 3 (5) | 1 | 0 | 8 | 0 | 1 | 5 | 7 | none |
| poseidon (and its variants) | 6 | 8 | 19 | 1 | 5 (11) | 1 | 1 | 8 | 0 | 1 | 5 | 8 | none |
| public-words-8--acc-point-pair | 6 | 1 | 1 | 8 | 1 (1) | 0 | 0 | 0 | 0 | 1 | 3 | 6 | PointPair |
| public-words-12--acc-point-and-scalar | 6 | 1 | 1 | 12 | 1 (1) | 0 | 0 | 0 | 0 | 1 | 3 | 6 | PointAndScalar |
| public-words--acc-point-and-scalar-fixed-tail | 6 | 1 | 1 | 14 | 1 (1) | 0 | 0 | 0 | 0 | 1 | 3 | 6 | PointAndScalar + fixed tail |
| public-words-12--acc-none | 6 | 1 | 1 | 12 | 1 (1) | 0 | 0 | 0 | 0 | 1 | 3 | 6 | none |
| rsa-signature | 12 | 5 | 17 | 22 | 3 (5) | 1 | 0 | 8 | 0 | 1 | 5 | 7 | none |
| schnorr-sig | 11 | 9 | 22 | 3 | 8 (18) | 1 | 1 | 10 | 0 | 1 | 5 | 8 | none |
| sha-preimage | 13 | 8 | 32 | 32 | 14 (22) | 2 | 0 | 9 | 0 | 1 | 5 | 8 | none |
| shape-1-simple-selector-current-row-fixed-scale | 5 | 3 | 2 | 1 | 1 (1) | 0 | 0 | 0 | 0 | 1 | 3 | 6 | none |
| shape-2-next-rotation-permutation | 5 | 3 | 1 | 1 | 1 (2) | 0 | 0 | 3 | 0 | 1 | 3 | 6 | none |
| shape-3-second-phase-lookup | 5 | 4 | 3 | 1 | 1 (2) | 1 | 0 | 0 | 0 | 2 | 5 | 7 | none |
| shape-4-trash-additive-selector-with-lookup | 5 | 3 | 3 | 1 | 1 (0) | 1 | 1 | 0 | 0 | 1 | 5 | 8 | none |
| shape-5-complex-selector-second-phase-permutation | 5 | 4 | 2 | 1 | 1 (2) | 0 | 0 | 3 | 0 | 2 | 3 | 6 | none |
| shape-6-additive-selector-phase2-permutation | 5 | 4 | 1 | 1 | 1 (0) | 0 | 1 | 3 | 0 | 2 | 3 | 7 | none |
| shape-7-full-mixed-lookup-permutation-shape | 5 | 4 | 3 | 1 | 1 (3) | 1 | 0 | 3 | 0 | 2 | 5 | 7 | none |

What exercises what:

* **Lookups (LogUp):** every real circuit, and shape-3, shape-4, shape-7.
* **Trash:** ecc-ops, hybrid-mt, ivc-decider, membership, poseidon, schnorr-sig, shape-4, shape-6.
* **Permutation:** every real circuit, shape-2, shape-5, shape-6, shape-7.
* **Several advice phases:** shape-3, shape-5, shape-6, shape-7 (two phases).
* **Transcript challenges read by gates (`num_challenges > 0`): NONE of the pinned circuits.**
  Every `vk.json` in `pin-outputs` has `num_challenges = 0`. They exist only in
  `corpus/generated/keys`: 15 of the 53 kept keys have 1 to 4 challenges (for example
  `gen-006-k5-d5-ph3-g3-l3-t2-p1`: 4 challenges with `challenge_phase = [0,0,1,1]`, three advice
  phases, 3 lookups, 2 trash arguments, 1 permutation column; `gen-064-…`: 3 challenges;
  `gen-067`, `gen-087`, `gen-097`, `gen-276`: 2). So decision 5 of this task (the general,
  multi-phase relation) has test data **only** in the generated corpus, whose calls are "run by
  hand" and not by `tools/gates.py`.
* **Accumulators:** the three `public-words…acc…` keys (a circuit with one advice column, one
  gate, no lookup or permutation: "the circuit takes any public inputs. So the accumulator alone
  decides", `corpus/accumulator-proofs/README.md`). The `ivc-decider` keys carry an accumulator
  *configuration* but no recorded proof; `ivc-decider--acc-point-pair` "is a text sample, not a
  usable verifier" (`MANIFEST.md`). Nightfall's real IVC proofs (78 calls, block sizes 8 and 64)
  are outside the repository. No key in `corpus/generated` has an accumulator (all 53: `none`).
  **So no recorded proof combines an accumulator with lookups, permutation or trash, and none is
  the output of an aggregation circuit.** For the IVC recursion theorem there is no test data in
  the repository at all.
* **Untruncated challenges:** `poseidon--no-truncated-challenges` only (34 calls, 1 accepted).

**Which proofs are accepted.** `plain-proofs`: one valid proof per key, 17 keys accepted by Rust
and the port (the eighteenth, `ethereum-signature`, panics: "no call is accepted");
`accumulator-proofs`: 2 of 33, 6 of 40, 7 of 47; `generated`: the valid proof on 360 of 370 keys
(on 9 the Rust verifier panics, A5). All with the **public test SRS** ("whoever has this file can
forge proofs for it").

**How the runner executes Reference on BLS12-381** (`test/accumulator/ProofsMain.lean`):
`curves I : Setting` (real points, ate pairing, `codec` with the subgroup check, laws left out);
`carried` (`:79-90`) turns the calldata back into a native proof by the schedule; `port`
(`:120-128`) calls `verify (Gₜ := S.Gₜ) S.E keccak256 F S.params S.vk c.2 c.1`, `accumulatorSays`
(= `readAcc` then `KzgAcc.check`), the instance count and `repack … = some cd`; `port_sound`
(**a theorem in the test tree**, `:134-154`) proves that a "yes" of the program is
`S.RustAccepts keccak256 I cd`; the two generated contracts are run through `Meaning.run` with
precompiles computing the real pairing; everything is compared with Rust's three recorded
answers. The runner fails if no call is accepted (`:312-313`).

**How long.** Recorded figures: "`midfall-accumulator-proofs` took 21 to 495 s per key (median
113 s) … On a quiet machine a key of 40 calls took about 100 s" (`corpus/generated/README.md`);
"takes seconds, most of them in the curve's arithmetic" (SPEC §17 item 7). **Measured by me** on
2026-12-24 with the binary already built in `.lake/build/bin` (no build was run; the program only
reads and prints): `shape-1-simple-selector-current-row-fixed-scale`, 15 calls, each on the port
and on two contracts: 30.0 s of processor time, 21.9 s elapsed with `LEAN_NUM_THREADS=2`, other
agents running; output "ok: 15 calls: the port, both contracts and Rust differ on 0; 1 are
accepted". That is about 2 s per call for three verifications, so **of the order of one second
per `Reference.verify` on BLS12-381 in compiled Lean**. A kernel evaluation of the same run is
out of reach (PLAN §9 last bullet, SPEC §5.10).

**What this gives the security layer.** (1) A *test-before-proof* oracle for every executable
definition of the new layer: the relation checker, the abstract verifier, an extractor-side
evaluator can be run on the recorded keys and proofs in the `curves` setting (in the test tree).
(2) **A hazard to state in the plan:** with `params.json` the trapdoor is known, so the recorded
accepted proofs are no evidence about soundness, and the forgery of §3(a)(i) can be replayed on
the real curve: a mutation test "a forged proof for a false statement is accepted by
`Reference.verify` under the test SRS" documents that the theorem's SRS hypothesis is necessary.
(3) No statement may cite a run (§13.5).

### 3(c) `Witness.exists_faithful` and `hypotheses_hold`

`Midfall/Proofs/Witness/Main.lean:288-297`:

```lean
theorem exists_faithful (I : GenInput) (hI : RealPoints I) :
    ∃ (G₁ G₂ Gₜ : Type) (_ : Group G₁) (_ : Group G₂) (_ : Group Gₜ)
      (_ : PrimeOrderWith G₁ r) (_ : PrimeOrderWith G₂ r) (_ : PrimeOrderWith Gₜ r)
      (_ : Module (ZMod r) (Additive G₁)) (_ : Module (ZMod r) (Additive G₂))
      (_ : Module (ZMod r) (Additive Gₜ)) (_ : AdmissiblePairing G₁ G₂ Gₜ)
      (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
      (params : ParamsVerifierKZG G₁ G₂) (product : PairingProduct) (P : Precompiles),
      E.dummyQueries = false ∧ RustConstants E ∧ Decodes E c₂ I vk params ∧ G1CodecLaws E.g1 ∧
        HonestPrecompiles P product ∧ Eip2537.Holds E.g1 c₂ product
```

`Midfall/Proofs/Witness/Headline.lean:50-63`:

```lean
theorem hypotheses_hold (H : Halo2.Hash) (I : GenInput) (hI : Supported I) (hP : RealPoints I) :
    ∃ (G₁ G₂ Gₜ : Type) … (_ : AdmissiblePairing G₁ G₂ Gₜ)
      (E : VerifierEnv r G₁ G₂ Gₜ) (c₂ : G2Enc G₂) (vk : VerifyingKey (Fr r) G₁)
      (params : ParamsVerifierKZG G₁ G₂) (product : PairingProduct) (P : Precompiles)
      (A : Artifacts) (fmp : U256) (W : ExecEnv) (call : Call),
      Midfall.gen H I = .ok A ∧ Linked A W ∧ E.dummyQueries = false ∧ RustConstants E ∧
        Decodes E c₂ I vk params ∧ G1CodecLaws E.g1 ∧ HonestPrecompiles P product ∧
        Eip2537.Holds E.g1 c₂ product ∧
        ¬ Reference.Excluded E H (Features.of I.render) params vk I.ni I.config.accumulator
            call.calldata ∧
        (I.render.layout = .raised → fmp.toNat ≤ I.layoutBase)
```

(The `…` stands for the same nine instance binders as above; `Midfall/Proofs/Headline.lean` pins
the full type.)

**What they establish.** For every input whose points are real points (`RealPoints`,
`Witness/Main.lean:55-63`: fixed and permutation commitments are in the subgroup, `g2` valid and
not infinity, `sG2` a multiple of `g2`), the hypotheses of `Setting.Faithful`, and with `Supported`
all hypotheses of `CertifiedGenerator`, **hold together in one model**: BLS12-381's actual points
(mathlib's `WeierstrassCurve`, the subgroup `Killed r`, proved to have exactly `r` elements), a
pairing built from discrete logarithms, a codec that is lossless on those points, the byte model
as precompiles. Lean's three axioms only (`Proofs/Checks.lean:668-669`).

**What they do not establish** (their own words, SPEC §2.6 and decision 105): "It exhibits no
accepted call" (the witness call has empty calldata; an accepted one "needs a valid proof"); the
pairing "is not the ate pairing"; nothing about the real chain. And, for the new layer:
**`RealPoints` says "`sG2` is a multiple of `g2`", and the model's pairing is built from discrete
logarithms.** The existing satisfiability proof is a model in which the trapdoor exists as a
definable scalar; it cannot serve as a model of an "unknown trapdoor". No `Prop` on a fixed
`params` can say "nobody knows `τ`" (in fixed groups the discrete logarithm exists), which is why
the security statement must quantify over an SRS *distribution* and an *adversary* (the
ArkLib/VCVio style), or carry the adversary's algebraic representations as data, and not over a
fixed `Setting` alone. (Judgement.)

### 3(d) The existing practices against vacuity

1. **A satisfiability theorem for every bundle of hypotheses.** `exists_faithful`,
   `hypotheses_hold` (decision 105: "if two assumptions contradicted each other, the theorem would
   be true and say nothing. It has happened with an earlier text of one clause
   (`holdsOld_unsatisfiable`)"). The old unsatisfiable clause is **kept in the trusted file with
   its refutation**: `Eip2537.HoldsOld`, `holdsOld_unsatisfiable`, `not_exists_holdsOld`
   (`Midfall/Spec/Assumptions/Eip2537.lean:1045-1060`).
2. **A coverage theorem for every "for every output of `gen`" statement.** `Statements.Coverage`
   (`Statements.lean:609-610`): for every supported input `gen` returns a contract;
   `Statements.lean:79` says of the later statements that they "say that these four are not
   empty". The class is then *computed* on the corpus (`midfall-corpus --supported`: 23 of 25
   inside, with the reason for each one outside).
3. **Both halves of a Hoare-style statement.** `docs/WP.md`: "`wp_sound` alone is satisfied by a
   program that has no run at all", hence `Triple` = all runs + existence of a run.
4. **Sanity theorems on each exclusion event, in the direction that matters.**
   `not_accepts_of_A1` (`Proofs/Algebra/Schedule/Replay.lean:164`), `not_accepts_of_A3` (`:185`),
   `accepts_of_evalChallengeInDomain` (`Spec/Exclusions.lean:881`), `verify_of_lookupPanic`
   (`:891`), `accPairingCancels_none` (`:828`), `batched_cancels_both_fail` (`:514`: the event A3
   *does* happen for a suitable `α`), `not_accepts_of_accPairingCancels` (`:1267`),
   `not_accepts_of_lookupZeroDenominator` (`:1305`). R4 §2: "Lean proves that these are the right
   events".
5. **Refutation theorems: "the hypothesis is needed".** `compilable_not_enough`
   (`Proofs/Coverage/Sections/QuotientPlan/Condition.lean:125`), `not_schedWire_mergeCodec`
   (`Proofs/Algebra/Schedule/Codec.lean:146`; the test `mergeChecks` then checks that "the
   hypotheses of `not_schedWire_mergeCodec` hold for this list, so that theorem is not empty"),
   `fold_lemma_refutesNonRoundtrip` (`Reference/Exec/TranscriptLog.lean:1920`),
   `scatterIndexed_hole_is_default` (`Reference/Exec/Verifier.lean:140`),
   `Midfall/Examples/HeadShape.lean` ("three first blocks the check accepts … for which a lowering
   theorem would be false").
6. **Definitions are evaluated.** 300 `#guard`s; `Examples/TranscriptWalk.lean:8-10`: "A definition
   that always returned `none` would make the theorems about it true and useless."
7. **One worked instance per headline** in the statement file (`Instance:` paragraphs), and a
   "What none of them says" section.
8. **Tests that cannot pass emptily.** Conformance: "0 only when every comparison agreed and at
   least one comparison was made … a zero count is itself a failure"
   (`test/conformance/ConformanceMain.lean:18-22`); `ProofsMain.lean:312`: "a file without an
   accepted call would test little"; planted errors (`corpus/function-runs/wrong.txt`, 76 lines
   that the comparison must reject; `spillcheck` "with two planted errors as control"); the
   `spillcheck` finding of R4 §7 (it "said "no interference" for a contract whose runs had all
   stopped at the first test. It now says "not checked" unless a run ends in `return true`").
9. **The unused-declaration gate** (`tools/Reach.lean`): a lemma that no headline, example or test
   reaches is reported.
10. **Counts are separated from odds.** `Proofs/Rarity.lean` proves `a2_count` (`:108`),
    `a1_beta_count` (`:121`), `a1_x_count` (`:137`), `a3_atMostOne` (`:183`) and says in its
    header "**Step 2 is not proved**: it needs a model of the hash as a random function, and none
    of the statements of the project has one." Its "Not covered" list names, for A1, exactly the
    gap the security layer closes ("That binding is a cryptographic assumption and is not proved
    here"). These four lemmas are reusable as the counting step of the new error bound.
11. **An audit pass whose brief is vacuity.** R4 §7, first audit: "It looked for hypotheses that
    contradict each other, outputs that no statement ties down"; Phase 0's exit: "reviewed
    critically (are the statements the intended ones, are they non-vacuous, do the comments match
    what is proved)".

**A non-vacuity checklist for each new statement, in the house's terms** (Judgement, derived from
the eleven practices):

| Question | Asset to produce |
| --- | --- |
| Are the hypotheses jointly satisfiable? | `Security.Witness.hypotheses_hold`: a toy model (`ToyGroup p`, a circuit, a key with `KeyOf C vk`, an SRS with its predicate) in which every hypothesis holds |
| Is the premise `verify … = .ok ()` reachable **with** a non-trivial conclusion? | the honest toy transcript of §3(a)(ii): accepted, and the extracted witness satisfies a relation that is *not* satisfied by every assignment (exhibit one assignment that violates it) |
| Is each hypothesis needed? | the trapdoor forgery of §3(a)(i) (known `τ`, no algebraic representation); a key with `¬ KeyOf` on which a false statement is accepted; a hash chosen after the proof (the ROM hypothesis); `x` in the domain (A2) |
| Is the relation neither always true nor always false? | two `example`s per relation: a satisfying and a violating assignment, by `decide` |
| Is the error bound meaningful? | the bound evaluated at Nightfall's parameters (`n = 2^21`, as `Rarity.lean` does in prose) and shown below 1; and a remark that at the toy prime it exceeds 1, so the toy shows satisfiability and nothing about security |
| Can the extractor cheat? | its inputs are in its type (the algebraic representations and the oracle log, not the witness); a remark on what the theorem says when the relation is unsatisfiable (then: no adversary succeeds except with the error) |
| Does every definition compute? | `#guard`s on the relation checker, the abstract verifier and the challenge schedule, at `Fr 17` |
| Does a test stand behind each modelled piece? | runs on `corpus/` in the `curves` setting, each with a control that must fail |

---

## 4. Where new files should live

### 4.1 The tree as it is

`formal/` (README "Layout"): `Midfall.lean` (root), `Midfall/{Reference,Spec,Ir,Gen,Proofs,
Examples}/`, `Midfall/Statements.lean`, `test/`, `corpus/`, `tools/`, `docs/`, `vendor/`,
`extraction/` (a Lake package of its own). Sizes today (counted): 677 `.lean` files under
`Midfall/`: `Reference` 38 files / 23,054 lines, `Spec` 18 / 8,613, `Ir` 62 / 13,790, `Gen` 49 /
9,903, `Proofs` 492 / 126,259, `Examples` 17 / 3,886.

**The root** `Midfall.lean` (610 lines) imports every module of the library one by one (the gate
fails on a file "not imported by the library", `tools/gates.py:241-243`), ending with
`Midfall.Proofs.Checks` and `Midfall.Statements`. Its docstring is partly stale ("stated, not yet
proved", "the generator itself is not written yet"; observed, not a rule).

**Lake targets** (`lakefile.toml`): `defaultTargets = ["Midfall", "midfall-conformance"]`. One
library `Midfall` (no `roots`/`globs`: the root module `Midfall`), six test libraries with
`srcDir = "test/…"` and explicit `roots` (`Conformance`, `TextTest`, `QvmTest`, `NightfallTest`,
`CorpusTest`, `AccumulatorTest`, `StageTests`), and about twenty `lean_exe` test programs, none a
default target except the conformance runner. `ConformanceMain.lean:24-30` records a trap: "a
`lean_exe` builds only its root module and the modules it imports locally … the `globs` key on a
`[[lean_exe]]` stanza is inert", which is why each test folder has a `lean_lib` with `roots`.
`lakefile.toml` is a fingerprinted trusted file: **a new target there needs the user's approval.**

**Dependencies.** `[[require]]` ArkLib `608f550b` (its `v4.36.0` tag; brings VCVio `f1e63c78`,
CompPoly `afb9b136`), `YulSemantics` (vendored), mathlib `fc4f59e5`; Lean `v4.36.0`. The library
imports **four** modules of these three packages and no more (`grep '^import ArkLib|VCVio|
CompPoly'`): `ArkLib.Data.GroupTheory.PrimeOrder` (`Reference/Common/Curve.lean`),
`VCVio.Algorithms.Keccak` (`Reference/Common/Keccak.lean`), `CompPoly.Fields.BLS12_381.Basic`
(`Spec/Assumptions/Pairing.lean`), `CompPoly.Fields.PrattCertificate`
(`Spec/Assumptions/BasePrime.lean`).

**A build fact that the plan must budget for.** In `.lake/packages/ArkLib/.lake/build` there are 26
`.olean` files for 1,213 source files under `ArkLib/ArkLib`. Two carry the date of the move to
Lean 4.36.0 (`ArkLib/Data/GroupTheory/PrimeOrder.olean` and the lint plugin, 2026-12-23 12:39);
the other 24 (`OracleReduction/{Basic,Execution,OracleInterface,Prelude,ProtocolSpec/*,
Security/Basic}`, `Commitments/Functional/{Basic,KZG/Algebra,KZG/Basic,KZG/Sampling}`,
`Data/MvPolynomial/SchwartzZippelCounting`, `Data/Probability/Uniform`, …) are dated 2026-12-12,
**before** that move (PLAN §3 decision 135, 2026-12-23). VCVio: 114 `.olean`s for 694 sources, 113
dated 2026-12-12 and one (`Algorithms/Keccak`) 2026-12-23. CompPoly: 393 for 401, 391 dated
2026-10-14. I could not check whether Lake accepts the older ones, because that needs a `lake`
run. **Judgement:** every ArkLib and VCVio module that the security layer imports beyond the four
above (the security definitions of `OracleReduction/Security/*`, `Commitments/Functional/KZG/
{Binding,Correctness,HardnessAssumptions}`, `AGM/Basic`, VCVio's random-oracle files) will be
compiled on first use, into the shared packages directory. The README's rule "If `lake build`
starts compiling mathlib or ArkLib files, stop it" then needs an explicit exception, and the time
of that first build is unknown and should be measured by the first prototype.

**Build times** (recorded): the whole package "compiles about 560 files and no dependency. It takes
some 40 minutes of processor time: 397 s with six threads on a ten-core machine (measured on
2026-12-22, with other work running)" (README "Build"; there are 677 files now). The port alone:
"builds from nothing in 43 s" (SPEC §15), "3,875 jobs, 51 s" (PLAN Phase 2). `tools/gates.py
--recheck`: "about 5 minutes and 3.6 GB". The files of `Reference/` are large (`TranscriptLog.lean`
over 3,000 lines, `Circuit.lean` over 2,100, `Accumulator.lean` over 1,600, `Verifier.lean` 1,449);
the 500-line limit of PLAN §5.1 rule 7 is not applied to the ported files. Anything that imports
`Midfall.Reference.Verdict` depends on those.

### 4.2 Namespaces against module paths

SPEC §15 (line 2206): "Module paths and namespaces still disagree (`Midfall.Reference.Exec.Native`
declares `Midfall.Halo2`)". As observed:

| Files | Namespace declared |
| --- | --- |
| `Midfall/Reference/Exec/*.lean` (the port) | `Midfall.Halo2` (`Halo2.Hash`, `Halo2.VerifyingKey`, `Halo2.verifyNative`, `Halo2.Verifier.prepare`) |
| `Midfall/Reference/{Verdict,Accepts,AccumulatorVerdict,ZeroSafe}.lean`, `Midfall/Spec/{Exclusions,Schedule,ZeroSafeEvents}.lean` | `Midfall.Reference` (`Reference.verify`, `Reference.Accepts`, `Reference.Excluded`) |
| `Midfall/Reference/Calldata/Codec.lean`, `Exec/NativeIffMsgs.lean` | `Midfall.Lowering` |
| `Midfall/Reference/Calldata/Layout.lean` | `Midfall.Generator` |
| `Midfall/Reference/Common/*.lean` | `Midfall` (`Midfall.AdmissiblePairing`, `Midfall.G1Codec`, `Midfall.Fr`) |
| `Midfall/Reference/Theory/Lemmas.lean` | `Midfall.Halo2.Spec.Lemmas` |
| `Midfall/Spec/Assumptions/*.lean` | `Midfall.Assumptions` |
| `Midfall/Spec/*.lean` (others) | `Midfall.Spec` |
| `Midfall/Statements.lean` | `Midfall.Statements` |
| `Midfall/Proofs/**` | `Midfall.Proofs…` (with exceptions: `Proofs/Algebra/Schedule/*` declare into `Midfall.Reference` and `Midfall.Reference.Schedule`; `Proofs/Witness/*` declare `Midfall.Witness`) |
| `test/**` | `Midfall.Corpus`, `Midfall.Accumulator`, `Midfall.Conformance`, `Midfall.Instances` |

Consequences for new code: (1) a new file cannot rely on "path = namespace"; write the `open` list
that the neighbouring files use (`open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions
Midfall.Reference`, as `ProofsMain.lean:64-65`). (2) The name `Midfall.Halo2.Spec` is already
taken by `Theory/Lemmas.lean`, and `Midfall.Spec` by the contract's specification: a new
"specification of the protocol" must not be called `Spec`. (3) `tools/names.py` resolves names in
headers by declared namespace, so new files should **declare the namespace of their path** (the
convention of `Proofs/`), e.g. `namespace Midfall.Security.Piop`.

### 4.3 The import layers (PLAN §5.3) and where a security layer fits

```
 1  vendored Yul semantics                    mathlib, ArkLib interface
 2  Ir          (words, layout, blocks)       Reference   (field, group, transcript)
 3  Gen         (plan, printer, gen)
 4  Spec, Statements                          (import both columns of 1 to 3)
 5  Proofs/Yul
 6  Proofs/Lowering    (the only Yul)         Proofs/Algebra    (no Yul; imports Ir only)
 7  Proofs/Coverage    (imports Lowering)
 8  Proofs/Main, Examples                     (where the three meet)
```

Enforced by `tools/gates.py:189-194` in two rules only: `Gen|Ir|Reference|Spec` do not import
`Midfall.Proofs`; `Reference` does not import `Midfall.Ir|Gen|Yul` or `YulSemantics`.

The security layer is a **third column that hangs off `Reference` alone**: it needs the port
(`Reference.verify`, `ZeroSafe`, `accumulatorOk`, the transcript), mathlib polynomials, and
ArkLib/VCVio. It needs neither `Ir`, `Gen`, Yul, nor any of `Proofs/Lowering|Coverage|Algebra`.
It meets the existing work in exactly one file: the corollary "the contract accepts ⟹ …", which
imports `Midfall.Proofs.Main` (for `gen_soundDespiteFailuresZeroSafe`) and the security headline.
So the layering to state and enforce is:

```
 2   Reference                                  (unchanged; imports no security file)
 2s  Security definitions   relation, KeyOf, SRS predicate, abstract protocol, events, games
                            imports: Reference, mathlib, ArkLib/VCVio definitions
 4s  Security statements    `Prop`-valued definitions only; imports 2s
 6s  Security proofs        refinement, PIOP lemmas, KZG/AGM, Fiat-Shamir, accumulator, IVC
                            imports: 2s, 4s, and from the old tree only Proofs that are about
                            the Reference alone (ZeroSafe bridges, Rarity, Domain, Grouping)
 8s  Security headline      pins the types; the contract corollary; imports Proofs/Main
```

New gate rules to add with it (Judgement): `Reference`, `Spec`, `Ir`, `Gen`, `Statements` do not
import `Midfall.Security` (or the new package); security *definitions and statements* do not
import security *proofs*; nothing but the one corollary file imports `Midfall.Proofs.Main`.

Existing proof assets about the Reference that 6s can use (names verified by `grep`, contents
not all read), **with what each one imports** (read from the `import` lines):

| Asset | Content | Imports (so: what comes with it) |
| --- | --- | --- |
| `Midfall/Proofs/Rarity.lean` | the four counts (`a2_count`, `a1_beta_count`, `a1_x_count`, `a3_atMostOne`) | `Mathlib.Algebra.Polynomial.Roots`, `Midfall.Spec.Exclusions`: **Reference only** |
| `Midfall/Spec/Exclusions.lean:479-615` | `rustPairingCheck_iff_defect`, `dualMSM_check_iff`, `batchedPairingCheck_*`, `pairingDefect_batched` | `Midfall.Reference.Accepts`: Reference only |
| `Midfall/Reference/ZeroSafe.lean`, `Midfall/Spec/ZeroSafeEvents.lean`, `Midfall/Proofs/ZeroSafe/Ties.lean` | the zero-safe verifier, its events, its ties to the Rust one | `Spec.Exclusions`, `Spec.Setting`: Reference and Spec only |
| `Midfall/Reference/Exec/NativeIffMsgs.lean`, `TranscriptLog*.lean`, `Exec/Kzg/GSMul.lean`, `Theory/Lemmas.lean` | bytes level = messages level; laws of `gsmul`; exponent identities | inside `Reference` |
| `Midfall/Proofs/ZeroSafe/Bridges.lean` (`zeroSafe_accepts_of_accepts`, `accepts_or_a1_of_zeroSafe`) | Rust verdict ⟹ zero-safe verdict, and back up to A1 | `Proofs.Algebra.Schedule.Opening`, `Proofs.Algebra.Stages.QuotientV.Lookup`: **a large part of the algebra proofs, and through `Schedule/Reads.lean` also `Midfall.Gen.Plan.Schedule`** |
| `Midfall/Proofs/Algebra/Schedule/*` (`readMsgs` facts, `SchedRead`, `SchedWire`, `not_accepts_of_A1/A3`) | what the Rust verifier reads from a proof | `Reads.lean` and `Layout.lean` import `Midfall.Gen.Plan.Schedule`; `PointSets.lean` imports `Proofs.Grouping.Model` |
| `Midfall/Proofs/Grouping/{Firsts,Pass1,Passes,Result,Rename}.lean` | what the verifier's grouping of queries returns, the same at every challenge | `Proofs.Lists` only; but `Grouping/Model.lean` imports `Gen.Plan.Opening`, `Proofs.Domain`, `Proofs.Planned` |
| `Midfall/Proofs/Domain.lean` | the evaluation domain and its rotations | `Midfall.Gen.Plan.Protocol`, `Midfall.Ir.Helpers` |

So the layer is "Reference only" for its definitions and statements, but its *proofs* will pull
`Gen`/`Ir` modules transitively as soon as they use the zero-safe bridge or the schedule facts.
That is legal under the gate (only `Reference`, `Spec`, `Ir`, `Gen` are forbidden to import
`Proofs`), and costs build time, not soundness. If the layer rule "security proofs import no
`Gen`" is wanted, the two bridge theorems would have to be re-proved or moved; that is a decision
to log, and I would not take it (Judgement).

### 4.4 Three places the layer could live, and what each costs under the gates

| Option | What it is | Under today's gates |
| --- | --- | --- |
| **A. Inside the library**: `Midfall/Security/**`, statements in `Midfall/SecurityStatements.lean` | one library, one build, one `tools/gates.py` | every file must be imported by `Midfall.lean` and be free of `sorry`; unused lemmas fail `Reach` unless rooted; ArkLib/VCVio imports enter the main build (every `lake build` then needs those packages compiled); `tools/gates.py` must learn the new trusted files, the new headline regex and the new `Reach` roots; the main library's "no dependency is compiled" property is lost. No new `lakefile.toml` target is needed (the library is its root's import closure). |
| **B. A Lake package of its own**: `formal/security/` with `packagesDir = "../.lake/packages"` and `[[require]] name = "midfall-formal" path = ".."` | the pattern of `formal/extraction/lean/lakefile.toml` (decisions 133-148: "A package of its own, so that the main build never needs the Aeneas download"; `tools/gates.py` has a separate `extraction()` step that runs `lake env lean Checks.lean` there and reads the axiom reports) | the main library, its fingerprints and its `lakefile.toml` are untouched; the heavy ArkLib/VCVio imports stay out of the main build; the package has its own `Checks.lean`, its own statement and headline files and its own fingerprint list; a skeleton library with `sorry` can be a non-default target *of that package*. Cost: a second manifest to keep equal to the first ("`lake-manifest.json` lists the same revisions, so Lake fetches nothing. Do not run `lake update` here"), and a gate step to write. |
| **C. Skeleton only, outside every target**: `formal/Skeleton/Security/*.lean`, compiled with `lake env lean` | the precedent of decision 64 / `docs/SKELETON.md` §1.2 ("in a copy of the tree that is not kept") | nothing changes in gates or targets; nothing is checked by CI either. Fit for the *first* deliverable ("docs + compiled skeleton"), not for the proofs. |

**Recommendation (Judgement).** B for the layer, with C's discipline for the skeleton inside it:
the user asked for "Docs + compiled skeleton" and for ArkLib notions; a separate package is the
only place where a file with `sorry` can be compiled by `lake` without touching a trusted file or
a gate of the main library, and it is the house's own precedent for "a second body of proofs
about the Reference with heavier dependencies". When the proofs are complete and the user
approves the statements (the R4 moment), the package can stay separate (as `extraction/` does) or
be folded into `Midfall/Security` under option A; that is one decision to log, not a redesign,
if the namespaces are `Midfall.Security.*` from the start.

Things to decide and log in PLAN §3 whichever option is taken: the name of the layer (`Security`
is free; `Spec`, `Theory`, `Halo2.Spec`, `Soundness` as a statement name are taken or ambiguous);
whether its definitions join `TRUSTED`; the gate's new headline pattern.

### 4.5 A proposed layout (option B; under option A replace `security/Midfall/Security` by
`Midfall/Security` and drop the package files)

```
formal/security/
  lakefile.toml  lake-manifest.json  lean-toolchain     as extraction/lean: packagesDir = "../.lake/packages",
                                                        require midfall-formal (path "..") and ArkLib
  README.md                                             map, reading order, how to build, what is trusted
  MidfallSecurity.lean                                  root: imports every file below (no sorry)
  Midfall/Security/
    Statements.lean          TRUSTED. `namespace Midfall.Security.Statements`: every headline as a
                             `def … : Prop`, each with words / hypotheses / does-not-say / instance
    Headline.lean            TRUSTED. `example : Statements.X := thm` lines, one per statement
    Checks.lean              `#print axioms` of every headline and of every imported ArkLib theorem
                             that a proof uses (the "no sorry in the closure" rule, mechanised)
    -- definitions (TRUSTED: they give the statements their meaning) ---------------------------
    Circuit/Relation.lean    the PLONKish relation of a `ConstraintSystem`: assignment, gates,
                             copy constraints, lookups, trash, public inputs; `Satisfies`
    Circuit/Phased.lean      the general relation with challenges read by gates (multi-phase game)
    Circuit/Plain.lean       the plain NP relation for `numChallenges = 0`, and that it is the
                             general one specialised
    Circuit/KeyOf.lean       `KeyOf C vk`: fixed and permutation commitments commit to C's
                             polynomials under the SRS; domain, `transcriptRepr`, `csDegree` tied
    Setup/Srs.lean           `SrsOf τ params` / the SRS distribution; what `ParamsVerifierKZG` must be
    Model/Algebraic.lean     the algebraic adversary: each group element comes with its
                             representation over the SRS (ArkLib `AGM` notions where usable)
    Model/RandomOracle.lean  the hash as a random function (VCVio); the transcript's oracle spec
    Model/Game.lean          the knowledge-soundness game, the extractor's type, the error bound
    Protocol/Abstract.lean   the abstract (polynomial-level) verifier: rounds, challenges, checks
    Protocol/Events.lean     the bad events (challenge in the domain, zero denominators, colliding
                             batching scalars, hash collisions), each with its count
    Accumulator/Relation.lean  what a valid accumulator claims; the deferred check; depth-bounded IVC
    -- proofs (checked by Lean; nobody needs to read them) --------------------------------------
    Proofs/Refinement/       `Reference.verify` (and the zero-safe one) = the abstract verifier on
                             decoded messages: Transcript, Evals, Identities, Queries, MultiOpen
    Proofs/Piop/             one file per argument: Gates, Permutation, Logup, Trash, Vanishing,
                             Linearization; then Compose
    Proofs/Kzg/              MultiOpen (batched opening implies each evaluation), Agm (extraction
                             of polynomials from representations), Binding
    Proofs/FiatShamir/       RoundByRound or state-restoration bound, the ROM wrapper
    Proofs/Accumulator/      Deferred (accumulator check sound), Batching, Ivc (the recursion theorem)
    Proofs/Completeness/     verifier-side completeness (no prover)
    Proofs/Main.lean         the headline theorems
    Proofs/Contract.lean     the one corollary that imports `Midfall.Proofs.Main`
    -- non-vacuity -------------------------------------------------------------------------------
    Witness/ToyGroup.lean    `Multiplicative (ZMod p)` as an `AdmissiblePairing`, any prime
    Witness/ToyCircuit.lean  one tiny circuit per argument, its key, `KeyOf` proved
    Witness/Accepted.lean    an accepted transcript with a witness; `hypotheses_hold`
    Witness/Forgery.lean     the refutations: known trapdoor, wrong key, hash chosen late
    Examples/                `#guard`s and `decide` instances of every definition
  Skeleton/                  NOT imported by the root; own non-default target. Same file names as
                             Proofs/, statements complete, proofs `sorry`, each `sorry` one named
                             task; the headlines derived from them without `sorry`
  test/                      runs of the new executable definitions on `../corpus` in the `curves`
                             setting of `../test/accumulator`
formal/docs/
  SECURITY-SPEC.md  SECURITY-PLAN.md   (or new numbered sections of SPEC.md and PLAN.md; the
                                        decision log stays the one list of PLAN §3)
  SECURITY-SKELETON.md                 marks [elaborated]/[sketch], Fact/Judgement, as SKELETON.md
  SECURITY-TRUSTED-DEFINITIONS.md      generated, as TRUSTED-DEFINITIONS.md
```

Conventions to carry over: files of at most 500 lines and proofs of at most 100 (PLAN §5.1 rule 7);
"definitions and proofs live apart. Everything a person must read is outside `Proofs/`" (rule 4);
"statements are definitions … The statement file contains no proof and its hash is pinned"
(rule 6); a `README.md` with a map and a reading order in each directory (§13.4); new terms in
`GLOSSARY.md` in its format (`**Term**:` definition, `_Avoid_: …`): relation, assignment,
`KeyOf`, algebraic adversary, extractor, bad event, verifier-side completeness, deferred check,
accumulator, IVC depth.

**What must not move.** No new file under `Midfall/Reference/` or `Midfall/Spec/` (fingerprinted;
and the port must stay a port). Where the security layer needs a fact about the port, it proves a
lemma on its own side. If a *definition* of the port turns out to be awkward for the refinement
(for example the unused `VerifyingKey.WellFormed`, whose `singlePhase` field forbids challenges),
the house procedure is §13.3: classify, falsifier, register entry, then a logged decision; not an
edit.

---

## 5. What stays trusted today, and how a trust table for the security layer should look

### 5.1 The list today

**PLAN §9, "What stays trusted at the end"** (lines 2622-2639), in its nine bullets:

1. The Lean port is the Rust verifier (tests and review).
2. The emitted text equals the Rust output (CI on a corpus, not a theorem).
3. The Solidity shell model, the Yul semantics, solc and its optimizer, the EVM.
4. For the pinned layout: solc's memory variables and the verifier's memory do not collide
   (tested per artifact, register F14).
5. The precompiles satisfy the EIP-2537 hypothesis on the real curve.
6. The Keccak the generator runs with is the EVM's.
7. The exported input describes the verifying key you mean.
8. solc reads the printed text as the small reader of `Spec/Text.lean` does, or refuses it.
9. For a concrete contract: the compiled Lean program computed `gen H I = .ok A` correctly.

**The same matter appears in four other forms**, each with its own layout:

| Where | Form |
| --- | --- |
| `docs/ARCHITECTURE.md` §8 | one table `| | What | How it is covered |` with the row kinds **Proved / Tested / Assumed / Not claimed**. Its last row: "Not claimed: That the proof system is sound; that the hash is Keccak-256 or a random oracle; gas; the constructors — the claim is equivalence with the Rust verifier" |
| `docs/SPEC.md` §2.6 | the table of named assumptions `| Name | Used by | Content |` (`Eip2537.Holds`, `Decodes`, `G1CodecLaws`, `HonestPrecompiles`, dummy queries off, `RustConstants`, Domain "none: checked by `gen`", `Linked`, Keccak link, Shell model, Port fidelity), then the paragraph "**These assumptions do not contradict each other**" citing the witness theorem |
| `docs/reviews.md` R4 §4 | seven numbered items "What is trusted" and a paragraph "**Not claimed:**"; R4 is the point where the user approved "the statements, the three exclusions, the class of supported keys, and the list of what is trusted" |
| `docs/TRUSTED-DEFINITIONS.md` + `tools/trusted-definitions.txt` + `tools/statements.sha256` | generated: every definition the 14 statements depend on (598 declarations in 50 modules of `Midfall`, 97 in 5 of `YulSemantics`; 9,133 lines to read), a hash of kernel type and value per constant, and the outside constants the statements mention (451: Init 345, Mathlib 100, **ArkLib 3** (`PrimeOrderWith`, `PrimeOrderWith.instPrimeOrder`, `PrimeOrder.instCommGroup`), **CompPoly 3** (`BLS12_381.scalarFieldSize` and two instances)) |

**What the port audit adds about the Reference as an object of security statements**
(`docs/port-audit.md`, findings marked ASSUMED): F2 "the verifying key's derived fields are free
inputs" (`domain`, `csDegree`, `transcriptRepr` are plain fields: "nothing ties `omega`,
`omegaInv`, `barycentricWeight`, `extendedK` or `transcriptRepr` to Rust's values"); F3 `F::DELTA`
and the field constants are environment parameters; F4 "`ParamsVerifierKZG` is three unrelated G2
points" ("nothing forces `nG2Prepared = g2⁻¹` or `sG2Prepared = sG2`"); F5 the G1 codec is a
parameter. For the equivalence theorems these were closed by `Decodes`, `RustConstants`,
`G1CodecLaws` and by `gen`'s own domain check. **For a soundness theorem they are live again and
stronger**: with a free `omegaInv`, a free `E.delta`, a free `nG2Prepared` or a non-injective
codec, `Reference.verify` is simply not a sound verifier. `KeyOf C vk` and the SRS predicate must
therefore pin, as hypotheses: the domain fields (the `Supported.domain` conjunct says "`ω` has
order `2^k`, `ω⁻¹` is its inverse, the barycentric weight is `1 / 2^k`"; reuse its wording),
`E.field`/`E.delta` (`RustConstants`, or their generic-`p` counterparts, since `RustConstants` is
stated at `p = r`), `params = ParamsVerifierKZG.ofParams g₂ (τ • g₂)`, `E.dummyQueries = false`,
and an injectivity law of the codec strong enough for Fiat-Shamir (two different messages do not
hash the same bytes; `G1CodecLaws` has `ofEip_toEip`). `transcriptRepr` need not be Rust's value
for soundness, but it must be a function of the key if the statement is to bind the key
(Judgement).

**What nothing in the tree says today** (so the new layer is the first to say it): anything about
soundness ("Not claimed: that the proof system is sound", R4 §4, ARCHITECTURE §8, `Statements.lean`
"What none of them says"); that the hash is a random oracle (`Rarity.lean`: "none of the
statements of the project has one"); that the setup's secret is unknown (register D6: "no theorem
can notice it"; `tools/release.py` "accepts two ceremony setups and no other"); what a verifying
key commits to (no keygen in Lean; `Decodes` ties bytes to abstract points, not points to
polynomials); the aggregation circuit and its Poseidon sponge (Rust, `circuits/`, not ported).

### 5.2 A trust table for the security layer: the layout

The house has no single trust table; it has the four forms above, each doing one job. The
security layer should keep the four jobs and not invent a fifth (Judgement). Concretely:

**(1) One "proved / tested / assumed / not claimed" table**, in the form of ARCHITECTURE §8, as the
first thing a reader sees. Proposed rows (contents to be fixed by the specification; the row
*kinds* are the point):

| | What | How it is covered |
| --- | --- | --- |
| Proved | The headline statements of the security layer, about `Reference.verify` | Lean, three standard axioms, no `sorry`; `#print axioms` of each in the layer's `Checks.lean` |
| Proved | Each named hypothesis bundle is satisfiable, and each headline has an accepted instance | the layer's `Witness/` (toy model) |
| Proved | The contract-level corollary | from `gen_soundDespiteFailuresZeroSafe` and the headline; inherits **every** row of the old table |
| Tested | Each executable definition of the layer agrees with the port on recorded proofs | runs in the `curves` setting on `corpus/`, with controls |
| Tested (inherited) | The Reference is the Rust verifier | as ARCHITECTURE §8: replays, 198 + 698 + 6,095 calls, function runs |
| Assumed, as a hypothesis in Lean | `KeyOf C vk`; the SRS predicate / distribution; the environment pins (constants, codec laws, dummy queries off); the class of circuits covered | named `Prop`s, each with the five columns of table (2) |
| Assumed, as a model | Algebraic adversary (AGM); the hash is a random function (ROM) | the game's definition says so in its type; "what the model idealises" in words; Keccak is not a random oracle, and BLS12-381 is not a generic or algebraic group |
| Assumed, as a hardness statement | discrete-logarithm-type assumption in the pairing groups (which one is for the KZG report to say) | an explicit advantage term in the bound, or a named hypothesis; never an `axiom` |
| Assumed, outside Lean | The setup's secret was destroyed; the key was generated from the intended circuit by the Rust keygen; the aggregation circuit (Rust) does what the IVC theorem's hypothesis says | prose; pointers to D6, to `tools/release.py`, to the Rust files and commit |
| Trusted definitions of other packages | the ArkLib / VCVio / CompPoly / mathlib definitions that the statements mention | generated list with hashes, table (4); pinned by `lake-manifest.json` |
| Not claimed | zero-knowledge; prover-side completeness; that a given circuit expresses the intended computation; concrete bit security for the deployed parameters beyond the stated bound; anything about the contract that the old table does not already give | prose, in the statement file's "What none of them says" |

**(2) One table of named assumptions**, extending SPEC §2.6's `| Name | Used by | Content |` with
the columns that §13.4 already requires in prose ("what in the real world it stands for, cites
its source … and says what would break if it were false") and the two non-vacuity columns:

| Name (Lean) | File:line | Used by (which headline, which lemma) | Content in plain words | Stands for (real world) | Source (paper and section / Rust file and lines) | What breaks if false | Satisfiable: theorem | Needed: refutation or counterexample |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |

One row per hypothesis. The last two columns are the house's two vacuity practices
(`hypotheses_hold`; `HoldsOld`-style refutations and `…_not_enough` theorems) made mandatory. A
row whose "Needed" cell is empty is a hypothesis nobody has tried to drop.

**(3) One table of bad events**, in the form of R4 §2 (`| Event | Rust | Contract | Can the
contract accept a proof that Rust rejects? |`) adapted: `| Event | Definition (Lean) | Count
(theorem) | Probability term in the bound | Who can cause it | Where it enters the proof |`. The
existing three (A1, A2, A3) get rows first, with their existing counts (`a1_beta_count`,
`a1_x_count`, `a2_count`, `a3_atMostOne`), because the contract-level corollary must discharge or
carry them. This is also where "that they are rare is an argument in prose (SPEC §2.5), not a
theorem" changes status; SPEC §2.5 and R4 §2 then need a dated note, and the register entries
A1 to A3 a status change ("proved: <theorem>").

**(4) The generated list of trusted definitions**, by extending `tools/TrustedClosure.lean` to
the new statement namespace (or a copy of it in the new package), with the same totals table and
per-module tables, and the same hash file. Two additions are needed for this layer:

* the count of outside constants will no longer be "ArkLib 3": list the ArkLib and VCVio
  constants **by name with their module**, not only by count, since they now carry the meaning of
  "knowledge sound", "random oracle" and "algebraic";
* **`#print axioms` on the statements' own definitions and on every imported theorem a proof
  uses**, so that a `sorry` inside an ArkLib *definition or lemma* shows as `sorryAx` (user
  decision: "no theorem with `sorry` in its proof closure may be used"). Today's gate would catch
  it only indirectly, through the axiom walk over `Midfall`'s own declarations
  (`tools/AxiomWalk.lean`); for a separate package the walk has to be run there too. The text
  gate (`UNPROVED` regex) reads only `Midfall/` source and never sees a `sorry` in a dependency.

**(5) The fingerprints.** The layer's statement file, its headline file and its definition files
join a `TRUSTED` list (the main one or the package's own), with the same rule: a change "needs
the user's approval", granted by `--accept-statements`. Until the R4-like approval, the skeleton's
statements are *proposals* and say so (the old tree used the label "proposed" on statements and
removed it at R4: reviews.md R4 §6 "the labels "proposed" removed from two statements").

**(6) Where each change is logged.** Every assumption added, strengthened or dropped is a numbered
decision in PLAN §3 ("my decision, for veto", or the user's words quoted), in the Why / What /
Rejected / Consequence / Not claimed form; every disagreement found between the port and what the
security proof needs (for example a missing check that soundness requires, such as B6 "The
verifier does not check the key representation or the decider", B2 "point validation is
indirect", D2 "G1 generator assumed") is a register entry with a **Found by** bullet, a severity
on the house scale (**high** = a bad proof could be accepted), and a status (read in code /
reproduced / proved). A soundness proof is the activity most likely to produce *high* entries;
the plan should say in advance that such a finding stops the phase and goes to the user (§13.3
step 4: "fix the Lean side, add an approved exclusion, or narrow the supported class"; the Rust
generator and verifier are not changed by this work).

### 5.3 Checklist: what a reviewer of the new trust table should be able to tick

1. Every hypothesis of every headline appears in table (2), with its Lean name and line.
2. Every row of table (2) has a satisfiability theorem and either a refutation or the words "not
   known to be needed".
3. Every model assumption says what it idealises and names the real object that is not ideal.
4. Every outside constant in a statement is listed with its hash; `Checks.lean` shows only
   `propext`, `Classical.choice`, `Quot.sound` for every headline **and for the witness theorems**.
5. The contract-level corollary lists the union of both trust tables, not only the new one.
6. "Not claimed" is at least: zero-knowledge, prover completeness, the circuit's intent, the
   setup's secrecy, the Rust aggregation circuit, Keccak as a random oracle.
7. The error bound is a closed formula in the parameters of the key (`n`, degrees, numbers of
   columns, lookups, queries, the 128-bit truncation, the number of oracle queries), evaluated
   once for Nightfall's key in the document.

---

## 6. Decision-relevant findings, in one list

1. **Premise and parameters.** A security theorem composes with the existing headline only if its
   premise is literally `Reference.verify (Gₜ := Gₜ) E H F params vk inst π = .ok ()` (plus
   `accumulatorOk E params vk acc inst`), in the binder block of `Verdict.lean`, generic in `p`.
   The chain is `Contract.AcceptsDespiteFailures` ⟹ (`gen_soundDespiteFailuresZeroSafe`)
   `S.ZeroSafeAccepts` / (`gen_soundDespiteFailures`, under `¬A1`) `S.RustAccepts` =
   `Reference.Accepts …` = `∃ π inst, inst.size = ni ∧ verify … = .ok () ∧ repack … = some cd ∧
   accumulatorOk …` (§1).
2. **`∀ H` against a random oracle.** Every existing statement is deterministic and quantified
   over all hashes. Keep a deterministic core ("accepts ⟹ extracted, or a named bad event") and
   put the probability in a wrapper; `Rarity.lean` already has the counts for A1, A2, A3 and says
   that the odds are not proved (§1.7, §3(d) item 10).
3. **LogUp must be proved for the zero-safe verifier.** The existing statement to rely on is
   `SoundDespiteFailuresZeroSafe`; "that the zero-safe verifier is sound as a proof system" is
   listed as not covered. The bridge theorems exist (`Bridges.lean:295`, `:318`).
4. **The gates forbid a `sorry` skeleton inside `Midfall/`**, forbid the words `opaque`,
   `partial`, `unsafe`, `axiom`, require every file to be imported by the root and every
   declaration to be reached, fingerprint `Midfall/Spec`, `Midfall/Reference` and `lakefile.toml`,
   and tie `namespace Statements` to `Midfall.gen`. Two precedents solve this: decision 64 (a
   skeleton outside the library) and `formal/extraction/lean` (a Lake package of its own that
   requires `midfall-formal`, with its own `Checks.lean` and gate step) (§2.1, §2.9, §4.4).
5. **ArkLib is mostly not compiled here.** Only 4 modules of ArkLib/VCVio/CompPoly are imported
   by the library; 2 of ArkLib's 26 `.olean`s date from the move to Lean 4.36.0. The first build
   of the security layer will compile ArkLib/VCVio modules; cost unknown (§4.1).
6. **No accepted run is kernel-checked anywhere.** `hypotheses_hold` has empty calldata; the 300
   `#guard`s run stages; accepted runs are compiled tests on BLS12-381 with `unsafe` group laws.
   A proved, computable toy pairing exists in `test/corpus/ToyPairing.lean` and already runs
   `prepareMsgs` on every recorded key (§3(a)).
7. **Under a known trapdoor a forgery is one division** (`π := (C − v)/(τ − x3)`, the last message
   read). Every recorded proof uses a public test SRS whose trapdoor is in `params.json`. This is
   the natural machine-checked counterexample for the SRS/AGM hypothesis, and a warning that the
   corpus is no evidence about soundness (§3(a)(i), §3(b)).
8. **Test data gaps.** No pinned circuit has `num_challenges > 0` (only 15 keys of
   `corpus/generated`, run by hand); no recorded proof combines an accumulator with lookups,
   permutation or trash; there is no IVC data in the repository (§3(b)).
9. **The port's free parameters become soundness hypotheses** (port-audit F2 to F5): domain
   fields, `E.delta`, `params`, the codec. `VerifyingKey.WellFormed` exists but is unused and
   forbids challenges (`singlePhase`) (§1.4, §5.1).
10. **Reference fixes one shape**: `numInstanceColumns = 2` in every recorded key (one committed
    instance column, one public-input column); the relation must be stated for that shape (§1).

## 7. What I could not verify

* Whether Lake accepts the dependency `.olean`s dated before the toolchain move (needs a `lake`
  run, which I may not do).
* Whether the kernel can evaluate `Reference.verify` on a toy instance by `decide +kernel`
  (needs Lean); whether `toyCodec` satisfies `G1CodecLaws`.
* The trapdoor forgery of §3(a)(i) was derived by reading `MultiOpen.lean:349-379` and
  `Msm.lean:269-279`, not run.
* `linter.missingDocs`: SPEC §13.4 says it is on; I found no such option in `lakefile.toml` or
  `tools/gates.py`. I did not read the CI workflow file.
* I did not read `Spec/Assumptions/{Codec,Eip2537,TwoAdicity,BasePrime}.lean` in full, nor
  `test/functions/FunctionRunsMain.lean`, `test/corpus/Corpus.lean`, `docs/ARCHITECTURE.md`
  outside §8, `docs/design.tex`.
* The per-`verify` time on BLS12-381 is inferred from one run of 15 calls (port and two
  contracts together), not measured in isolation.
* Counts quoted from documents (198, 698, 6,095 calls; 327 values; 122 `#guard`s in SPEC §15
  against 300 counted now) were not recounted, except the `#guard`s and the corpus parameters.

Note on the tree: during my run an untracked folder `formal/docs/security/research/` appeared in
`W` (seen with `git status --short`). I did not create it and did not read or change it. If the
coordinator keeps the layer's documents there, the document names proposed in §4.5
(`SECURITY-SPEC.md`, …) should become files of that folder; note that `docs/` is not a
fingerprinted path, but `tools/names.py` and `tools/listings.py` read some documents, so new
documents that quote Lean should be checked against those two tools' scopes (not checked by me).
