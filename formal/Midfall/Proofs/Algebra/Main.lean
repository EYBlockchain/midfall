import Midfall.Proofs.Algebra.Schedule.Facts
import Midfall.Proofs.Algebra.Stages.Accumulator.Refines
import Midfall.Proofs.Algebra.Stages.Compare
import Midfall.Proofs.Algebra.Stages.Entry.Accumulator
import Midfall.Proofs.Algebra.Stages.Entry.Lagrange
import Midfall.Proofs.Algebra.Stages.Entry.Main
import Midfall.Proofs.Algebra.Stages.Garbage.Accepted
import Midfall.Proofs.Algebra.Stages.Glue.ChainGen
import Midfall.Proofs.Algebra.Stages.Lagrange.Refines
import Midfall.Proofs.Algebra.Stages.OpeningRef
import Midfall.Proofs.Algebra.Stages.OpeningRef.Shape
import Midfall.Proofs.Algebra.Stages.QuotientV.Linearize
import Midfall.Statements

/-!
# Midfall.Proofs.Algebra.Main: the algebra bridge for the certified generator

## Purpose
Proves `Statements.Algebra Midfall.gen`: outside three excluded events, the meaning of the generated
code accepts a call exactly when the Rust verifier accepts its calldata. This file only joins the
theorems of the groups in `Midfall/Proofs/Algebra/Stages/`; docs/STAGES.md describes them. Layer:
algebra (SPEC §10), parts 1 and 2 together.

## Main definitions
None.

## Main statements
* `gen_algebra`: **`Statements.Algebra Midfall.gen`.**
* `linearize_panics_iff_gen`: **what event A1 is**: for a generated contract the Reference's
  linearization panics exactly when some lookup input has the denominator 0.
* `gen_algebraParts`: the six parts that `gen_algebra` follows from, `AlgebraParts Midfall.gen`.
* `part1_gen`: part 1, that the code accepts exactly the encodings on which the typed verdict holds.
* `openW_gen`, `garbage_gen`: the two halves of part 1, with their hypotheses met for `gen`: three
  sections of the code, and calldata that is not an encoding.
* `vThms_gen`, `agrees_gen`: the comparisons with the Reference, with their hypotheses met.

## Proof strategy
`algebra_of_parts` needs, for each call, a schedule, a cut and a typed verdict with six parts. The
schedule is the Reference's, `schedule vk F`; its three facts are in the library. Part 1 (the
generated code accepts exactly the encodings on which the typed verdict holds) has two halves: the
good path (`goodPath_gen`, `Stages/Glue/ChainGen.lean`) and garbage. Part 2 (the typed verdict is
the Reference's) is `part2Sound_of_agrees` and `part2Complete_of_agrees` of an `Agrees` record,
which has the stages (`stageAgrees_of`) and the accumulator (`accT_none`, `accT_some`,
`accT_check`).

## Assumptions
Those of `Statements.Algebra`, and no others. The axioms are Lean's three standard ones.

## Not covered
That the generator succeeds on every supported input (`Statements.Coverage`); that the printed Yul
does what the meaning says (`gen_lowering`, `Midfall/Proofs/Main.lean`).

## References
docs/STAGES.md §7; `Midfall/Statements.lean` (`Algebra`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra.Stages
open Midfall.Reference.Schedule
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientSection)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {H : Halo2.Hash} {I : GenInput} {A : Artifacts} {z : QuotientSizes} {p : Plan}
  {c : QuotientCode} {Q : QuotientSection} {codehash : ℕ}
  {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {vk : VerifyingKey (Fr r) G₁}
  {params : ParamsVerifierKZG G₁ G₂} {product : Midfall.Yul.PairingProduct}
  {W : ExecEnv} {Pc : Precompiles}

/-- **The comparison statements for the generator's output**: V2, V4, V5 and V6 with their settings
    built from the facts of a successful `gen`. -/
theorem vThms_gen (hG : Generated H I A z p c Q codehash)
    (hT : TypedFacts E c₂ I A p Q vk params) (hE : E.dummyQueries = false)
    (hrc : RustConstants E) (hd : Decodes E c₂ I vk params) (hc : G1CodecLaws E.g1) :
    VThms E H (Features.of I.render) p vk (P.g₁ : G₁) := by
  have hq : ∀ {inst rd tr alg t₁ lg}, FirstHalf E H (Features.of I.render) p vk inst rd tr alg t₁ →
      lagrangeT p vk inst rd = some lg →
      QComp E H (Features.of I.render) p vk inst rd lg tr alg t₁ := fun h1 hl =>
    { encoded := ⟨_, hT.encoded⟩, key := hT.trace, weight := hT.weight, delta := hrc.delta,
      first := h1, lagrange := hl, planned := hT.planned }
  have hv : ∀ {inst rd q lin tr alg t₁ qs},
      FirstHalf E H (Features.of I.render) p vk inst rd tr alg t₁ →
      QueriesMatch p vk rd q lin qs → V6Hyp E H I z p vk inst rd q lin tr alg t₁ qs := fun h1 h2 =>
    ⟨hG.assembled.plan, hd.key, hrc, hc, hE, h1, h2⟩
  exact
    { lagrange_none := fun _ _ _ _ _ h => lagrange_none hG.assembled.plan hd.key h
      linearize_ok := fun _ _ _ _ _ _ _ h1 hl h => linearize_ok (hq h1 hl) h
      linearize_err := fun _ _ _ _ _ _ _ h1 hl h => linearize_err (hq h1 hl) h
      opening_sound := fun _ _ _ _ _ _ _ _ _ h1 h2 h => opening_sound (hv h1 h2) h
      opening_complete := fun _ _ _ _ _ _ _ _ _ _ h1 h2 h => opening_complete (hv h1 h2) h }

/-- **The comparison record for the generator's output.** -/
theorem agrees_gen (hG : Generated H I A z p c Q codehash) (hR : RunFacts I A p Q)
    (hT : TypedFacts E c₂ I A p Q vk params) (hE : E.dummyQueries = false)
    (hrc : RustConstants E) (hd : Decodes E c₂ I vk params) (hc : G1CodecLaws E.g1) :
    Agrees E H (Features.of I.render) params vk I.ni I.config.accumulator
      (schedule vk (Features.of I.render)) (stagesOf E.g1 P.g₁ H p vk).program := by
  have hS := stageAgrees_of (vThms_gen hG hT hE hrc hd hc) (agreesFacts_gen hR hT hc)
  exact
    { main_sound := fun inst ms k hn hk hm => main_sound_of_stages hS inst ms k hn hk hm
      main_complete := fun inst ms g hn hk hg => main_complete_of_stages hS inst ms g hn hk hg
      acc_none := fun h inst _ => accT_none hG.assembled.plan E.g1 h inst
      acc_some := fun enc h inst o hn => accT_some hG.assembled.plan E hd.key enc h inst o hn
      acc_check := fun enc _ inst a _ ha => accT_check E enc params inst a ha }

/-- **Three sections of the code, for the generator's output**: the accumulator's check, the
    Lagrange block and the quotient block compute their typed stages. The hypotheses of
    `acc_refines` and `lagrange_refines` are met by the facts of a successful `gen`; the quotient's
    statement is one of these facts (`TypedFacts.quotient`). `goodPath_gen` takes these three as a
    hypothesis (`OpenW`) and applies the theorems of the other sections itself. -/
theorem openW_gen (hG : Generated H I A z p c Q codehash) (hR : RunFacts I A p Q)
    (hT : TypedFacts E c₂ I A p Q vk params) (hd : Decodes E c₂ I vk params)
    (hc : G1CodecLaws E.g1) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds E.g1 c₂ product) (env : ExecEnv) :
    OpenW E.g1 P.g₁ A.ctx env (.ordinary Pc) p Q vk where
  acc := acc_refines hG.assembled.plan hG.tail hP hH hc _ env hR.calldataEnd hR.accHelpers vk
  lagrange := lagrange_refines hP hG.assembled.plan hd.key _ hR.batchInvert hR.calldataEnd
    hR.tableEnd
  quotient := hT.quotient _ _

/-- **Garbage for the generator's output**: a calldata on which the generated code returns `true` is
    the encoding of `I.ni` public inputs and messages of the scheduled kinds. -/
theorem garbage_gen (hG : Generated H I A z p c Q codehash) (hR : RunFacts I A p Q)
    (hT : TypedFacts E c₂ I A p Q vk params) (hl : Linked A W) (hc : G1CodecLaws E.g1)
    (hP : HonestPrecompiles Pc product) (hH : Eip2537.Holds E.g1 c₂ product) (fmp v : U256) :
    Garbage (p := r) E.g1 I.ni (schedule vk (Features.of I.render)) (fun cd => Shell.Selects cd ∧
      ∃ w σ, runOn A fmp W Pc H v cd = .returned w σ ∧ Bytes.wordBytes w = abiTrue) := by
  have h := garbage_of_linked hG.assembled hG.quot hl hP hH hc fmp v
  rwa [hR.numInstances, hT.kinds] at h

/-- **Part 1 for the generator's output**: the meaning of the generated code accepts a call exactly
    when its calldata is the encoding of `I.ni` public inputs and messages of the scheduled kinds
    that the typed program accepts.

    In words: this is all that the algebra needs to know about the code. The Reference's verdict is
    not in it, so it serves the comparison with the Rust verifier (`gen_algebraParts`) and the one
    with the zero-safe verifier (`gen_zeroSafeAlgebra`).

    Strategy: the good path (`goodPath_gen`) and garbage (`garbage_gen`), by `part1_of_halves`. -/
theorem part1_gen (hG : Generated H I A z p c Q codehash) (hl : Linked A W)
    (hd : Decodes E c₂ I vk params) (hc : G1CodecLaws E.g1) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds E.g1 c₂ product) (fmp : U256)
    (hfmp : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) (call : Call) :
    Part1 E.g1 I.ni (schedule vk (Features.of I.render))
      ((stagesOf E.g1 P.g₁ H p vk).program.Tacc H E.g1 params)
      (Meaning.Accepts A fmp W Pc H call) call.calldata := by
  have hR := hG.facts
  have hT := hG.typedFacts hd
  have h1 := part1_of_halves E.g1 I.ni _ _ _
    (goodPath_gen hR hT hc hP hH (openShape_of_plan hG.assembled.plan) fmp call.value c
      (fun inst ms hn hk => entry hG.assembled hl hd hc Pc fmp call.value hfmp inst ms hn hk)
      (fun _ _ _ _ => openW_gen hG hR hT hd hc hP hH _))
    (garbage_gen hG hR hT hl hc hP hH fmp call.value) call.calldata
  unfold Meaning.Accepts
  rw [← runOn_call]
  exact h1

end

/-- **What event A1 is, for the certified generator.**

    In words: let the generator accept the input `I`, and let the setting be faithful to it. Take
    `I.ni` public inputs, a list `ms` of messages of the kinds that the key fixes, and the results
    `tr`, `alg` of the first half of the Rust run on their bytes. If the challenge `x` is not in the
    domain, then the Rust verifier's linearization panics if and only if, for some lookup of the key
    and some of its inputs `f`, `f(x) + beta = 0`.

    Why it is here: `Reference.LookupZeroDenominator` (A1) says "the linearization panics", which
    is exact and does not say why. This theorem says why, in terms of the key and of the values that
    the proof carries. So a reader need not take the event's name on trust.

    Not said: anything when `x` is in the domain; there the contract rejects before the lookups, and
    `SoundDespiteFailures` needs nothing. Nor anything about proof bytes that end inside the opening
    proof; the contract's calldata always has the full length.

    Strategy: the typed reads exist (`transcript_total`) and are those of the Rust run (`mirror`);
    `x` outside the domain gives the Lagrange values (`lagrange_none`); then
    `linearize_panics_iff`. -/
theorem linearize_panics_iff_gen {S : Setting} {H : Halo2.Hash} {I : GenInput} {A : Artifacts}
    {Pc : Precompiles} (hgen : Midfall.gen H I = .ok A) (hS : S.Faithful I Pc)
    {inst : Array (Fr r)} {ms : List (Msg (Fr r) S.G₁)} (hn : inst.size = I.ni)
    (hk : ms.map Msg.slot = schedule S.vk (Features.of I.render))
    {tr : VerifierTrace (Fr r) S.G₁} {alg : Verifier.AlgebraRead (Fr r) S.G₁} {t₁ : Transcript}
    (hrun : runUpToAlgebra S.E H (Features.of I.render) S.vk inst (msgsWire S.E ms) =
      .ok ((tr, alg), t₁)) (hx : alg.x ^ S.vk.n ≠ 1) :
    (∃ site, linearizeAt S.E (Features.of I.render) S.vk inst tr alg = .error (.panic site)) ↔
      SomeDenominatorZero S.vk tr alg := by
  obtain ⟨z, p, c, Q, codehash, hG⟩ := assembled_of_gen hgen
  have hT := hG.typedFacts hS.input
  have hf := agreesFacts_gen hG.facts hT hS.codec
  obtain ⟨rd, hrd⟩ :=
    transcript_total (H := H) S.E.g1 hf.fit S.vk.transcriptRepr inst ms hf.kinds hk
  have h1 := mirror hf.codec hf.key inst (hn ▸ hf.ni) hf.cut ms rd tr alg t₁ hrd hrun
  cases hl : lagrangeT p S.vk inst rd with
  | none => exact absurd ((lagrange_none hG.assembled.plan hS.input.key h1).mp hl) hx
  | some lg =>
    exact linearize_panics_iff
      { encoded := ⟨_, hT.encoded⟩, key := hT.trace, weight := hT.weight,
        delta := hS.constants.delta, first := h1, lagrange := hl, planned := hT.planned }

/-- **The six parts for the certified generator.** -/
theorem gen_algebraParts : AlgebraParts Midfall.gen := by
  intro G₁ G₂ Gₜ _ _ _ _ _ _ _ _ _ P E c₂ vk params product H I A fmp W Pc call hgen hl hE hrc
    hd hc hP hH hfmp
  obtain ⟨z, p, c, Q, codehash, hG⟩ := assembled_of_gen hgen
  have hR := hG.facts
  have hT := hG.typedFacts hd
  have hA := agrees_gen hG hR hT hE hrc hd hc
  have hr : r ≤ 2 ^ 256 := by decide
  refine ⟨schedule vk (Features.of I.render), scheduleCut vk (Features.of I.render),
    (stagesOf E.g1 P.g₁ H p vk).program.Tacc H E.g1 params,
    schedRead_schedule hE H hT.pointSets, schedWire_schedule hE hr hc H _ vk,
    schedPrefix_schedule hr hc H _ vk, part1_gen hG hl hd hc hP hH fmp hfmp call,
    part2Sound_of_agrees E H _ params vk I.ni _ _ _ hA,
    part2Complete_of_agrees E H _ params vk I.ni _ _ _ hA⟩

/-- **The algebra bridge for the certified generator** (`Statements.Algebra Midfall.gen`).

    In words: under the hypotheses of `Statements.Algebra`, and outside the three excluded events,
    the meaning of the code that `Midfall.gen` prints accepts a call exactly when the Reference
    accepts its calldata. -/
theorem gen_algebra : Statements.Algebra Midfall.gen := algebra_of_parts gen_algebraParts

end Midfall.Proofs.Algebra
