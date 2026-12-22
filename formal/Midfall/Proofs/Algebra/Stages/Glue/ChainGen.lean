import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Glue.Agrees
import Midfall.Proofs.Algebra.Stages.Glue.ChainGood
import Midfall.Proofs.Algebra.Stages.Glue.Facts
import Midfall.Proofs.Algebra.Stages.Opening.Section
import Midfall.Proofs.Algebra.Stages.Transcript.Section

/-!
# Midfall.Proofs.Algebra.Stages.Glue.ChainGen: the good path for the generator's output

## Purpose
The chain of the sections, for the artifacts of a successful `gen`, and the facts that the
comparison with the Reference needs. The theorems of the groups W2, W6, W7 and WV of docs/STAGES.md
are applied here. Those of W1, W3 and W4, of the entry (WE) and of the shape of the opening are
named hypotheses; `Midfall/Proofs/Algebra/Main.lean` puts them in. Layer: algebra (SPEC §10),
part 1.

## Main definitions
* `OpenW`: the statements about the accumulator's check, the Lagrange block and the quotient block
  (W1, W3, W4), in one environment.

## Main statements
* `stepThms_gen`: the statements about the sections, from `OpenW` and the facts of `gen`.
* `chainFacts_gen`: the facts of the seams, from the facts of `gen`.
* `goodPath_gen`: **`GoodPath` for the generator's output**, from the entry fact, `OpenW` and the
  shape of the opening.
* `agreesFacts_gen`: the facts of the comparison's seams, from the facts of `gen`.

## Proof strategy
Application: `goodPath_of_sections` with `RunFacts`, `TypedFacts` (`Glue/Facts.lean`).

## Assumptions
None beyond the named hypotheses, which are all proved for a generated contract: `EntryFact` by
`entry` (`Stages/Entry/Main.lean`), `OpenW` by `openW_gen` (`Midfall/Proofs/Algebra/Main.lean`),
`OpenShape p` by `openShape_of_plan` (`Stages/OpeningRef/Shape.lean`).

## Not covered
`Garbage` (`Stages/Garbage/Accepted.lean`); the comparison statements (`VThms`, `Glue/Agrees.lean`).

## References
docs/STAGES.md §7; `Glue/OfGen.lean`, `Glue/Facts.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Reference.Schedule
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars Res semL toACodeL)
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientBlock)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **Three statements about the code**, in the context `C` and the environment `env`: the
    accumulator's check (W1), the Lagrange block (W3), the quotient block (W4). They are hypotheses
    of `goodPath_gen`; `openW_gen` (`Midfall/Proofs/Algebra/Main.lean`) proves them. -/
structure OpenW (g1 : G1Codec G₁) (gen : G₁) (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : Plan)
    (Q : QuotientBlock) (vk : VerifyingKey (Fr r) G₁) : Prop where
  /-- W1: `acc_refines` (`Stages/Accumulator/Refines.lean`). -/
  acc : RefinesIn (accW p) (fun inst _ => InstCd env p inst) (RepAcc g1 p)
    (accT g1 gen p vk) (semL C env ω (accC p))
  /-- W3: `lagrange_refines` (`Stages/Lagrange/Refines.lean`). -/
  lagrange : RefinesIn (lagrangeW p) (LagrIn env p vk) (RepLagr p)
    (fun a => lagrangeT p vk a.1 a.2)
    (semL C env ω (toACodeL (Midfall.Ir.lagrangePC p.lagrange (lagrangeSite p))))
  /-- W4: `quotient_refines` (`Stages/Quotient/Block.lean`). -/
  quotient : RefinesIn (quotW p) (QuotIn p) (RepQuot p)
    (fun a => some (quotientT p vk frDelta a.1 a.2))
    (semL C env ω [(Midfall.Ir.Qvm.quotientBlockPC Q.cfg Q.prog Q.parts).toACode])

variable {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {vk : VerifyingKey (Fr r) G₁}
  {params : ParamsVerifierKZG G₁ G₂} {product : Midfall.Yul.PairingProduct} {H : Halo2.Hash}
  {I : GenInput} {A : Artifacts} {p : Plan} {Q : QuotientBlock} {D : QSteps} {W : ExecEnv}
  {Pc : Precompiles}

/-- **The statements about the sections, for the generator's output**: four theorems applied, three
    from the hypothesis `ho` (`OpenW`). `cd` is the calldata of an encoding (`hlen`: it is shorter
    than `2^256`). -/
theorem stepThms_gen (hR : RunFacts I A p Q D) (hT : TypedFacts E c₂ I A p Q D vk params)
    (hc : G1CodecLaws E.g1) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds E.g1 c₂ product) (hO : OpenShape p) (v : U256) (cd : Bytes)
    (hlen : cd.data.toList.length < 2 ^ 256)
    (ho : OpenW E.g1 P.g₁ A.ctx (callEnv W H v cd) (.ordinary Pc) p Q vk) :
    StepThms E.g1 P.g₁ c₂ params H A.ctx (callEnv W H v cd) (.ordinary Pc) p Q vk where
  acc := ho.acc
  transcript := transcript_refines _ hR.transcriptHelpers (keccakIs_callEnv W H v cd) hc hlen
    hR.phases _
  lagrange := ho.lagrange
  quotient := ho.quotient
  opening := opening_refines A.ctx _ p hO vk _ hP hH hc hR.scalarInv hR.proofEnd _
  batch := batch_refines A.ctx _ H p hP hH hc (keccakIs_callEnv W H v cd) _
  verdict := verdict_refines A.ctx _ p params hP hH hc hT.g2Size hT.sG2Size hR.ecPairing _

/-- **The facts of the seams, for the generator's output**, on the calldata of an encoding. -/
theorem chainFacts_gen (hT : TypedFacts E c₂ I A p Q D vk params)
    (hc : G1CodecLaws E.g1) (v : U256) (cd : Bytes) :
    ChainFacts E.g1 P.g₁ H (callEnv W H v cd) p vk cd where
  calldata := rfl
  instCd := fun inst ms hn hk hcd => instCd_of_calldataOf hc inst ms hn hk hcd
  accSome := accT_isSome E.g1 P.g₁ p vk
  qEvals := transcriptT_qEvals E.g1 H p vk.transcriptRepr
  fixed := hT.fixed
  perm := hT.perm

/-- **The good path for the generator's output.**

    In words: for the artifacts of a successful `gen`, on the encoding of `I.ni` public inputs and
    messages of the scheduled kinds, the run of the generated code returns `true` exactly when the
    typed verdict of the plan's stages holds.

    Three hypotheses are theorems of other files: `hE`, the entry (`entry`); `hO`, the shape of the
    opening (`openShape_of_plan`); `ho`, the accumulator's check, the Lagrange block and the
    quotient block, on the calldata of an encoding (`openW_gen`). `gen_algebraParts`
    (`Midfall/Proofs/Algebra/Main.lean`) puts them in. The others are the facts of `gen` and the
    assumptions of `Statements.Algebra`. -/
theorem goodPath_gen (hR : RunFacts I A p Q D) (hT : TypedFacts E c₂ I A p Q D vk params)
    (hc : G1CodecLaws E.g1) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds E.g1 c₂ product) (hO : OpenShape p) (fmp v : U256) (c : QuotientCode)
    (hE : EntryFact E.g1 P.g₁ c₂ params A.ctx (.ordinary Pc) p Q vk c I.ni
      (schedule vk (Features.of I.render)) (callEnv W H v) (runOn A fmp W Pc H v))
    (ho : ∀ (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)), inst.size = I.ni →
      ms.map Msg.slot = schedule vk (Features.of I.render) →
      OpenW E.g1 P.g₁ A.ctx (callEnv W H v (calldataOf E.g1 ms (inst.toList.map frWord)))
        (.ordinary Pc) p Q vk) :
    GoodPath E.g1 I.ni (schedule vk (Features.of I.render))
      ((stagesOf E.g1 P.g₁ H p vk).program.Tacc H E.g1 params) (fun cd => Shell.Selects cd ∧
        ∃ w σ, runOn A fmp W Pc H v cd = .returned w σ ∧
          Midfall.Ir.Bytes.wordBytes w = abiTrue) := by
  refine goodPath_of_sections hE (fun inst ms hn hk => ?_)
    (fun inst ms _ _ => chainFacts_gen hT hc v _) hR.lagr
  refine stepThms_gen hR hT hc hP hH hO v _ ?_ (ho inst ms hn hk)
  have h := (calldata_parts (env := callEnv W H v (calldataOf E.g1 ms (inst.toList.map frWord)))
    hc p inst ms (hn.trans hR.numInstances.symm) (hk.trans hT.kinds.symm) rfl).1
  have hb := hR.calldataEnd
  change (calldataOf E.g1 ms (inst.toList.map frWord)).data.toList.length = _ at h
  omega

/-- **The facts of the comparison's seams, for the generator's output.** For `stageAgrees_of`. -/
theorem agreesFacts_gen (hR : RunFacts I A p Q D) (hT : TypedFacts E c₂ I A p Q D vk params)
    (hc : G1CodecLaws E.g1) : AgreesFacts E (Features.of I.render) p vk I.ni where
  codec := hc
  key := hT.trace
  fit := hR.phases
  kinds := hT.kinds
  ni := hR.numInstances ▸ hR.ni
  cut := hR.cut

end

end Midfall.Proofs.Algebra.Stages
