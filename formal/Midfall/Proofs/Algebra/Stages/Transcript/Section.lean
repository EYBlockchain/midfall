import Midfall.Proofs.Algebra.Stages.Transcript.Head
import Midfall.Proofs.Algebra.Stages.Transcript.Parts
import Midfall.Proofs.Algebra.Stages.Transcript.Names
import Midfall.Proofs.Algebra.Stages.Transcript.Kinds

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Section: the transcript section computes `transcriptT`

## Purpose
The statement of stage 2 about the contract: on the encoding of public inputs and messages of the
plan's kinds, the transcript section ends normally, and every point, evaluation and challenge that
the typed transcript has is in memory where the later sections look for it.
Layer: algebra (SPEC §10), part 1.

## Main definitions
None: `RepIn`, `RepReads` and `transcriptW` are in `Midfall.Proofs.Algebra.Stages.TranscriptRel`.

## Main statements
* `transcript_refines`: **the transcript section computes the typed transcript**.

## Proof strategy
The section is five parts in sequence (`transcript_code`), and so is the typed walk. The public data
(`head_walk`), the walk up to `y`, up to the last evaluation, and the opening's reads (`trace_walk`,
`algebra_walk`, `open_walk`), the closing checks (`close_walk`): each from the cut where the one
before ended. What a part left stays (`parts_stable`), and together they say `RepReads` by name
(`repReads_of_parts`). The typed walk has a value because the messages have the plan's kinds
(`transcriptT_isSome`).

## Assumptions
None beyond the three standard axioms. Hypotheses: that `keccak256` is the hash, the laws of the
point codec, a calldata below `2^256` bytes, the helper functions of the main block, and that the
plan has a list of challenges for each phase.

## Not covered
* Calldata that is not an encoding of messages of the plan's kinds: `Stages/Garbage/`.
* That the typed transcript is the Reference's: `mirror` (`Stages/TranscriptV.lean`).

## References
docs/STAGES.md §2 and §3; template `templates/partials/verifier/TranscriptProofParser.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan)

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv} {p : Plan}

/-- **The transcript section computes `transcriptT`.**

    In words: at the entry the flags are set, the calldata encodes the public inputs and messages of
    the plan's kinds, and the key's digest is in place. Then the section ends normally with the
    flags set; every point, evaluation and challenge is where `RepReads` says; and only slots of
    `transcriptW` have changed. No rejection occurs: on these messages the typed walk has a value.

    Hypotheses on the context: the helper functions (`transcriptHelpers_main`), `keccak256` is the
    hash, a calldata below `2^256` bytes (`Call.size_lt`), the codec's laws (hypothesis of
    `Statements.Algebra`). On the plan: `PhasesFit` (`phasesFit_of`). No precompile is called, so
    the oracle is arbitrary.

    Not said: what happens on calldata that is not such an encoding (`Stages/Garbage/`).

    Used by the chain of the sections (`goodPath_gen`, `Stages/Glue/ChainGen.lean`). -/
theorem transcript_refines (ω : Oracle) (hh : TranscriptHelpers C p.transcript.transcriptMptr)
    (hk : KeccakIs env H) (hc : G1CodecLaws g1) (hcd : env.calldata.length < 2 ^ 256)
    (hp : PhasesFit p) (digest : Fr r) :
    Refines (transcriptW p) (RepIn g1 env p digest) (RepReads g1 env p)
      (fun a => transcriptT g1 H p digest a.1 a.2)
      (semL C env ω (toACodeL (transcriptPC p.transcript))) := by
  intro ⟨inst, ms⟩ V σ hV hin
  obtain ⟨hcdeq, hsz, hkinds, hdig⟩ := hin
  dsimp only at hcdeq hsz hkinds ⊢
  obtain ⟨hlen, hpl, hbytes, hinst⟩ := calldata_parts hc p inst ms hsz hkinds hcdeq
  have cx : TrCtx g1 H C env p.transcript :=
    ⟨hh, hk, hc, by rw [hlen] at hcd; exact hcd, rfl⟩
  obtain ⟨rd, hrd⟩ := Option.isSome_iff_exists.mp
    ((transcriptT_isSome (g1 := g1) (H := H) hp digest inst ms).mpr hkinds)
  rw [hrd]
  -- the typed walk, cut into its parts
  unfold transcriptT at hrd
  obtain ⟨⟨a, s₃⟩, hfirst, hrd⟩ := Option.bind_eq_some_iff.mp hrd
  obtain ⟨⟨b, s₄⟩, hopen, hrd⟩ := Option.bind_eq_some_iff.mp hrd
  dsimp only at hopen hrd
  have hrest : s₄.rest = [] := by
    by_contra hne
    rw [ite_eq_right (by simpa using hne)] at hrd
    cases hrd
  rw [ite_eq_left (by simpa using hrest)] at hrd
  cases hrd
  unfold firstT at hfirst
  rw [StateT.run_bind] at hfirst
  obtain ⟨⟨⟨⟩, s₁⟩, hhead, hbody⟩ := Option.bind_eq_some_iff.mp hfirst
  unfold bodyT at hbody
  rw [StateT.run_bind] at hbody
  obtain ⟨⟨t, s₂⟩, htrace, halg⟩ := Option.bind_eq_some_iff.mp hbody
  -- the code, part by part
  obtain ⟨s, V₁, σ₁, hs, hm₁, hw₁, hf₁⟩ := head_walk cx ω digest inst ms V σ hV hdig hsz hinst
    (by rw [hpl]; rfl) (by rw [hpl]; exact hbytes)
  rw [hhead] at hs
  cases hs
  obtain ⟨V₂, σ₂, hm₂, ⟨hw₂, ho₂⟩, hf₂⟩ := trace_walk cx ω hp s₁ t s₂ V₁ σ₁ hw₁ htrace
  obtain ⟨V₃, σ₃, hm₃, ⟨hw₃, ho₃⟩, hf₃⟩ := algebra_walk cx ω t s₂ a s₃ V₂ σ₂ hw₂ halg
  have hB := ho₃ ((parts_stable hp t).1 σ₂ σ₃ hf₃ ho₂)
  obtain ⟨V₄, σ₄, hm₄, ⟨hw₄, ho₄⟩, hf₄⟩ := open_walk cx ω s₃ b s₄ V₃ σ₃ hw₃ hopen
  have hB' := (parts_stable hp a).2 σ₃ σ₄ hf₄ hB
  refine ⟨V₄, σ₄, ?_, ⟨hw₄.flags, repReads_of_parts hp a b σ₄ hB' (ho₄ hrest)⟩, ?_⟩
  · rw [transcript_code]
    simp only [semL_seqM, seqM, hm₁, hm₂, hm₃, hm₄]
    exact close_walk ω s₄ 5 V₄ σ₄ hw₄ hrest
  · intro k hk'
    have h : ∀ q : Prop, (q → TrW (6 + p.transcript.numInstances) k ∨ traceW p.transcript k ∨
        algebraW p.transcript k ∨ openW p.transcript k) → ¬ q :=
      fun q hq h => hk' (parts_writes hp k (hq h))
    rw [hf₄ k (h _ fun h => .inr (.inr (.inr h))), hf₃ k (h _ fun h => .inr (.inr (.inl h))),
      hf₂ k (h _ fun h => .inr (.inl h)), hf₁ k (h _ .inl)]

end Midfall.Proofs.Algebra.Stages
