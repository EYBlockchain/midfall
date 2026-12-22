import Midfall.Gen.Plan.ProofLayout
import Midfall.Ir.Blocks.Transcript
import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Algebra.Stages.Transcript

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptRel: the store before, during and after the transcript

## Purpose
The relations between typed values and the machine's state with which the theorems about the
transcript's code (`Stages/Transcript/`) are stated, and the rule that composes its parts.
The later sections read `RepReads`: where every point, evaluation and challenge of the proof is.
Layer: algebra (SPEC §10), part 1.

## Main definitions
* `TranscriptHelpers`, `KeccakIs`: what the code needs of its context: the four helper functions,
  and that `keccak256` is the hash `H`.
* `RepIn`: **the entry of the section**. `RepReads`: **its end**.
* `transcriptW`: the slots it writes. `trTops`: how far it fills the transcript buffer.
* `AtBuf`, `AtWalk`: the state at a cut inside the section: the buffer holds the typed sponge's
  bytes, and the calldata from `proof_cptr` on is the encoding of the messages not yet read.
* `WalkStep`: **a piece of code does a step of the typed walk**, from one cut to the next.

## Main statements
* `datIx_theta`, `slotIx_word`: where the words after `THETA_MPTR` are in the region `data`.
* `WalkStep.bind`, `WalkStep.pure`, `WalkStep.imp`: the composition of steps.

## Proof strategy
Unfolding. A step says nothing about the case where the typed walk fails: on messages of the
planned kinds it does not fail (`transcriptT_isSome`, `Stages/Transcript/Kinds.lean`), and on others
the code reads bytes that are not the encoding of the message the typed walk expects.

## Assumptions
None.

## Not covered
The statements about the code: `Stages/Transcript/`, above all `transcript_refines` in
`Section.lean`.

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean` (the code); `Midfall/Gen/Plan/ProofLayout.lean`
(`comRef`); docs/STAGES.md §2 and §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir (Store Slot Vars Ctx UserPhase TranscriptPlan look dataIx)
open Midfall.Gen (Plan ProtocolPlan ThetaSlot VkSlot g1Bytes)

/-! ### The context -/

/-- **The helper functions that the section calls**, as the main block prints them
    (`MainPlan.helperParts`). `tm` is `TRANSCRIPT_MPTR`. -/
structure TranscriptHelpers (C : Ctx) (tm : ℕ) : Prop where
  /-- `transcript_init`. -/
  init : C.F.lookup "transcript_init" = some (Midfall.Ir.transcriptInitPF tm).sig.2
  /-- `common_word`. -/
  word : C.F.lookup "common_word" = some (Midfall.Ir.commonWordPF 0).sig.2
  /-- `common_uncompressed_g1`. -/
  g1 : C.F.lookup "common_uncompressed_g1" = some Midfall.Ir.g1Sig.2
  /-- `squeeze_to`. -/
  squeeze : C.F.lookup "squeeze_to" = some (Midfall.Ir.sqSig tm).2

/-- **The machine's `keccak256` is the hash `H`.** True of the environment of a call by definition
    (`callEnv`). -/
def KeccakIs (env : ExecEnv) (H : Halo2.Hash) : Prop :=
  ∀ b : Bytes, env.keccakOf b.data.toList = H b

/-! ### The entry and the end of the section -/

section Ends
variable {G : Type}

/-- **The entry of the transcript section.** `a` is the pair of the public inputs and the messages.

    In words: the calldata is the encoding of the public inputs and the messages; there are as many
    public inputs as the plan says; the messages have the kinds of the plan; and the first word of
    the key's payload is the digest of the key. Nothing else of memory is read. -/
structure RepIn [One G] (g1 : G1Codec G) (env : ExecEnv) (p : Plan) (digest : Fr r)
    (a : Array (Fr r) × List (Msg (Fr r) G)) (σ : Store) : Prop where
  /-- The calldata. -/
  calldata : env.calldata = (calldataOf g1 a.2 (a.1.toList.map frWord)).data.toList
  /-- The number of public inputs. -/
  size : a.1.size = p.ni
  /-- The kinds of the messages. -/
  kinds : a.2.map Msg.slot = planKinds p
  /-- The key's digest, `VK_DIGEST_MPTR`. -/
  digest : σ (.mem "vk" (VkSlot.word .digest)) = wd digest

/-- The word of the region `data` at the address `a`. -/
def datIx (p : Plan) (a : ℕ) : ℕ := dataIx p.layout.challengeMptr a

/-- The word of `data` at an address counted from `THETA_MPTR`. -/
theorem datIx_theta (p : Plan) (w : ℕ) :
    datIx p (p.layout.thetaMptr + 32 * w) = p.layout.userChallenges + w := by
  show (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * w -
    p.layout.challengeMptr) / 32 = _
  omega

/-- **The word of `data` of a slot counted from `THETA_MPTR`**: its number after the user
    challenges. -/
theorem slotIx_word (p : Plan) (s : Midfall.Gen.ThetaSlot) :
    slotIx p s = p.layout.userChallenges + s.word := datIx_theta p s.word

/-- **What the transcript section leaves**: where each component of the reads is.

    Points are in the 128-byte form. A commitment is where `comRef` says, which is by kind and not
    in reading order: the helpers of all lookups are together, before all running sums.
    The evaluations at `x3` stay in the calldata; memory has their position only. -/
structure RepReads [One G] (g1 : G1Codec G) (env : ExecEnv) (p : Plan) (rd : Reads (Fr r) G)
    (σ : Store) : Prop where
  /-- Every commitment of the proof, by name. -/
  coms : ∀ c ∈ p.protocol.commitments, ∀ a, Midfall.Gen.comRef p.layout p.protocol (some c) =
    .point a → RepPt g1 "data" (datIx p a) (rd.ptNamed p.protocol (.com c)) σ
  /-- The limbs of the quotient. -/
  limbs : ∀ i < p.protocol.limbs,
    RepPt g1 "data" (datIx p (p.layout.quotientLimbBase + g1Bytes * i))
      (rd.ptNamed p.protocol (.limb i)) σ
  /-- `F_COM_MPTR`. -/
  fCom : RepPt g1 "data" (slotIx p .fCom) (rd.ptNamed p.protocol .fCom) σ
  /-- `PI_MPTR`. -/
  pi : RepPt g1 "data" (slotIx p .pi) (rd.ptNamed p.protocol .pi) σ
  /-- The evaluations at `x`, in reading order, from `REVERSED_EVALS_MPTR` on. -/
  evals : ∀ i < p.protocol.evals.length,
    σ (.mem "data" (datIx p (p.evalPtr i))) = wd (rd.evals.getD i 0)
  /-- The challenges of the user phases, from `CHALLENGE_MPTR` on. -/
  user : ∀ i < p.layout.userChallenges, σ (.mem "data" i) = wd (rd.user.getD i 0)
  /-- `THETA_MPTR`. -/
  theta : σ (.mem "data" (slotIx p .theta)) = wd rd.theta
  /-- `BETA_MPTR`. -/
  beta : σ (.mem "data" (slotIx p .beta)) = wd rd.beta
  /-- `GAMMA_MPTR`. -/
  gamma : σ (.mem "data" (slotIx p .gamma)) = wd rd.gamma
  /-- `TRASH_CHALLENGE_MPTR`. -/
  trash : σ (.mem "data" (slotIx p .trash)) = wd rd.trash
  /-- `Y_MPTR`. -/
  y : σ (.mem "data" (slotIx p .y)) = wd rd.y
  /-- `X_MPTR`. -/
  x : σ (.mem "data" (slotIx p .x)) = wd rd.x
  /-- `X1_MPTR`: not cut, also when challenges are truncated. -/
  x1 : σ (.mem "data" (slotIx p .x1)) = wd rd.x1
  /-- `X2_MPTR`. -/
  x2 : σ (.mem "data" (slotIx p .x2)) = wd rd.x2
  /-- `X3_MPTR`: cut when challenges are truncated. -/
  x3 : σ (.mem "data" (slotIx p .x3)) = wd rd.x3
  /-- `X4_MPTR`: not cut. -/
  x4 : σ (.mem "data" (slotIx p .x4)) = wd rd.x4
  /-- `Q_EVAL_CPTR_MPTR`: the calldata position of the evaluations at `x3`. -/
  qCptr : σ (.mem "data" (datIx p (p.layout.window .qEvalCptr))) =
    BitVec.ofNat 256 p.layout.qEvalsCptr
  /-- The evaluations at `x3`, in the calldata. -/
  qEvals : ∀ i < p.sets.length,
    wordFrom env.calldata (p.layout.qEvalsCptr + 32 * i) = wd (rd.qEvals.getD i 0)

end Ends

/-! ### The slots written -/

/-- The words of the transcript buffer in use at the end of each phase, from word `tw` on. A phase
    without challenges does not empty the buffer. -/
def phaseTops : ℕ → List UserPhase → List ℕ
  | _, [] => []
  | tw, u :: rest => (tw + 4 * u.adviceCount) ::
      phaseTops (if u.numChallenges = 0 then tw + 4 * u.adviceCount else 1) rest

/-- **How far the transcript buffer is filled**, in words, at the end of each run between two
    squeezes: the key, the public inputs and the phases; the multiplicities; the products, helpers
    and running sums; the trash commitments; the limbs; the evaluations; `f_com`; the evaluations at
    `x3`; `pi`. -/
def trTops (tp : TranscriptPlan) : List ℕ :=
  (6 + tp.numInstances) :: phaseTops (6 + tp.numInstances) tp.userPhases ++
    [1 + 4 * tp.numLookups, 1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups),
     1 + 4 * tp.numTrashcans, 1 + 4 * tp.numQuotients, 1 + tp.numEvals, 5, 1 + tp.numPointSets]

/-- **The slots that the section writes**: the transcript buffer; the user phases' challenges and
    the ten named ones; `f_com` and `pi`; the position of the evaluations at `x3`; the evaluations
    and, right after them, the commitments and the limbs. -/
def transcriptW (p : Plan) (k : Slot) : Prop :=
  (∃ t ∈ trTops p.transcript, ∃ j < t, k = .mem "tr" j) ∨
    (∃ i < p.layout.userChallenges + 10, k = .mem "data" i) ∨
    (∃ j < 4, k = .mem "data" (slotIx p .fCom + j)) ∨
    (∃ j < 4, k = .mem "data" (slotIx p .pi + j)) ∨
    k = .mem "data" (datIx p (p.layout.window .qEvalCptr)) ∨
    ∃ i < p.layout.numEvals + 4 * p.layout.commitmentG1s,
      k = .mem "data" (datIx p p.layout.evalsMptr + i)

/-! ### Cuts inside the section -/

section Walk
variable {G : Type}

/-- **The buffer holds the typed sponge**: the flags; `buf_len` is behind word `w` of the
    transcript buffer; and the first `w` words are the bytes absorbed since the last squeeze. -/
structure AtBuf (tp : TranscriptPlan) (s : Sponge (Fr r) G) (w : ℕ) (V : Vars) (σ : Store) :
    Prop where
  /-- `success` is 1 and `r` is the modulus. -/
  flags : Flags V
  /-- The cursor of the buffer. -/
  buf : look V "buf_len" = some (BitVec.ofNat 256 (tp.transcriptMptr + 32 * w))
  /-- The absorbed bytes. -/
  state : Midfall.Ir.Bytes.wordsBytes (fun j => σ (.mem "tr" j)) w = s.state.data.toList

/-- **A cut of the walk through the proof**: the buffer holds the typed sponge, and the bytes from
    `proof_cptr` to the end of the proof are the encoding of the messages not yet read. So the
    cursor is determined by those messages. -/
structure AtWalk (g1 : G1Codec G) (env : ExecEnv) (tp : TranscriptPlan) (s : Sponge (Fr r) G)
    (w : ℕ) (V : Vars) (σ : Store) : Prop extends AtBuf tp s w V σ where
  /-- What is left of the proof fits in front of the number of public inputs. -/
  fits : (encodeContractProof g1 s.rest).size ≤ tp.numInstanceCptr
  /-- The cursor. -/
  cursor : look V "proof_cptr" =
    some (BitVec.ofNat 256 (tp.numInstanceCptr - (encodeContractProof g1 s.rest).size))
  /-- The bytes it points to. -/
  unread : (env.calldata.drop (tp.numInstanceCptr - (encodeContractProof g1 s.rest).size)).take
    (encodeContractProof g1 s.rest).size = (encodeContractProof g1 s.rest).data.toList

/-- **The piece of code `m` does the step `f` of the typed walk.**

    In words: start at a cut with `w` words in the buffer, and let the typed step have the result
    `a` and end in the sponge `s'`. Then the code ends normally at a cut with `w'` words, for `s'`;
    the store satisfies `O a s'`; and only slots in `W` have changed.

    `O` may look at `s'`, because the position of the evaluations at `x3` is known by how many
    messages are left.

    Not said: what the code does where the typed step has no result, and which new variables there
    are. -/
def WalkStep (g1 : G1Codec G) (env : ExecEnv) (tp : TranscriptPlan) {A : Type} (W : Slot → Prop)
    (f : SpongeM (Fr r) G A) (w w' : ℕ) (O : A → Sponge (Fr r) G → Store → Prop)
    (m : Meaning) : Prop :=
  ∀ s a s' V σ, AtWalk g1 env tp s w V σ → f.run s = some (a, s') →
    ∃ V' σ', m V σ = .next V' σ' ∧ AtWalk g1 env tp s' w' V' σ' ∧ O a s' σ' ∧
      ∀ k, ¬ W k → σ' k = σ k

variable {g1 : G1Codec G} {env : ExecEnv} {tp : TranscriptPlan} {A B : Type}

/-- **Two steps in a row.** The second must not write a slot that the first one's result is about
    (`Stable`). The result keeps the first step's sponge `s'` and the run of the second from it, so
    that a fact about `s'` can be read off the end. -/
theorem WalkStep.bind {W₁ W₂ : Slot → Prop} {f : SpongeM (Fr r) G A}
    {g : A → SpongeM (Fr r) G B} {w₁ w₂ w₃ : ℕ} {O₁ : A → Sponge (Fr r) G → Store → Prop}
    {O₂ : A → B → Sponge (Fr r) G → Store → Prop} {m₁ m₂ : Meaning}
    (h₁ : WalkStep g1 env tp W₁ f w₁ w₂ O₁ m₁)
    (h₂ : ∀ a, WalkStep g1 env tp W₂ (g a) w₂ w₃ (O₂ a) m₂) (hs : ∀ a s, Stable W₂ (O₁ a s)) :
    WalkStep g1 env tp (fun k => W₁ k ∨ W₂ k) (f >>= g) w₁ w₃
      (fun b s'' σ => ∃ a s', O₁ a s' σ ∧ O₂ a b s'' σ ∧ (g a).run s' = some (b, s''))
      (seqM m₁ m₂) := by
  intro s b s'' V σ hV hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨a, s'⟩, ha, hb⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨V', σ', hm, hV', hO, hf⟩ := h₁ s a s' V σ hV ha
  obtain ⟨V'', σ'', hm', hV'', hO', hf'⟩ := h₂ a s' b s'' V' σ' hV' hb
  refine ⟨V'', σ'', by simp only [seqM, hm, hm'], hV'', ⟨a, s', hs a s' σ' σ'' hf' hO, hO', hb⟩, ?_⟩
  exact fun k hk => (hf' k fun h => hk (.inr h)).trans (hf k fun h => hk (.inl h))

/-- No code: the step that returns a value. -/
theorem WalkStep.pure {W : Slot → Prop} {w : ℕ} (a : A) :
    WalkStep g1 env tp W (Pure.pure a) w w (fun b _ _ => b = a) Midfall.Ir.Res.next := by
  intro s b s' V σ hV hr
  cases hr
  exact ⟨V, σ, rfl, hV, rfl, fun _ _ => rfl⟩

/-- A weaker result, more slots. -/
theorem WalkStep.imp {W W' : Slot → Prop} {f : SpongeM (Fr r) G A} {w w' : ℕ}
    {O O' : A → Sponge (Fr r) G → Store → Prop} {m : Meaning}
    (h : WalkStep g1 env tp W f w w' O m) (hW : ∀ k, W k → W' k)
    (hO : ∀ a s σ, O a s σ → O' a s σ) : WalkStep g1 env tp W' f w w' O' m := by
  intro s a s' V σ hV hr
  obtain ⟨V', σ', hm, hV', hOa, hf⟩ := h s a s' V σ hV hr
  exact ⟨V', σ', hm, hV', hO a s' σ' hOa, fun k hk => hf k fun h => hk (hW k h)⟩

end Walk

end Midfall.Proofs.Algebra.Stages
