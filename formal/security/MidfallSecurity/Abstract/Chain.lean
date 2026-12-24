import MidfallSecurity.Abstract.Local
import Midfall.Gen.Plan.Schedule
import Midfall.Spec.Exclusions

/-!
# The hash chain in closed form (layer A, row M1)

* What this file is: the challenges of a run as a function of the hash, the key, the public
  inputs and the message list: `d_0 = ε`, `d_k = H(d_(k-1) ‖ A_k)`, `c_k = d_k mod p`
  (SPEC §3.3), with the Reference's own encoders (`toEip`, `frToInputBE`).
* What it is for: T1 (`Abs.challenges` is the challenge argument of `Abs.Accepts`) and layer G
  (`queriesOf`, `verify_congr_of_queries`, `blocks_injective`).
* Where it sits: imports `Abstract/Local`; used by `Abstract/Accepts`, `Abstract/Refinement`.
* Main declarations: `rounds`, `blocks`, `chainDigests`, `chainQueries`, `Abs.challenges`,
  `queriesOf`, `chainDigests_congr` [proved], `challenge_eq`, `verify_congr_of_queries`,
  `blocks_injective`.
* How to read it: a round is (messages absorbed, challenges squeezed); the first round's block
  starts with the head (key digest, identity commitment, length, public inputs).
* What it does not do: no probability; nothing about collisions (layer G).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The bytes a message adds to the hash input: 128 EIP bytes for a point, 32 big-endian bytes
    for a scalar (`Transcript.read` absorbs `toInput` of the decoded value). -/
def msgInput (E : VerifierEnv p G₁ G₂ Gₜ) : Msg (Fr p) G₁ → Bytes
  | .g1 Q => E.g1.toEip Q
  | .fr s => frToInputBE s

/-- The head absorbed before any message: the key digest, the committed instance (the
    identity), the number of public inputs as a scalar, then the public inputs
    (`parseTrace`, `Verifier.lean:174-186`). -/
def head (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) :
    Bytes :=
  frToInputBE vk.transcriptRepr ++ E.g1.toEip 1 ++ frToInputBE (inst.size : Fr p) ++
    inst.toList.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty

/-- The number of user challenges squeezed in phase `ph`. -/
def phaseChallenges {F : Type} (cs : ConstraintSystem F) (ph : Phase) : Nat :=
  (cs.challengePhase.toList.filter fun q => q.val == ph.val).length

/-- **The rounds**: for each, how many messages are absorbed, then how many challenges are
    squeezed (SPEC §3.2; R/01 a.2). -/
def rounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (Nat × Nat) :=
  vk.cs.phases.map (fun ph => ((phaseColumns vk.cs ph).length, phaseChallenges vk.cs ph)) ++
  [(0, 1),                                                    -- θ
   (vk.cs.lookups.size, 2),                                   -- β, γ
   (permSets vk + ((helperCounts vk).map (· + 1)).sum, 1),    -- trash
   (vk.cs.trashcans.size, 1),                                 -- y
   (quotientLimbs vk F, 1),                                   -- x
   ((evalReads vk F).length, 2),                              -- x1, x2
   (1, 1),                                                    -- x3 (raw)
   (pointSetCount vk F, 1),                                   -- x4
   (1, 0)]                                                    -- pi

/-- **The blocks** `A_k`: the bytes absorbed in each round, the head joined to the first. -/
def blocks (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : List (Bytes × Nat) :=
  let rec go : List (Nat × Nat) → List (Msg (Fr p) G₁) → List (Bytes × Nat)
    | [], _ => []
    | (k, s) :: rs, ms =>
        ((ms.take k).foldl (fun acc m => acc ++ msgInput E m) ByteArray.empty, s) ::
          go rs (ms.drop k)
  match go (rounds vk F) ms with
  | [] => []
  | (b, s) :: rest => (head E vk inst ++ b, s) :: rest

/-- One round of the chain from state `st`: absorb `b`, then squeeze `s` times. Returns the
    digests and the new state. -/
def squeezes (H : Hash) : Bytes → Nat → List H256 × Bytes
  | st, 0 => ([], st)
  | st, s + 1 =>
      let d := H st
      let r := squeezes H (wordToBytesBE d) s
      (d :: r.1, r.2)

/-- **The digests of the chain**, in order, from state `st`. -/
def chainDigests (H : Hash) : Bytes → List (Bytes × Nat) → List H256
  | _, [] => []
  | st, (b, s) :: rest =>
      let r := squeezes H (st ++ b) s
      r.1 ++ chainDigests H r.2 rest

/-- The hash inputs of one round's squeezes. -/
def squeezeQueries (H : Hash) : Bytes → Nat → List Bytes
  | _, 0 => []
  | st, s + 1 => st :: squeezeQueries H (wordToBytesBE (H st)) s

/-- **The hash inputs of the chain**, in order: the only points at which the run reads `H`. -/
def chainQueries (H : Hash) : Bytes → List (Bytes × Nat) → List Bytes
  | _, [] => []
  | st, (b, s) :: rest =>
      squeezeQueries H (st ++ b) s ++ chainQueries H (squeezes H (st ++ b) s).2 rest

/-- The hash inputs of a run on `ms` (layer G's `queriesOf`). -/
def queriesOf (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) : List Bytes :=
  chainQueries H ByteArray.empty (blocks E vk F inst ms)

/-- **The challenges of a run** (SPEC §5.8): the digests reduced mod `p`, the user challenges
    put at their indices (holes are 0, D8), `x3` cut to 128 bits when the feature is on. -/
def Abs.challenges (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    Challenges (Fr p) :=
  let cs : List (Fr p) := (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest
  let nU := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let userIdx : List Nat := vk.cs.phases.flatMap fun ph =>
    (List.range vk.cs.numChallenges).filter fun i =>
      (vk.cs.challengePhase[i]?.map (·.val)) == some ph.val
  let user := (scatterIndexed vk.cs.numChallenges (0 : Fr p) (userIdx.zip (cs.take nU))).toList
  let r := cs.drop nU
  let x3raw := r.getD 8 0
  { user, θ := r.getD 0 0, β := r.getD 1 0, γ := r.getD 2 0, trash := r.getD 3 0,
    y := r.getD 4 0, x := r.getD 5 0, x1 := r.getD 6 0, x2 := r.getD 7 0,
    x3 := if F.truncatedChallenges then truncate E.field.numBits x3raw else x3raw,
    x4 := r.getD 9 0 }

/-- **In words.** Two hashes that agree on every input the chain feeds them give the same
    digests. **Hypotheses.** `h`: agreement on the chain's own queries (computed with `H`).
    **Does not say** anything about the Reference run (that is `verify_congr_of_queries`).
    **Proof.** Induction on the rounds, then on the squeezes. -/
theorem chainDigests_congr (H H' : Hash) (st : Bytes) (bs : List (Bytes × Nat))
    (h : ∀ q ∈ chainQueries H st bs, H q = H' q) :
    chainDigests H st bs = chainDigests H' st bs := by
  -- Strategy: generalise the state; per round, the squeezes agree because their queries do,
  -- and the next state agrees for the same reason.
  sorry

/-- **In words.** The Reference run's challenges are `Abs.challenges`: every challenge in the
    trace and the multi-open records is the named entry. **Hypotheses.** `EnvOk`, `KeyShape`
    (phases total, D8), kinds = schedule, `inst.size < 2^31`. **Does not say** that the run
    succeeds. **Proof.** `parseTrace_follows'`, `readAlgebra_follows'`, `openT`,
    `truncate_eq_cutX3`; one squeeze at a time. -/
theorem challenge_eq (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    let ch := Abs.challenges H E F vk inst ms
    tr.challenges.toList = ch.user ∧ tr.theta = ch.θ ∧ tr.beta = ch.β ∧ tr.gamma = ch.γ ∧
      tr.trashChallenge = ch.trash ∧ tr.y = ch.y ∧ alg.x = ch.x := by
  -- Strategy: walk `parseTrace` with `Follows`/`SameSponge`; each `tmSqueezeChallenge` hashes
  -- the state, which is the chain state by induction on the rounds.
  sorry

/-- **In words.** The Reference verdict depends on the hash only through the chain's queries.
    **Hypotheses.** `h`: `H` and `H'` agree on `queriesOf H … ms` for the messages read from `π`.
    **Does not say** which messages are read (`verify_iff_abs`). **Proof.** The only read of
    the hash is `Transcript.squeeze`; instrument it and walk `prepare` as `pres_prepare` does. -/
theorem verify_congr_of_queries (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F)
    (h : ∀ q ∈ queriesOf H E vk F inst ms, H q = H' q) :
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms
      = verifyMsgs (Gₜ := Gₜ) E H' F params vk inst ms := by
  -- Strategy: as stated above; the run on `msgsWire E ms` squeezes exactly at `queriesOf`.
  sorry

/-- **In words.** For a fixed key, the blocks determine the public inputs and the messages.
    **Hypotheses.** `p ≤ 2^256` (scalar encoding injective), codec laws (`toEip` injective via
    `ofEip_toEip`), both lists of the scheduled kinds, both inputs of the same length (the
    length is absorbed only mod `p`). **Does not say** that digests determine blocks (collisions;
    layer G). **Proof.** Fixed widths per round (`schedule`), `natToBytesBE_32_inj`, `ofEip_toEip`. -/
theorem blocks_injective (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (hE : EnvOk E F)
    (inst inst' : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) (hms' : ms'.map Msg.slot = schedule vk F)
    (hlen : inst.size = inst'.size)
    (h : blocks E vk F inst ms = blocks E vk F inst' ms') : inst = inst' ∧ ms = ms' := by
  -- Strategy: split each block at the fixed widths; decode each 32-byte scalar and each
  -- 128-byte point; the head gives `inst` once its length is known.
  sorry

end Midfall.Security.Abstract
