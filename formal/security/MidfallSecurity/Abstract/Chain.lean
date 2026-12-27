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
* Where it sits: imports `Abstract/Local` (and through it Core's `Challenges`); used by
  `Abstract/Accepts`, `Abstract/Refinement`.
* Main declarations: `rounds`, `blocks`, `chainDigests`, `chainQueries`, `Abs.challenges`,
  `queriesOf`, `squeezes_congr` [proved], `chainDigests_congr` [proved], `challenge_eq`,
  `verify_congr_of_queries`, `blocks_injective` [proved] (with `blocks_go_cons`,
  `blocks_go_inj`, `rounds_sum`).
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
  let user := scatterIndexed vk.cs.numChallenges (0 : Fr p) (userIdx.zip (cs.take nU))
  let r := cs.drop nU
  let x3raw := r.getD 8 0
  { user, θ := r.getD 0 0, β := r.getD 1 0, γ := r.getD 2 0, trash := r.getD 3 0,
    y := r.getD 4 0, x := r.getD 5 0, x1 := r.getD 6 0, x2 := r.getD 7 0,
    x3 := if F.truncatedChallenges then truncate E.field.numBits x3raw else x3raw,
    x4 := r.getD 9 0 }

/-- **In words.** Two hashes that agree on every input one round's squeezes feed them give the
    same digests and the same next state for that round. **Hypotheses.** `h`: agreement on
    `squeezeQueries H st s`. **Does not say** anything about other rounds. **Proof.** Induction
    on `s`, generalising the state. Used by `chainDigests_congr`. -/
theorem squeezes_congr (H H' : Hash) (st : Bytes) (s : Nat)
    (h : ∀ q ∈ squeezeQueries H st s, H q = H' q) : squeezes H st s = squeezes H' st s := by
  -- Strategy: (1) induct on `s` with the state general; (2) in the step the first query is `st`
  -- itself, so `H st = H' st`, and the rest of the queries are those of the recursive call.
  induction s generalizing st with
  | zero => rfl
  | succ s ih =>
    -- Step 2.
    have h0 : H st = H' st := h st (by simp [squeezeQueries])
    have hr : squeezes H (wordToBytesBE (H st)) s = squeezes H' (wordToBytesBE (H st)) s :=
      ih _ fun q hq => h q (by simp [squeezeQueries, hq])
    simp only [squeezes, ← h0, hr]

/-- **In words.** Two hashes that agree on every input the chain feeds them give the same
    digests. **Hypotheses.** `h`: agreement on the chain's own queries (computed with `H`).
    **Does not say** anything about the Reference run (that is `verify_congr_of_queries`).
    **Proof.** Induction on the rounds, then on the squeezes. -/
theorem chainDigests_congr (H H' : Hash) (st : Bytes) (bs : List (Bytes × Nat))
    (h : ∀ q ∈ chainQueries H st bs, H q = H' q) :
    chainDigests H st bs = chainDigests H' st bs := by
  -- Strategy: (1) induct on the rounds `bs`, generalising the state `st`; (2) per round, the
  -- squeezes agree by `squeezes_congr` on the round's own queries (the first part of
  -- `chainQueries`); (3) the next states then agree, and the induction hypothesis applies to the
  -- remaining queries.
  induction bs generalizing st with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨b, s⟩ := r
    -- Step 2.
    have hs : squeezes H (st ++ b) s = squeezes H' (st ++ b) s :=
      squeezes_congr H H' (st ++ b) s fun q hq => h q (by simp [chainQueries, hq])
    -- Step 3.
    have hrest := ih (squeezes H (st ++ b) s).2 fun q hq => h q (by simp [chainQueries, hq])
    simp only [chainDigests, ← hs, hrest]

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
    tr.challenges.toList = ch.user.toList ∧ tr.theta = ch.θ ∧ tr.beta = ch.β ∧ tr.gamma = ch.γ ∧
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

/-! ### Injectivity of the blocks -/

/-- One round of `blocks.go`: the round's bytes are the contract encoding
    (`encodeContractProof`, one `toEip` or `frToInputBE` per message) of its first `k` messages.
    Used by `blocks_go_inj` and `blocks_injective`. -/
theorem blocks_go_cons (E : VerifierEnv p G₁ G₂ Gₜ) (k s : Nat) (rs : List (Nat × Nat))
    (ms : List (Msg (Fr p) G₁)) :
    blocks.go E ((k, s) :: rs) ms =
      (encodeContractProof E.g1 (ms.take k), s) :: blocks.go E rs (ms.drop k) := by
  -- `msgInput` and `msgContractBytes` agree message by message, by definition.
  simp only [blocks.go]
  congr 2

/-- **In words.** Over any list of rounds, the bytes of `blocks.go` determine the messages they
    cover, among message lists of one slot shape. **Hypotheses.** The codec laws and
    `p ≤ 2^256` (`encodeContractProof_inj`); the same slots `hs`. **Does not say** anything about
    the messages past the total round length (they are not absorbed). **Proof.** Induction on the
    rounds; each round by `encodeContractProof_inj`, then `List.take_add`. -/
theorem blocks_go_inj (E : VerifierEnv p G₁ G₂ Gₜ) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : p ≤ 2 ^ 256) :
    ∀ (rs : List (Nat × Nat)) (ms ms' : List (Msg (Fr p) G₁)),
      ms.map Msg.slot = ms'.map Msg.slot → blocks.go E rs ms = blocks.go E rs ms' →
      ms.take (rs.map Prod.fst).sum = ms'.take (rs.map Prod.fst).sum
  | [], _, _, _, _ => by simp
  | (k, s) :: rs, ms, ms', hs, h => by
    -- Strategy: split the equal lists at the head; the head round's encodings are equal, so its
    -- messages are (same slots); the rest is the recursive call on the dropped lists.
    rw [blocks_go_cons, blocks_go_cons, List.cons.injEq, Prod.mk.injEq] at h
    have h1 : ms.take k = ms'.take k :=
      encodeContractProof_inj E.g1 hc hp _ _ (by rw [List.map_take, List.map_take, hs])
        (congrArg Generator.bytesToNats h.1.1)
    have h2 := blocks_go_inj E hc hp rs (ms.drop k) (ms'.drop k)
      (by rw [List.map_drop, List.map_drop, hs]) h.2
    simp only [List.map_cons, List.sum_cons, List.take_add, h1, h2]

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- **The rounds absorb every scheduled message**: their message counts add up to the length of
    the schedule. Used by `blocks_injective` (without it the last messages could be left out of
    the blocks). -/
theorem rounds_sum (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ((rounds vk F).map Prod.fst).sum = (schedule vk F).length := by
  -- Both sides are the same sum of counts, in the same order (`commitReads`, `evalReads`,
  -- `openReads`).
  simp [rounds, schedule, commitReads, evalReads, openReads, advicePhaseCounts, List.sum_map_add,
    Function.comp_def]
  omega

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- There is at least one round (the ten named ones), so the head has a block to join. -/
theorem rounds_ne_nil (vk : VerifyingKey (Fr p) G₁) (F : Features) : rounds vk F ≠ [] := by
  simp [rounds]

/-- The public inputs in the head are the contract encoding of the scalar messages `.fr v`. -/
theorem foldl_frToInputBE (E : VerifierEnv p G₁ G₂ Gₜ) (l : List (Fr p)) :
    l.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty =
      encodeContractProof E.g1 (l.map Msg.fr) := by
  rw [encodeContractProof, List.foldl_map]
  rfl

/-- A common prefix cancels from two equal byte arrays. -/
theorem bytes_cancel_left {a b c : Bytes} (h : a ++ b = a ++ c) : b = c := by
  apply bytesToNats_inj
  have := congrArg Generator.bytesToNats h
  rw [bytesToNats_append, bytesToNats_append] at this
  exact List.append_cancel_left this

/-- **In words.** For a fixed key, the blocks determine the public inputs and the messages.
    **Hypotheses.** `p ≤ 2^256` (scalar encoding injective), codec laws (`toEip` injective via
    `ofEip_toEip`), both lists of the scheduled kinds, both inputs of the same length (the
    length is absorbed only mod `p`). **Does not say** that digests determine blocks (collisions;
    layer G). **Proof.** Each block is a contract encoding (`blocks_go_cons`), the head's public
    inputs included; `encodeContractProof_inj` (fixed widths per slot, `natToBytesBE_32_inj`,
    `ofEip_toEip`) inverts each, and `rounds_sum` shows that every message is absorbed. -/
theorem blocks_injective (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (hE : EnvOk E F)
    (inst inst' : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) (hms' : ms'.map Msg.slot = schedule vk F)
    (hlen : inst.size = inst'.size)
    (h : blocks E vk F inst ms = blocks E vk F inst' ms') : inst = inst' ∧ ms = ms' := by
  -- Strategy: (1) the rounds are a first round `(k, s)` and the rest `rs`; (2) the first block
  -- is the head followed by the first `k` messages; with `hlen` the head's first three parts
  -- are equal, they cancel, and what is left is the contract encoding of the public inputs (as
  -- scalar messages) followed by the first `k` messages: `encodeContractProof_inj` gives both;
  -- (3) the other blocks give the next messages (`blocks_go_inj`); (4) the counts add up to the
  -- schedule's length (`rounds_sum`), which is the length of `ms` and of `ms'`.
  -- Step 1.
  obtain ⟨⟨k, s⟩, rs, hr⟩ := List.exists_cons_of_ne_nil (rounds_ne_nil vk F)
  have hs : ms.map Msg.slot = ms'.map Msg.slot := hms.trans hms'.symm
  simp only [blocks, hr, blocks_go_cons, List.cons.injEq, Prod.mk.injEq] at h
  obtain ⟨⟨h1, -⟩, h2⟩ := h
  -- Step 2.
  simp only [head, foldl_frToInputBE E, hlen, ByteArray.append_assoc] at h1
  have h1' := bytes_cancel_left (bytes_cancel_left (bytes_cancel_left h1))
  rw [← encodeContractProof_append, ← encodeContractProof_append] at h1'
  have hL := encodeContractProof_inj E.g1 hE.codec hE.small _ _
    (by simp only [List.map_append, List.map_map, List.map_take, hs]
        congr 1
        simp [Function.comp_def, Msg.slot, hlen]) (congrArg Generator.bytesToNats h1')
  obtain ⟨hi, hk⟩ := List.append_inj hL (by simp [hlen])
  have hi' : inst.toList = inst'.toList := List.map_injective_iff.2 (fun a b h => Msg.fr.inj h) hi
  -- Step 3.
  have h3 := blocks_go_inj E hE.codec hE.small rs (ms.drop k) (ms'.drop k)
    (by rw [List.map_drop, List.map_drop, hs]) h2
  -- Step 4.
  have hsum := rounds_sum vk F
  rw [hr, List.map_cons, List.sum_cons] at hsum
  have hl : ms.length = k + (rs.map Prod.fst).sum := by
    rw [hsum, ← hms, List.length_map]
  have hl' : ms'.length = k + (rs.map Prod.fst).sum := by
    rw [hsum, ← hms', List.length_map]
  refine ⟨Array.toList_inj.1 hi', ?_⟩
  rw [← List.take_length (l := ms), ← List.take_length (l := ms'), hl, hl', List.take_add,
    List.take_add, hk, h3]

end Midfall.Security.Abstract
