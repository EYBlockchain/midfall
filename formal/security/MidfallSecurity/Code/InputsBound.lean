import MidfallSecurity.Code.Canonical
import MidfallSecurity.Abstract.Chain

/-!
# Code.InputsBound: the public inputs are bound by the hash chain (T12)

## Purpose
SECURITY-SPEC §7.8, claim T12 (`Statements.InputsBound digests`): two runs with the same chain
digests have the same public inputs and messages, or the hash has a collision. Layer: the code
properties of phase 6 (DELEGATION W6.5), on top of layer A's closed form of the chain
(`Abstract/Chain.lean`: `blocks`, `chainDigests`, `chainQueries`, `queriesOf`).

## Main definitions
* `runDigests`: the instantiation of `digests`, layer A's `chainDigests` of the run's blocks,
  in order (that they are the digests the Reference's transcript squeezes is layer A's
  `challenge_eq`, open).
* `boundRounds`: the rounds up to the last squeeze (`x4`), all but the final read of `pi`.

## Main statements
* `exists_collision`: every hash `Bytes → H256` has a collision (pigeonhole).
* `inputsBound`: T12 as frozen, for `runDigests`. **The statement is vacuous**: its collision
  disjunct holds of every hash, so `inputsBound_any` proves it for every `digests`, a constant
  one included. Chapter L-encoding §2.
* `inputsBound_queries`, the content the frozen statement was meant to have: if two runs on
  message lists of the key's schedule give the same digests, then their public inputs are equal
  and their messages are equal except the last one, or two of the chain's own hash inputs
  collide. No hypothesis on the sizes of the public inputs.
* `inputsBound_inst`: the public inputs alone, for any message lists (no schedule): equal
  digests give equal inputs or a collision among the chain's inputs, when both arrays have
  fewer than `p` entries.
* `queriesOf_eq_of_dropLast`: the last message (the opening proof `pi`) enters no hash input,
  so "and the same messages" cannot be had: the conclusion `ms.dropLast` is sharp.
* `firstQuery_size_mod`: the first hash input fixes the number of public inputs modulo `p`,
  whatever the messages; the answer to the unequal-size question of SPEC §10.3, §10.7.

## Proof strategy
A digest list is the hash mapped over the list of hash inputs (`chainDigests_eq_map`), so equal
digests and no collision between the two runs' inputs give equal input lists
(`eq_of_map_eq_of_noCollision`). The hash inputs of a run are those of the chain started from the
head (key digest, identity commitment, number of inputs, the inputs) over the blocks of
`boundRounds` (`queriesOf_eq`): the final round absorbs `pi` and squeezes nothing. On equal input
lists, an induction on the rounds (`chainQueries_inj`) gives equal starting states and equal
blocks: at a round that squeezes, the hash input is the state followed by the block, the block's
size is fixed by the slots, and a right split separates them; at a round that does not, the
state grows and the next round's split separates it. Then `head_inj` gives the inputs and layer
A's `blocks_go_inj` the messages.

## Assumptions
`EnvOk` (the codec laws and `p ≤ 2^256`). Nothing about the hash: a collision is a disjunct.

## References
SECURITY-SPEC §3.3, §7.8 (T12), §10.3, §10.7; DELEGATION.md W6.5; chapter
`docs/security/L-encoding.md`. Rust: `proofs/src/plonk/verifier.rs:69-102` (key digest,
committed instance, instance length and values), `proofs/src/transcript/mod.rs:139-147`
(`squeeze_challenge`, `common`).
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The instantiation -/

/-- **The chain digests of a run**, the instantiation of T12's `digests`: layer A's
    `chainDigests` of the run's blocks from the empty state, the same list `Abs.challenges`
    reduces modulo `p` (so the challenges of the run are a function of it). That this is the
    Reference's own digest sequence is layer A's `challenge_eq` (M1, open). -/
def runDigests (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    List H256 :=
  chainDigests H ByteArray.empty (blocks E vk F inst ms)

/-! ### The frozen statement is vacuous -/

/-- **Every transcript hash has a collision**: `Bytes` is infinite and `H256 = BitVec 256` is
    finite, so no map from one to the other is injective. Used by `inputsBound_any`. -/
theorem exists_collision (H : Hash) : ∃ a b : Bytes, a ≠ b ∧ H a = H b := by
  -- Strategy: `Bytes` is infinite (the all-zero strings of each length are distinct) and
  -- `BitVec 256` is finite (it injects into `Fin (2^256)`); pigeonhole.
  have : Infinite Bytes :=
    Infinite.of_injective (fun n : ℕ => (ByteArray.mk (Array.replicate n 0) : Bytes))
      (fun a b h => by
        have := congrArg ByteArray.size h
        simpa [ByteArray.size] using this)
  have : Finite H256 :=
    Finite.of_injective (fun b : BitVec 256 => b.toFin) (fun _ _ h => BitVec.eq_of_toFin_eq h)
  exact Finite.exists_ne_map_eq_of_infinite H

/-- **T12 as frozen holds of every `digests`.**
    * In words: for any function `digests` whatsoever, `Statements.InputsBound digests` holds,
      because its last disjunct ("the hash has a collision somewhere") is true of every hash.
    * Hypotheses: none.
    * Does not say: anything about the chain. It is the evidence that the frozen statement is
      vacuous (chapter L-encoding §2); the content is `inputsBound_queries`.
    * Used by: `inputsBound`. -/
theorem inputsBound_any
    (digests : Hash → VerifierEnv p G₁ G₂ Gₜ → Features → VerifyingKey (Fr p) G₁ →
      Array (Fr p) → List (Msg (Fr p) G₁) → List H256) :
    Statements.InputsBound (P := P) digests :=
  fun _ H _ _ _ _ _ _ _ _ _ _ => Or.inr (exists_collision H)

/-- **T12** (`Statements.InputsBound`) for the chain's digests `runDigests`.
    * In words: as frozen: same number of inputs and same digests give the same inputs and
      messages, or `H` has a collision.
    * Hypotheses: those of the statement.
    * Does not say: anything: it holds of every `digests` (`inputsBound_any`). Read
      `inputsBound_queries` for what the chain does bind.
    * Used by: the assembly of `Statements.Code`. -/
theorem inputsBound : Statements.InputsBound (P := P) runDigests :=
  inputsBound_any runDigests

/-! ### The chain as a map over its hash inputs -/

/-- One round's digests are the hash of its inputs. Used by `chainDigests_eq_map`. -/
theorem squeezes_fst (H : Hash) (st : Bytes) (s : Nat) :
    (squeezes H st s).1 = (squeezeQueries H st s).map H := by
  -- Induction on the number of squeezes, the state general.
  induction s generalizing st with
  | zero => rfl
  | succ s ih => simp only [squeezes, squeezeQueries, List.map_cons, ih]

/-- **The digests are the hash mapped over the hash inputs**, round by round. Used by
    `inputsBound_queries`, `inputsBound_inst`. -/
theorem chainDigests_eq_map (H : Hash) (st : Bytes) (bs : List (Bytes × Nat)) :
    chainDigests H st bs = (chainQueries H st bs).map H := by
  -- Induction on the rounds, the state general; each round by `squeezes_fst`.
  induction bs generalizing st with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨b, s⟩ := r
    simp only [chainDigests, chainQueries, List.map_append, squeezes_fst, ih]

/-- Two lists with equal images under `H` are equal when `H` identifies no element of the first
    with a different element of the second. Used by `inputsBound_queries`, `inputsBound_inst`. -/
theorem eq_of_map_eq_of_noCollision (H : Hash) :
    ∀ (Q Q' : List Bytes), Q.map H = Q'.map H →
      (∀ a ∈ Q, ∀ b ∈ Q', H a = H b → a = b) → Q = Q'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by cases h
  | _ :: _, [], h, _ => by cases h
  | a :: Q, b :: Q', h, hn => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [hn a (by simp) b (by simp) h.1, eq_of_map_eq_of_noCollision H Q Q' h.2
      (fun x hx y hy => hn x (by simp [hx]) y (by simp [hy]))]

/-! ### Inverting the chain -/

/-- A round that squeezes nothing adds no hash input; in particular a final such round (the
    read of `pi`) is invisible to the hash. Used by `queriesOf_eq`. -/
theorem chainQueries_snoc_unsqueezed (H : Hash) (b : Bytes) :
    ∀ (st : Bytes) (X : List (Bytes × Nat)),
      chainQueries H st (X ++ [(b, 0)]) = chainQueries H st X
  | st, [] => by simp [chainQueries, squeezeQueries]
  | st, (c, s) :: X => by
    simp only [List.cons_append, chainQueries, chainQueries_snoc_unsqueezed H b _ X]

/-- **Equal hash inputs give equal states and blocks.**
    * In words: two chains, run over rounds of the same block sizes and squeeze counts whose last
      round squeezes, that feed the hash the same inputs, start from the same state and absorb
      the same blocks.
    * Hypotheses: `hshape`, the same block sizes and squeeze counts (it is what lets a hash input
      `state ++ block` be split); `hlast`, the last round squeezes (a block absorbed after the
      last squeeze is in no hash input, `chainQueries_snoc_unsqueezed`).
    * Does not say: anything about states of different rounds, nor about the digests (the hash
      may collide; that is the other disjunct of `inputsBound_queries`).
    * Used by: `inputsBound_queries`. -/
theorem chainQueries_inj (H : Hash) :
    ∀ (X X' : List (Bytes × Nat)) (st st' : Bytes),
      X.map (fun r => (r.1.size, r.2)) = X'.map (fun r => (r.1.size, r.2)) →
      (∃ L s, X.map Prod.snd = L ++ [s] ∧ 0 < s) →
      chainQueries H st X = chainQueries H st' X' → st = st' ∧ X = X'
  | [], _, _, _, _, ⟨L, s, hL, _⟩, _ => by simp at hL
  | _ :: _, [], _, _, hshape, _, _ => by cases hshape
  | (b, s) :: rest, (b', s') :: rest', st, st', hshape, ⟨L, t, hL, ht⟩, h => by
    -- Strategy: (1) read the shape of the head round; (2) if the round squeezes, its first hash
    -- input is `st ++ b`, split on the right (block sizes agree), and the rest of the inputs are
    -- those of the next rounds from one state; (3) if it does not, the next round's inputs start
    -- from `st ++ b`, and the induction hypothesis splits that state on the right. Induction on
    -- the rounds, with both states general.
    -- Step 1.
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hshape
    obtain ⟨⟨hsz, rfl⟩, hshape⟩ := hshape
    cases L with
    | nil =>
      -- The head round is the last one, and it squeezes.
      simp only [List.map_cons, List.nil_append, List.cons.injEq, List.map_eq_nil_iff] at hL
      obtain ⟨rfl, rfl⟩ := hL
      have hr' : rest' = [] := by
        cases rest' with
        | nil => rfl
        | cons _ _ => simp at hshape
      subst hr'
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
      simp only [chainQueries, squeezeQueries, List.cons_append, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := bytes_append_inj_right h.1 hsz
      exact ⟨h1, by rw [h2]⟩
    | cons l L =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hL
      obtain ⟨-, hL⟩ := hL
      cases s with
      | zero =>
        -- Step 3.
        simp only [chainQueries, squeezeQueries, squeezes, List.nil_append] at h
        obtain ⟨hst, hrest⟩ := chainQueries_inj H rest rest' _ _ hshape ⟨L, t, hL, ht⟩ h
        obtain ⟨h1, h2⟩ := bytes_append_inj_right hst hsz
        exact ⟨h1, by rw [h2, hrest]⟩
      | succ s =>
        -- Step 2.
        have h0 := h
        simp only [chainQueries, squeezeQueries, List.cons_append, List.cons.injEq] at h0
        obtain ⟨h1, h2⟩ := bytes_append_inj_right h0.1 hsz
        subst h1 h2
        simp only [chainQueries] at h
        obtain ⟨-, hrest⟩ := chainQueries_inj H rest rest' _ _ hshape ⟨L, t, hL, ht⟩
          (List.append_cancel_left h)
        exact ⟨rfl, by rw [hrest]⟩

/-! ### The blocks of a run -/

/-- The blocks of a concatenation of rounds: those of the first rounds, then those of the
    others over the messages left. Used by `queriesOf_eq`. -/
theorem blocks_go_append (E : VerifierEnv p G₁ G₂ Gₜ) :
    ∀ (rs₁ rs₂ : List (Nat × Nat)) (ms : List (Msg (Fr p) G₁)),
      blocks.go E (rs₁ ++ rs₂) ms =
        blocks.go E rs₁ ms ++ blocks.go E rs₂ (ms.drop (rs₁.map Prod.fst).sum)
  | [], _, _ => by simp [blocks.go]
  | (k, s) :: rs₁, rs₂, ms => by
    rw [List.cons_append, blocks_go_cons, blocks_go_cons, blocks_go_append E rs₁ rs₂,
      List.drop_drop]
    simp

/-- The blocks read only the messages the rounds count. Used by `queriesOf_eq_of_dropLast`. -/
theorem blocks_go_take (E : VerifierEnv p G₁ G₂ Gₜ) :
    ∀ (rs : List (Nat × Nat)) (ms : List (Msg (Fr p) G₁)),
      blocks.go E rs ms = blocks.go E rs (ms.take (rs.map Prod.fst).sum)
  | [], _ => by simp [blocks.go]
  | (k, s) :: rs, ms => by
    rw [blocks_go_cons, blocks_go_cons, blocks_go_take E rs (ms.drop k),
      blocks_go_take E rs ((ms.take ((k, s) :: rs |>.map Prod.fst).sum).drop k)]
    simp [List.take_take, List.drop_take]

/-- Each round gives one block with the round's squeeze count. Used by `inputsBound_queries`,
    `inputsBound_inst`. -/
theorem blocks_go_snd (E : VerifierEnv p G₁ G₂ Gₜ) :
    ∀ (rs : List (Nat × Nat)) (ms : List (Msg (Fr p) G₁)),
      (blocks.go E rs ms).map Prod.snd = rs.map Prod.snd
  | [], _ => by simp [blocks.go]
  | (k, s) :: rs, ms => by
    rw [blocks_go_cons, List.map_cons, blocks_go_snd E rs, List.map_cons]

/-- Two message lists of one slot pattern give blocks of the same sizes (the size of a block is
    128 bytes per point and 32 per scalar). Used by `inputsBound_queries`. -/
theorem blocks_go_shape (E : VerifierEnv p G₁ G₂ Gₜ) (hc : Midfall.Assumptions.G1CodecLaws E.g1) :
    ∀ (rs : List (Nat × Nat)) (ms ms' : List (Msg (Fr p) G₁)), ms.map Msg.slot = ms'.map Msg.slot →
      (blocks.go E rs ms).map (fun r => (r.1.size, r.2)) =
        (blocks.go E rs ms').map (fun r => (r.1.size, r.2))
  | [], _, _, _ => by simp [blocks.go]
  | (k, s) :: rs, ms, ms', hs => by
    rw [blocks_go_cons, blocks_go_cons, List.map_cons, List.map_cons,
      blocks_go_shape E hc rs (ms.drop k) (ms'.drop k) (by rw [List.map_drop, List.map_drop, hs]),
      encodeContractProof_size E.g1 hc, encodeContractProof_size E.g1 hc, List.map_take,
      List.map_take, hs]

/-- **The rounds up to the last squeeze**: every round but the final read of `pi`. -/
def boundRounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (Nat × Nat) :=
  (rounds vk F).dropLast

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- The rounds are `boundRounds` and then the read of `pi`, one message, no squeeze. -/
theorem rounds_eq (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    rounds vk F = boundRounds vk F ++ [(1, 0)] := by
  -- `dropLast ++ [getLast]` is the list; the last round of `rounds` is `(1, 0)`.
  conv_lhs => rw [← List.dropLast_append_getLast (l := rounds vk F) (by simp [rounds])]
  simp [rounds, boundRounds]

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- The last of `boundRounds` (the round of `x4`) squeezes once. -/
theorem boundRounds_snd (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ∃ L, (boundRounds vk F).map Prod.snd = L ++ [1] :=
  ⟨(vk.cs.phases.map (fun ph => ((phaseColumns vk.cs ph).length, phaseChallenges vk.cs ph))).map
      Prod.snd ++ [1, 2, 1, 1, 1, 2, 1], by
    rw [boundRounds, rounds, List.dropLast_append_of_ne_nil (by simp)]
    simp⟩

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- `boundRounds` counts every scheduled message but the last. -/
theorem boundRounds_sum (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ((boundRounds vk F).map Prod.fst).sum + 1 = (schedule vk F).length := by
  rw [← rounds_sum vk F, rounds_eq vk F]
  simp

/-- **The hash inputs of a run, from the head**: the chain started from the head over the
    blocks of `rounds`. Used by `queriesOf_eq` and `inputsBound_inst`. -/
theorem queriesOf_eq_head (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    queriesOf H E vk F inst ms = chainQueries H (head E vk inst) (blocks.go E (rounds vk F) ms) := by
  -- The head is joined to the first block; from the empty state that is the head as the state.
  have key : ∀ L : List (Bytes × Nat),
      chainQueries H ByteArray.empty (match L with
        | [] => []
        | (b, s) :: rest => (head E vk inst ++ b, s) :: rest) = chainQueries H (head E vk inst) L
    | [] => by simp only [chainQueries]
    | (b, s) :: rest => by simp only [chainQueries, ByteArray.empty_append]
  exact key _

/-- **The hash inputs of a run** are those of the chain from the head over the blocks of
    `boundRounds`: the final round (`pi`) adds none. Used by `inputsBound_queries`,
    `queriesOf_eq_of_dropLast`. -/
theorem queriesOf_eq (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    queriesOf H E vk F inst ms =
      chainQueries H (head E vk inst) (blocks.go E (boundRounds vk F) ms) := by
  rw [queriesOf_eq_head, rounds_eq, blocks_go_append, blocks_go_cons]
  simp only [blocks.go]
  exact chainQueries_snoc_unsqueezed H _ _ _

/-- The encoding of `n` scalars has `32 n` bytes. Used by `head_inj` and `firstQuery_inst`. -/
theorem encode_fr_size (E : VerifierEnv p G₁ G₂ Gₜ) (l : List (Fr p)) :
    (encodeContractProof E.g1 (l.map Msg.fr)).size = 32 * l.length := by
  rw [encodeContractProof_size']
  simp [msgContractBytes, frToInputBE, natToBytesBE_size, Function.comp_def, List.map_const',
    List.sum_replicate, Nat.mul_comm]

/-- Scalar encodings of the same size determine the scalars. Used by `head_inj` and
    `firstQuery_inst`. -/
theorem encode_fr_inj (E : VerifierEnv p G₁ G₂ Gₜ) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : p ≤ 2 ^ 256) (inst inst' : Array (Fr p))
    (h : inst.toList.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty =
      inst'.toList.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty) : inst = inst' := by
  -- Strategy: both sides are contract encodings of scalar messages (`foldl_frToInputBE`); their
  -- sizes give the same count; `encodeContractProof_inj` inverts.
  rw [foldl_frToInputBE E, foldl_frToInputBE E] at h
  have hn : inst.toList.length = inst'.toList.length := by
    have := congrArg ByteArray.size h
    rw [encode_fr_size, encode_fr_size] at this
    omega
  have hl := encodeContractProof_inj E.g1 hc hp _ _
    (by simp [List.map_map, Function.comp_def, Msg.slot, List.map_const', hn])
    (congrArg Generator.bytesToNats h)
  exact Array.toList_inj.1 (List.map_injective_iff.2 (fun a b h => Msg.fr.inj h) hl)

/-- **The head determines the public inputs**, whatever their numbers: the key digest and the
    identity commitment are common and cancel, the length word is 32 bytes on both sides, and
    the encodings of the inputs left must then be of one size. Used by `inputsBound_queries`. -/
theorem head_inj (E : VerifierEnv p G₁ G₂ Gₜ) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : p ≤ 2 ^ 256) (vk : VerifyingKey (Fr p) G₁) (inst inst' : Array (Fr p))
    (h : head E vk inst = head E vk inst') : inst = inst' := by
  simp only [head, ByteArray.append_assoc] at h
  have h' := bytes_cancel_left (bytes_cancel_left h)
  obtain ⟨-, h2⟩ := bytes_append_inj h' (by simp [frToInputBE, natToBytesBE_size])
  exact encode_fr_inj E hc hp inst inst' h2

/-! ### T12, the content -/

/-- **T12 with the collision among the chain's own hash inputs.**
    * In words: if two runs of the verifier, on message lists of the key's schedule, give the
      same chain digests, then they have the same public inputs and the same messages except
      possibly the last one, or a hash input of one run and a different hash input of the other
      have the same digest.
    * Hypotheses: `EnvOk` (codec laws and `p ≤ 2^256`: the blocks are injective encodings);
      `hms`, `hms'`, both lists of the key's slots. Without them, a round of two messages can
      carry the identity point and the zero scalar in either order: both are 160 zero bytes
      (`toEip_one`), so the blocks, the hash inputs and the digests agree while the messages
      differ. There is no hypothesis on the sizes of the public inputs: equal hash inputs force
      equal heads, and the head's size is `192 + 32 n`.
    * Does not say: that the last message is bound (it is not, `queriesOf_eq_of_dropLast`);
      anything about the probability of the collision (layer G).
    * Used by: the chapter's proposed restatement of T12 (L-encoding §2). -/
theorem inputsBound_queries (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (hE : EnvOk E F) (inst inst' : Array (Fr p))
    (ms ms' : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) (hms' : ms'.map Msg.slot = schedule vk F)
    (h : runDigests H E F vk inst ms = runDigests H E F vk inst' ms') :
    (inst = inst' ∧ ms.dropLast = ms'.dropLast) ∨
      ∃ a ∈ queriesOf H E vk F inst ms, ∃ b ∈ queriesOf H E vk F inst' ms',
        a ≠ b ∧ H a = H b := by
  -- Strategy: (1) no collision gives equal hash-input lists (`chainDigests_eq_map`,
  -- `eq_of_map_eq_of_noCollision`); (2) `queriesOf_eq` and `chainQueries_inj` give equal heads
  -- and equal blocks over `boundRounds`; (3) `head_inj` gives the inputs, `blocks_go_inj` the
  -- first `|schedule| - 1` messages, which are `dropLast`.
  by_cases hcoll : ∃ a ∈ queriesOf H E vk F inst ms, ∃ b ∈ queriesOf H E vk F inst' ms',
      a ≠ b ∧ H a = H b
  · exact Or.inr hcoll
  left
  -- Step 1.
  have hQ : queriesOf H E vk F inst ms = queriesOf H E vk F inst' ms' := by
    refine eq_of_map_eq_of_noCollision H _ _ ?_ ?_
    · simpa only [runDigests, chainDigests_eq_map, queriesOf] using h
    · intro a ha b hb hab
      by_contra hne
      exact hcoll ⟨a, ha, b, hb, hne, hab⟩
  -- Step 2.
  have hs : ms.map Msg.slot = ms'.map Msg.slot := hms.trans hms'.symm
  rw [queriesOf_eq, queriesOf_eq] at hQ
  obtain ⟨L, hL⟩ := boundRounds_snd vk F
  obtain ⟨hh, hb⟩ := chainQueries_inj H _ _ _ _
    (blocks_go_shape E hE.codec _ ms ms' hs) ⟨L, 1, by rw [blocks_go_snd, hL], Nat.one_pos⟩ hQ
  -- Step 3.
  refine ⟨head_inj E hE.codec hE.small vk inst inst' hh, ?_⟩
  have ht := blocks_go_inj E hE.codec hE.small _ ms ms' hs hb
  have hsum := boundRounds_sum vk F
  have hl : ms.length - 1 = ((boundRounds vk F).map Prod.fst).sum := by
    rw [← List.length_map (f := Msg.slot), hms]; omega
  have hl' : ms'.length - 1 = ((boundRounds vk F).map Prod.fst).sum := by
    rw [← List.length_map (f := Msg.slot), hms']; omega
  rw [List.dropLast_eq_take, List.dropLast_eq_take, hl, hl', ht]

/-- **The last message is not bound.**
    * In words: two message lists of the key's schedule that agree except in the last message
      (the opening proof `pi`) give the same hash inputs, so the same digests, for every hash.
    * Hypotheses: both lists of the key's slots (so that the last round reads the last message).
    * Does not say: that such a run is accepted (the pairing check reads `pi`). It shows that the
      conclusion `ms.dropLast = ms'.dropLast` of `inputsBound_queries` cannot be strengthened to
      `ms = ms'`: for a hash with no collision among one run's own inputs, the frozen T12's
      conclusion with the collision taken among the chain's inputs is false.
    * Used by: the chapter (L-encoding §2). -/
theorem queriesOf_eq_of_dropLast (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms ms' : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) (hms' : ms'.map Msg.slot = schedule vk F)
    (hd : ms.dropLast = ms'.dropLast) :
    queriesOf H E vk F inst ms = queriesOf H E vk F inst ms' ∧
      runDigests H E F vk inst ms = runDigests H E F vk inst ms' := by
  -- Strategy: the hash inputs are a function of the blocks of `boundRounds`, which read only the
  -- first `|schedule| - 1` messages (`blocks_go_take`), which are `dropLast`.
  have hsum := boundRounds_sum vk F
  have ht : ms.take ((boundRounds vk F).map Prod.fst).sum =
      ms'.take ((boundRounds vk F).map Prod.fst).sum := by
    have hl : ms.length - 1 = ((boundRounds vk F).map Prod.fst).sum := by
      rw [← List.length_map (f := Msg.slot), hms]; omega
    have hl' : ms'.length - 1 = ((boundRounds vk F).map Prod.fst).sum := by
      rw [← List.length_map (f := Msg.slot), hms']; omega
    rw [← hl, ← List.dropLast_eq_take, hd, List.dropLast_eq_take, hl', hl]
  have hq : queriesOf H E vk F inst ms = queriesOf H E vk F inst ms' := by
    rw [queriesOf_eq, queriesOf_eq, blocks_go_take E _ ms, blocks_go_take E _ ms', ht]
  refine ⟨hq, ?_⟩
  simp only [runDigests, chainDigests_eq_map]
  exact congrArg (List.map H) hq

/-! ### The public inputs alone, and the unequal-size question -/

/-- The first hash input of a chain whose rounds include a squeeze is the starting state
    followed by some bytes. Used by `inputsBound_inst`. -/
theorem chainQueries_head (H : Hash) :
    ∀ (X : List (Bytes × Nat)) (st : Bytes), (∃ r ∈ X, 0 < r.2) →
      ∃ q rest, chainQueries H st X = (st ++ q) :: rest
  | [], _, ⟨_, hr, _⟩ => by cases hr
  | (b, s) :: X, st, ⟨r, hr, hs⟩ => by
    -- Strategy: a squeezing head round hashes `st ++ b` first; otherwise the next rounds start
    -- from `st ++ b`, and the induction hypothesis applies there.
    cases s with
    | zero =>
      have hX : ∃ r ∈ X, 0 < r.2 := by
        rcases List.mem_cons.1 hr with rfl | hr
        · exact absurd hs (Nat.lt_irrefl 0)
        · exact ⟨r, hr, hs⟩
      obtain ⟨q, rest, hq⟩ := chainQueries_head H X (st ++ b) hX
      exact ⟨b ++ q, rest, by simp only [chainQueries, squeezeQueries, squeezes,
        List.nil_append, hq, ByteArray.append_assoc]⟩
    | succ s => exact ⟨b, _, rfl⟩

/-- **The first hash input fixes the number of public inputs modulo `p`**, whatever the messages:
    the length word sits at bytes 160 to 191 of every run's first hash input, after the key digest
    and the identity commitment. This is the answer to the unequal-size question of SPEC §10.3,
    §10.7: the chain does absorb the length (`parseTrace`, `verifier.rs:96-102`), as a field
    element. Used by `inputsBound_inst`. -/
theorem firstQuery_size_mod (E : VerifierEnv p G₁ G₂ Gₜ) (hp : p ≤ 2 ^ 256)
    (vk : VerifyingKey (Fr p) G₁) (inst inst' : Array (Fr p)) (q q' : Bytes)
    (h : head E vk inst ++ q = head E vk inst' ++ q') : inst.size % p = inst'.size % p := by
  -- Strategy: cancel the common 160 bytes, split off the 32-byte length word, invert
  -- `natToBytesBE` (values below `p ≤ 2^256`), and read the cast modulo `p`.
  simp only [head, ByteArray.append_assoc] at h
  have h' := bytes_cancel_left (bytes_cancel_left h)
  obtain ⟨h1, -⟩ := bytes_append_inj h' (by simp [frToInputBE, natToBytesBE_size])
  have hv := natToBytesBE_32_inj (lt_of_lt_of_le (ZMod.val_lt _) hp)
    (lt_of_lt_of_le (ZMod.val_lt _) hp) h1
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).1 (ZMod.val_injective p hv)

/-- **The public inputs are bound, whatever the messages.**
    * In words: if two runs give the same chain digests and both have fewer than `p` public
      inputs, then the public inputs are the same, or a hash input of one run and a different
      hash input of the other have the same digest. The message lists are arbitrary: they need
      not follow the schedule, nor have the same pattern or length.
    * Hypotheses: `EnvOk` (scalars fit in 32 bytes; the scalar encoding is injective);
      `hn`, `hn'`, fewer than `p` inputs. Without them the length word, which is absorbed
      modulo `p`, cannot tell `n` from `n + p`; the inputs then still differ in length, so an
      alignment needs the rounds before the first squeeze to absorb `32·p` more message bytes in
      one run than in the other, hence at least `p/4` messages there; on a toy field it happens
      (chapter L-encoding §3, experiment D). For BLS12-381 `p > 2^254`, and a Rust length is a
      `usize`.
    * Does not say: anything about the messages (`inputsBound_queries`).
    * Used by: the chapter's proposed restatement of T12 (L-encoding §2). -/
theorem inputsBound_inst (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (hE : EnvOk E F) (inst inst' : Array (Fr p))
    (ms ms' : List (Msg (Fr p) G₁)) (hn : inst.size < p) (hn' : inst'.size < p)
    (h : runDigests H E F vk inst ms = runDigests H E F vk inst' ms') :
    inst = inst' ∨
      ∃ a ∈ queriesOf H E vk F inst ms, ∃ b ∈ queriesOf H E vk F inst' ms',
        a ≠ b ∧ H a = H b := by
  -- Strategy: (1) no collision gives equal hash-input lists, as in `inputsBound_queries`;
  -- (2) the first hash input of each run is its head followed by bytes (`queriesOf_eq_head`,
  -- `chainQueries_head`: the round of `θ` squeezes); (3) the length words agree modulo `p`
  -- (`firstQuery_size_mod`), so the sizes agree; (4) the encodings of the inputs then have one
  -- size and split off; `encode_fr_inj`.
  by_cases hcoll : ∃ a ∈ queriesOf H E vk F inst ms, ∃ b ∈ queriesOf H E vk F inst' ms',
      a ≠ b ∧ H a = H b
  · exact Or.inr hcoll
  left
  -- Step 1.
  have hQ : queriesOf H E vk F inst ms = queriesOf H E vk F inst' ms' := by
    refine eq_of_map_eq_of_noCollision H _ _ ?_ ?_
    · simpa only [runDigests, chainDigests_eq_map, queriesOf] using h
    · intro a ha b hb hab
      by_contra hne
      exact hcoll ⟨a, ha, b, hb, hne, hab⟩
  -- Step 2.
  have hsq : ∀ m : List (Msg (Fr p) G₁), ∃ r ∈ blocks.go E (rounds vk F) m, 0 < r.2 := by
    intro m
    have h1 : (1 : Nat) ∈ (blocks.go E (rounds vk F) m).map Prod.snd := by
      rw [blocks_go_snd]; simp [rounds]
    obtain ⟨r, hr, hr1⟩ := List.mem_map.1 h1
    exact ⟨r, hr, by omega⟩
  rw [queriesOf_eq_head, queriesOf_eq_head] at hQ
  obtain ⟨q, rest, hq⟩ := chainQueries_head H _ (head E vk inst) (hsq ms)
  obtain ⟨q', rest', hq'⟩ := chainQueries_head H _ (head E vk inst') (hsq ms')
  rw [hq, hq', List.cons.injEq] at hQ
  have h0 := hQ.1
  -- Step 3.
  have hsz : inst.size = inst'.size := by
    have := firstQuery_size_mod E hE.small vk inst inst' q q' h0
    rwa [Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt hn'] at this
  -- Step 4.
  simp only [head, ByteArray.append_assoc, hsz] at h0
  have h' := bytes_cancel_left (bytes_cancel_left (bytes_cancel_left h0))
  obtain ⟨h2, -⟩ := bytes_append_inj h' (by
    rw [foldl_frToInputBE E, foldl_frToInputBE E, encode_fr_size, encode_fr_size]
    simp [hsz])
  exact encode_fr_inj E hE.codec hE.small inst inst' h2

end Midfall.Security.Code
