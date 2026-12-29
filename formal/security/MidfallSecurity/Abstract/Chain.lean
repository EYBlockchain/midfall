import MidfallSecurity.Abstract.Local
import Midfall.Gen.Plan.Schedule
import Midfall.Spec.Exclusions
import Midfall.Proofs.Algebra.Stages.TranscriptV
import Midfall.Proofs.Algebra.Schedule.Layout
import Midfall.Proofs.Algebra.Stages.Entry.Kinds
import Midfall.Proofs.Algebra.Schedule.Opening
import Midfall.Proofs.Algebra.Schedule.PointSets
import Midfall.Proofs.ZeroSafe.Ties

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
open Midfall.Proofs.Algebra.Stages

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

/-! ### The typed walk and the closed-form chain -/

/-- The state of the chain after a list of blocks, from state `st`. -/
def chainEnd (H : Hash) : Bytes → List (Bytes × Nat) → Bytes
  | st, [] => st
  | st, (b, s) :: rest => chainEnd H (squeezes H (st ++ b) s).2 rest

/-- The field challenges of the chain, in order: each digest reduced modulo `p`. -/
def chainFields (H : Hash) : Bytes → List (Bytes × Nat) → List (Fr p)
  | _, [] => []
  | st, (b, s) :: rest =>
      (squeezes H (st ++ b) s).1.map frOfDigest ++ chainFields H (squeezes H (st ++ b) s).2 rest

/-- Appending the empty byte array on the right does nothing. -/
theorem bytes_append_empty (a : Bytes) : a ++ Bytes.empty = a := by
  apply ByteArray.ext
  simp [Bytes.empty]

/-- Appending the empty byte array on the left does nothing. -/
theorem bytes_empty_append (a : Bytes) : Bytes.empty ++ a = a := by
  apply ByteArray.ext
  simp [Bytes.empty]

/-- The chain processes concatenated block lists in order: the state after `l₁ ++ l₂` is the
    state after `l₁`, then `l₂`. -/
theorem chainEnd_append (H : Hash) (st : Bytes) (l₁ l₂ : List (Bytes × Nat)) :
    chainEnd H st (l₁ ++ l₂) = chainEnd H (chainEnd H st l₁) l₂ := by
  -- Strategy: induction on `l₁`, generalising the state; in the step, unfold one block both ways.
  induction l₁ generalizing st with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨b, s⟩ := r
    simp only [List.cons_append, chainEnd]
    exact ih (squeezes H (st ++ b) s).2

/-- The challenges of concatenated block lists are those of `l₁`, then those of `l₂`. -/
theorem chainFields_append (H : Hash) (st : Bytes) (l₁ l₂ : List (Bytes × Nat)) :
    chainFields (p := p) H st (l₁ ++ l₂) =
      chainFields (p := p) H st l₁ ++ chainFields (p := p) H (chainEnd H st l₁) l₂ := by
  -- Strategy: induction on `l₁`, generalising the state; in the step, push the append through
  -- list concatenation (`List.append_assoc`) using the previous lemma's state update.
  induction l₁ generalizing st with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨b, s⟩ := r
    simp only [List.cons_append, chainFields, chainEnd]
    rw [ih (squeezes H (st ++ b) s).2, List.append_assoc]

/-- `n` squeezes of the typed walk from state `st` are the chain's `squeezes`: the same fields
    (digests mod `p`) and the same next state. -/
theorem timesT_squeezeT_fields {G : Type} (H : Hash) :
    ∀ (s : Nat) (st : Bytes) (rest : List (Msg (Fr p) G)),
      (timesT (squeezeT (q := p) (G := G) H) s).run ⟨st, rest⟩ =
        some ((squeezes H st s).1.map frOfDigest,
          ⟨(squeezes H st s).2, rest⟩) := by
  -- Strategy: induction on the number of squeezes, generalising the state; the first squeeze is
  -- `frOfDigest (H st)` and replaces the state by `wordToBytesBE (H st)`.
  intro s
  induction s with
  | zero => intro st rest; simp [timesT, squeezes]
  | succ s ih =>
    intro st rest
    simp only [timesT]
    rw [StateT.run_bind]
    have h1 : (squeezeT (q := p) (G := G) H).run ⟨st, rest⟩ =
        some (frOfDigest (H st), ⟨wordToBytesBE (H st), rest⟩) := rfl
    rw [h1]
    change StateT.run (timesT (squeezeT (q := p) (G := G) H) s >>=
        fun l => pure (frOfDigest (H st) :: l)) ⟨wordToBytesBE (H st), rest⟩ = _
    rw [StateT.run_bind, ih (wordToBytesBE (H st)) rest]
    simp [StateT.run_pure, squeezes]

/-- Reading a list of points from messages of the form `Msg.g1 Q`: the typed walk consumes
    exactly those messages, returns the points, and appends their contract encoding. -/
theorem timesT_pointT_pts {G : Type} (g1 : G1Codec G) :
    ∀ (Qs : List G) (st : Bytes) (rest : List (Msg (Fr p) G)),
      (timesT (pointT (q := p) (G := G) g1) Qs.length).run ⟨st, Qs.map Msg.g1 ++ rest⟩ =
        some (Qs, ⟨st ++ encodeContractProof (p := p) g1 (Qs.map Msg.g1), rest⟩) := by
  -- Strategy: induction on `Qs`; `pointT` reads the first point and appends its EIP bytes, then
  -- the induction hypothesis reads the rest; `encodeContractProof_cons` and append associativity
  -- match the two states.
  intro Qs
  induction Qs with
  | nil =>
    intro st rest
    simp only [List.length_nil, List.map_nil, timesT]
    have he : encodeContractProof (p := p) g1 ([] : List (Msg (Fr p) G)) = Bytes.empty := rfl
    rw [he, bytes_append_empty]
    rfl
  | cons Q Qs ih =>
    intro st rest
    simp only [List.length_cons, timesT]
    rw [StateT.run_bind]
    have h1 : (pointT (q := p) (G := G) g1).run
        ⟨st, List.map Msg.g1 (Q :: Qs) ++ rest⟩ =
      some (Q, ⟨st ++ g1.toEip Q, (Qs.map Msg.g1) ++ rest⟩) := rfl
    rw [h1]
    change StateT.run (timesT (pointT (q := p) (G := G) g1) Qs.length >>=
        fun l => pure (Q :: l)) ⟨st ++ g1.toEip Q, Qs.map Msg.g1 ++ rest⟩ = _
    rw [StateT.run_bind, ih (st ++ g1.toEip Q) rest]
    simp [StateT.run_pure, List.map_cons, encodeContractProof_cons, ByteArray.append_assoc,
      msgContractBytes]

/-- Reading a list of scalars from messages of the form `Msg.fr x`: the typed walk consumes
    exactly those messages, returns the scalars, and appends their contract encoding. -/
theorem timesT_scalarT_frs {G : Type} (g1 : G1Codec G) :
    ∀ (xs : List (Fr p)) (st : Bytes) (rest : List (Msg (Fr p) G)),
      (timesT (scalarT (q := p) (G := G)) xs.length).run ⟨st, xs.map Msg.fr ++ rest⟩ =
        some (xs, ⟨st ++ encodeContractProof (p := p) g1 (xs.map Msg.fr), rest⟩) := by
  -- Strategy: as `timesT_pointT_pts`, with `scalarT` absorbing `frToInputBE`.
  intro xs
  induction xs with
  | nil =>
    intro st rest
    simp only [List.length_nil, List.map_nil, timesT]
    have he : encodeContractProof (p := p) g1 ([] : List (Msg (Fr p) G)) = Bytes.empty := rfl
    rw [he, bytes_append_empty]
    rfl
  | cons x xs ih =>
    intro st rest
    simp only [List.length_cons, timesT]
    rw [StateT.run_bind]
    have h1 : (scalarT (q := p) (G := G)).run
        ⟨st, List.map Msg.fr (x :: xs) ++ rest⟩ =
      some (x, ⟨st ++ frToInputBE x, (xs.map Msg.fr) ++ rest⟩) := rfl
    rw [h1]
    change StateT.run (timesT (scalarT (q := p) (G := G)) xs.length >>=
        fun l => pure (x :: l)) ⟨st ++ frToInputBE x, xs.map Msg.fr ++ rest⟩ = _
    rw [StateT.run_bind, ih (st ++ frToInputBE x) rest]
    simp [StateT.run_pure, List.map_cons, encodeContractProof_cons, ByteArray.append_assoc,
      msgContractBytes]

/-- A fold of `frToInputBE` appends from any starting byte array is the starting bytes followed
    by the fold from the empty array. -/
theorem foldl_frToInputBE_append (l : List (Fr p)) :
    ∀ a : Bytes, l.foldl (fun acc v => acc ++ frToInputBE v) a =
      a ++ l.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty := by
  -- Strategy: induction on the list, generalising the accumulator; in the step, use associativity
  -- of byte-array append and the fact that the empty array is a left unit.
  induction l with
  | nil => intro a; simp
  | cons v l ih =>
    intro a
    rw [List.foldl_cons, List.foldl_cons, ByteArray.empty_append, ih (a ++ frToInputBE v),
      ih (frToInputBE v), ByteArray.append_assoc]

/-- Absorbing a list of field elements one after the other appends their `frToInputBE` bytes in
    order. -/
theorem forM_absorb {G : Type} (l : List (Fr p)) :
    ∀ (st : Bytes) (rest : List (Msg (Fr p) G)),
      (l.forM fun v => absorbT (q := p) (G := G) (frToInputBE v)).run ⟨st, rest⟩ =
        some ((), ⟨st ++ l.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty, rest⟩) := by
  -- Strategy: induction on the public-input list; `forM` is a fold of `absorbT`, which appends.
  induction l with
  | nil => intro st rest; simp [List.forM, encodeContractProof, Bytes.empty, bytes_append_empty]
  | cons v l ih =>
    intro st rest
    change StateT.run (absorbT (q := p) (G := G) (frToInputBE v) >>=
      fun _ => l.forM fun v => absorbT (q := p) (G := G) (frToInputBE v))
      ⟨st, rest⟩ = _
    rw [StateT.run_bind]
    have h1 : (absorbT (q := p) (G := G) (frToInputBE v)).run ⟨st, rest⟩ =
        some ((), ⟨st ++ frToInputBE v, rest⟩) := rfl
    rw [h1]
    change StateT.run (l.forM fun v => absorbT (q := p) (G := G) (frToInputBE v))
      ⟨st ++ frToInputBE v, rest⟩ = _
    rw [ih (st ++ frToInputBE v) rest]
    simp only [Option.some.injEq, Prod.mk.injEq, Sponge.mk.injEq, true_and, and_true]
    rw [List.foldl_cons, ByteArray.empty_append, foldl_frToInputBE_append l (frToInputBE v),
      ByteArray.append_assoc]

/-- Absorbing bytes then continuing a typed computation appends the bytes to the state. -/
theorem absorbT_bind_run {G A : Type} (b : Bytes) (m : SpongeM (Fr p) G A)
    (st : Bytes) (rest : List (Msg (Fr p) G)) :
    (StateT.run (absorbT (q := p) (G := G) b >>= fun _ => m) ⟨st, rest⟩) =
      m.run ⟨st ++ b, rest⟩ := rfl

/-- The public data of the typed walk, absorbed from any state, is `st` followed by `head`. -/
theorem headT_run_eq_head (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) :
    ∀ (st : Bytes) (rest : List (Msg (Fr p) G₁)),
      (headT (q := p) E.g1 vk.transcriptRepr inst).run ⟨st, rest⟩ =
        some ((), ⟨st ++ head E vk inst, rest⟩) := by
  -- Strategy: unfold `headT`, push the three absorb steps and the public-input loop through the
  -- state (`absorbT_bind_run`, `forM_absorb`), then fold with append associativity.
  intro st rest
  unfold headT
  rw [absorbT_bind_run, absorbT_bind_run, absorbT_bind_run]
  rw [forM_absorb (G := G₁) inst.toList (st ++ frToInputBE vk.transcriptRepr ++
    E.g1.toEip 1 ++ frToInputBE (inst.size : Fr p)) rest]
  simp only [head, ByteArray.append_assoc]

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

/-- **The evaluations of the key's own plan are the evaluations of the schedule**, under
    `CountsAgree` (copied from `Entry.evals_length` for the key's plan). -/
theorem evals_length_ofKey (vk : VerifyingKey (Fr p) G₁) (F : Features) (hcnt : CountsAgree vk F) :
    (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length = (evalReads vk F).length := by
  -- Strategy: `evalReads_eq` makes the schedule side `evalCount`; then the proof is
  -- `Entry.evals_length` for the plan of the key.
  rw [evalReads_eq]
  simp only [scalars, List.length_replicate]
  obtain ⟨c1, c2, -⟩ := hcnt
  unfold Midfall.Gen.ProtocolPlan.evals evalCount
  rw [c1, c2]
  simp only [List.length_append, List.length_map, List.length_range,
    Midfall.Proofs.Algebra.Stages.Entry.permEvals_length,
    Midfall.Proofs.Algebra.Stages.Entry.lookupEvals_length]
  have h1 : (Midfall.Gen.ProtocolPlan.ofKey vk F).instanceQueries.length =
      committedInstanceEvals vk F := by
    show ((Midfall.Gen.queryKeys vk.cs.instanceQueries).filter _).length = _
    unfold Midfall.Gen.queryKeys committedInstanceEvals committedColumns
    rw [List.filter_map, List.length_map]
    rfl
  have h2 : (Midfall.Gen.ProtocolPlan.ofKey vk F).adviceQueries.length =
      vk.cs.adviceQueries.size := by
    show (Midfall.Gen.queryKeys vk.cs.adviceQueries).length = _
    simp [Midfall.Gen.queryKeys]
  have h3 : (Midfall.Gen.ProtocolPlan.ofKey vk F).fixedQueries.length =
      openedFixedQueries vk := by
    show ((Midfall.Gen.queryKeys vk.cs.fixedQueries).filter _).length = _
    unfold Midfall.Gen.queryKeys openedFixedQueries
    rw [List.filter_map, List.length_map]
    rfl
  rw [h1, h2, h3]
  rfl

/-- The number of challenges of a phase is the length of the generator's list of challenge
    numbers for that phase, when the challenge-phase array has the recorded size. -/
theorem phaseChallenges_eq_gen_length {F : Type} (cs : ConstraintSystem F)
    (hs : cs.challengePhase.size = cs.numChallenges) (ph : Phase) :
    phaseChallenges cs ph = (Midfall.Gen.phaseChallenges cs ph).length := by
  -- Strategy: `phaseChallenges_eq` shows the generator's list is the first projection of the
  -- filtered `(index, phase)` zip; `map_snd_zip` turns counting the filtered zipped list into
  -- counting the filtered phase array.
  rw [phaseChallenges, ← List.countP_eq_length_filter]
  have hgen : (Midfall.Gen.phaseChallenges cs ph).length =
      List.countP (fun e : Nat × Phase => e.2.val == ph.val)
        ((List.range cs.numChallenges).zip cs.challengePhase.toList) := by
    rw [← Midfall.Proofs.Algebra.Stages.phaseChallenges_eq cs hs ph, List.length_map,
      ← List.countP_eq_length_filter]
  rw [hgen]
  have hzip : ((List.range cs.numChallenges).zip cs.challengePhase.toList).map Prod.snd =
      cs.challengePhase.toList := by
    apply List.map_snd_zip
    simp [hs]
  calc
    List.countP (fun q : Phase => q.val == ph.val) cs.challengePhase.toList
        = List.countP (fun q : Phase => q.val == ph.val)
            (((List.range cs.numChallenges).zip cs.challengePhase.toList).map Prod.snd) := by
          rw [hzip]
    _ = List.countP (fun e : Nat × Phase => e.2.val == ph.val)
            ((List.range cs.numChallenges).zip cs.challengePhase.toList) := by
          rw [List.countP_map]
          rfl

/-- The rounds of the first half before the algebra part: phases, `theta`, multiplicities,
    permutation and lookup commitments, trash. -/
def traceRounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (Nat × Nat) :=
  (vk.cs.phases.map fun ph => ((phaseColumns vk.cs ph).length, phaseChallenges vk.cs ph)) ++
    [(0, 1), (vk.cs.lookups.size, 2),
     (permSets vk + ((helperCounts vk).map (· + 1)).sum, 1),
     (vk.cs.trashcans.size, 1)]

/-- The algebra round of the first half: absorb the quotient limbs and squeeze `x`. -/
def algebraRounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (Nat × Nat) :=
  [(quotientLimbs vk F, 1)]

/-- The opening rounds: squeeze `x1`, `x2`; read `f_com` and squeeze `x3`; read the evaluations
    and squeeze `x4`; read `pi`. -/
def openingRounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (Nat × Nat) :=
  [((evalReads vk F).length, 2), (1, 1), (pointSetCount vk F, 1), (1, 0)]

/-- The rounds are the trace rounds, the algebra round and the opening rounds. -/
theorem rounds_eq_parts (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    rounds vk F = traceRounds vk F ++ algebraRounds vk F ++ openingRounds vk F := by
  simp [rounds, traceRounds, algebraRounds, openingRounds]

/-- The first projection of the key's phase-length zip is the advice phase counts. -/
theorem ofKey_zip_fst (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
      ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.fst) =
      ((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length) :=
  List.map_fst_zip (by simp [Midfall.Gen.ProtocolPlan.ofKey])

/-- In the key's plan, the trace rounds are the phase-length zip followed by the four tail
    rounds with the plan's counts. -/
theorem traceRounds_eq_ofKey (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F
      (Midfall.Gen.ProtocolPlan.ofKey vk F)) :
    traceRounds vk F =
      (((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)) ++
        [(0, 1),
         ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length, 2),
         ((Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
           (Midfall.Gen.ProtocolPlan.lookupComs 0
             (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length, 1),
         ((Midfall.Gen.ProtocolPlan.ofKey vk F).trash, 1)] := by
  -- Strategy: compare the phase pairs by `phaseChallenges_eq_gen_length` and `zip_map'`;
  -- compare the tail counts by `lookupComs_length` and `Entry.sum_succ`.
  have hhlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
  have hlook := Midfall.Proofs.Algebra.Stages.lookupComs_length (helperCounts vk) 0
  have hsum := Midfall.Proofs.Algebra.Stages.Entry.sum_succ (helperCounts vk)
  have hch : (Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length =
      vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph) := by
    simp only [Midfall.Gen.ProtocolPlan.ofKey, List.map_map]
    congr 1
    funext ph
    exact (phaseChallenges_eq_gen_length vk.cs hk.challengeSize ph).symm
  have hadv : (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length =
      vk.cs.phases.map (fun ph => (phaseColumns vk.cs ph).length) := by
    simp [Midfall.Gen.ProtocolPlan.ofKey, List.map_map, Function.comp_def]
  rw [traceRounds, hadv, hch]
  rw [← List.zip_map']
  simp only [Midfall.Gen.ProtocolPlan.ofKey]
  rw [hhlen, hlook, hsum]

/-- The sum of the trace rounds splits into the phase counts, the multiplicities, the
    permutation and lookup points, and the trash. -/
theorem traceRounds_sum_split (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ((traceRounds vk F).map Prod.fst).sum =
      (((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.fst).sum) +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length +
      ((Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
        (Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length) +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).trash := by
  -- Strategy: the phase part's first projection is the advice phase counts; the zip's first
  -- projection is its first list (`ofKey_zip_fst`); the lookup commitment length is
  -- `sum + length` (`lookupComs_length`); then arithmetic.
  have hph : (vk.cs.phases.map fun ph =>
      ((phaseColumns vk.cs ph).length, phaseChallenges vk.cs ph)).map Prod.fst =
      ((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length) := by
    simp [Midfall.Gen.ProtocolPlan.ofKey, List.map_map, Function.comp_def]
  have hhlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
  have hsum : ((helperCounts vk).map (· + 1)).sum =
      (helperCounts vk).sum + (helperCounts vk).length :=
    Midfall.Proofs.Algebra.Stages.Entry.sum_succ (helperCounts vk)
  rw [traceRounds, List.map_append, List.sum_append, hph, ofKey_zip_fst, hsum, hhlen,
    Midfall.Proofs.Algebra.Stages.lookupComs_length]
  simp [Midfall.Gen.ProtocolPlan.ofKey]
  omega

/-- The first `prefixCount` messages of the schedule are consumed by the trace and the algebra
    rounds, up to the quotient limbs. -/
theorem traceRounds_sum_add_limbs (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ((traceRounds vk F).map Prod.fst).sum + quotientLimbs vk F = prefixCount vk F := by
  -- Strategy: rewrite by `traceRounds_sum_split` and `ofKey_zip_fst`; unfold `prefixCount`
  -- and compare sums.
  have hhlen : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
  have hsum : ((helperCounts vk).map (· + 1)).sum =
      (helperCounts vk).sum + (helperCounts vk).length :=
    Midfall.Proofs.Algebra.Stages.Entry.sum_succ (helperCounts vk)
  rw [traceRounds_sum_split, ofKey_zip_fst]
  simp only [prefixCount, Midfall.Gen.ProtocolPlan.ofKey, advicePhaseCounts,
    Midfall.Proofs.Algebra.Stages.lookupComs_length, List.map_map, Function.comp_def]
  rw [hsum, hhlen]
  omega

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



/-! ### Splitting message lists and the kinds of the schedule -/

/-- Split a list into consecutive chunks of the given lengths, returning the chunks and the
    remainder. -/
def splitChunks {α : Type} : List α → List Nat → List (List α) × List α
  | msgs, [] => ([], msgs)
  | msgs, k :: ks =>
      let r := splitChunks (msgs.drop k) ks
      (msgs.take k :: r.1, r.2)

/-- The chunks of `splitChunks` flatten back to the starting list, with the remainder. -/
theorem splitChunks_flatten {α : Type} :
    ∀ (ks : List Nat) (msgs : List α),
      (splitChunks msgs ks).1.flatten ++ (splitChunks msgs ks).2 = msgs := by
  -- Strategy: induction on the lengths; in the step, append `take k` to the induction hypothesis
  -- on `drop k` and use `take_append_drop`.
  intro ks
  induction ks with
  | nil => intro msgs; rfl
  | cons k ks ih =>
    intro msgs
    simp only [splitChunks, List.flatten_cons]
    rw [List.append_assoc, ih (msgs.drop k), List.take_append_drop]

/-- The flattened chunks of `splitChunks` are the prefix of their total length. -/
theorem splitChunks_flatten_eq_take {α : Type} :
    ∀ (ks : List Nat) (msgs : List α),
      (splitChunks msgs ks).1.flatten = msgs.take ks.sum := by
  -- Strategy: induction on the lengths; `List.take_add` splits the prefix at the first chunk.
  intro ks
  induction ks with
  | nil => intro msgs; rfl
  | cons k ks ih =>
    intro msgs
    simp only [splitChunks, List.flatten_cons, List.sum_cons]
    rw [ih (msgs.drop k), ← List.take_add]

/-- Each chunk of `splitChunks` has the requested length, as long as the total fits. -/
theorem splitChunks_lengths {α : Type} :
    ∀ (ks : List Nat) (msgs : List α), ks.sum ≤ msgs.length →
      (splitChunks msgs ks).1.map List.length = ks := by
  -- Strategy: induction on the lengths; `take` of `k` messages has length `k` when `k` fits.
  intro ks
  induction ks with
  | nil => intro msgs _; rfl
  | cons k ks ih =>
    intro msgs hle
    simp only [List.map_cons, List.sum_cons] at hle ⊢
    simp only [splitChunks]
    have hk : k ≤ msgs.length := by omega
    have hlen : (msgs.take k).length = k := by
      rw [List.length_take]; omega
    rw [List.map_cons, hlen, ih (msgs.drop k) (by rw [List.length_drop]; omega)]

/-- If a message list has one slot kind `s`, every message in it has slot `s`. -/
theorem all_slot_of_map_replicate {G : Type} {ms : List (Msg (Fr p) G)} {n : Nat}
    {s : WireSlot} (h : ms.map Msg.slot = List.replicate n s) :
    ∀ m ∈ ms, Msg.slot m = s := by
  -- Strategy: membership in the mapped list, then membership in a replicate.
  intro m hm
  have hmem : Msg.slot m ∈ ms.map Msg.slot := List.mem_map_of_mem hm
  rw [h] at hmem
  exact (List.mem_replicate.mp hmem).2

/-- The points of a message list (non-points are dropped). -/
def msgPoints {G : Type} : List (Msg (Fr p) G) → List G
  | [] => []
  | .g1 Q :: l => Q :: msgPoints l
  | .fr _ :: l => msgPoints l

/-- The scalars of a message list (non-scalars are dropped). -/
def msgFrs {G : Type} : List (Msg (Fr p) G) → List (Fr p)
  | [] => []
  | .g1 _ :: l => msgFrs l
  | .fr x :: l => x :: msgFrs l

/-- On messages all of slot `.g1`, the point list re-encodes to the message list. -/
theorem map_g1_msgPoints {G : Type} :
    ∀ (ms : List (Msg (Fr p) G)), (∀ m ∈ ms, Msg.slot m = .g1) →
      (msgPoints ms).map Msg.g1 = ms := by
  -- Strategy: induction on the messages; a scalar contradicts the slot hypothesis.
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro h
    cases m with
    | g1 Q =>
      simp only [msgPoints, List.map_cons]
      exact congrArg (List.cons (Msg.g1 Q))
        (ih fun x hx => h x (List.mem_cons_of_mem _ hx))
    | fr x =>
      have hslot := h (.fr x) List.mem_cons_self
      simp [Msg.slot] at hslot

/-- On messages all of slot `.fr`, the scalar list re-encodes to the message list. -/
theorem map_fr_msgFrs {G : Type} :
    ∀ (ms : List (Msg (Fr p) G)), (∀ m ∈ ms, Msg.slot m = .fr) →
      (msgFrs ms).map Msg.fr = ms := by
  -- Strategy: induction on the messages; a point contradicts the slot hypothesis.
  intro ms
  induction ms with
  | nil => intro _; rfl
  | cons m ms ih =>
    intro h
    cases m with
    | fr x =>
      simp only [msgFrs, List.map_cons]
      exact congrArg (List.cons (Msg.fr x))
        (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    | g1 Q =>
      have hslot := h (.g1 Q) List.mem_cons_self
      simp [Msg.slot] at hslot

/-- `n` points in a row, flattened, are as many copies of `.g1` as their counts sum. -/
theorem flatMap_points_eq_replicate (l : List Nat) :
    l.flatMap (fun n => List.replicate n (.g1 : WireSlot)) = List.replicate l.sum .g1 := by
  -- Strategy: induction on the list of counts; `replicate_add` concatenates.
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.flatMap_cons, ih, List.sum_cons, List.replicate_add]

/-- `flatMap` of `n ↦ n + c` copies of a slot is `sum (n+c)` copies of it. -/
theorem flatMap_replicate_add (l : List Nat) (s : WireSlot) (c : Nat) :
    l.flatMap (fun n => List.replicate (n + c) s) =
      List.replicate ((l.map (fun n => n + c)).sum) s := by
  -- Strategy: induction on the list, as `flatMap_points_eq_replicate`.
  induction l with
  | nil => rfl
  | cons n l ih =>
    rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, ← List.replicate_add]

/-- A run of `n` points followed by the accumulator point is a run of `n + 1` points. -/
theorem points_append_one (n : Nat) :
    (points n ++ [WireSlot.g1] : List WireSlot) = List.replicate (n + 1) WireSlot.g1 := by
  -- Strategy: unfold `points` and use `replicate_succ`.
  rw [points, List.replicate_succ']

/-- The points before the evaluations are all of slot `.g1`. -/
theorem commitReads_eq_replicate (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    commitReads vk F = List.replicate (commitReads vk F).length WireSlot.g1 := by
  -- Strategy: every part is a `flatMap` of replicate point runs; combine with `replicate_add`.
  simp only [commitReads, points, advicePhaseCounts, flatMap_points_eq_replicate,
    flatMap_replicate_add, points_append_one]
  simp only [List.append_assoc, List.length_append, List.length_flatMap, List.length_map,
    List.length_replicate, List.map_map, Function.comp_def]
  rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
    ← List.replicate_add]

/-- The evaluations are all of slot `.fr`. -/
theorem evalReads_eq_replicate (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    evalReads vk F = List.replicate (evalReads vk F).length WireSlot.fr := by
  -- Strategy: every part is a `flatMap` of replicate scalar runs; combine with `replicate_add`.
  simp only [evalReads, scalars, flatMap_replicate_add]
  simp only [List.append_assoc, List.length_append, List.length_flatMap, List.length_map,
    List.length_replicate, List.map_map, Function.comp_def]
  rw [← List.replicate_add, ← List.replicate_add, ← List.replicate_add, ← List.replicate_add,
    ← List.replicate_add, ← List.replicate_add]

/-- The point list of concatenated message lists is the concatenation of their point lists. -/
theorem msgPoints_append {G : Type} (l₁ l₂ : List (Msg (Fr p) G)) :
    msgPoints (l₁ ++ l₂) = msgPoints l₁ ++ msgPoints l₂ := by
  -- Strategy: induction on the first message list.
  induction l₁ with
  | nil => rfl
  | cons m l ih =>
    cases m <;> simp [msgPoints, ih]

/-- The scalar list of concatenated message lists is the concatenation of their scalar lists. -/
theorem msgFrs_append {G : Type} (l₁ l₂ : List (Msg (Fr p) G)) :
    msgFrs (l₁ ++ l₂) = msgFrs l₁ ++ msgFrs l₂ := by
  -- Strategy: induction on the first message list.
  induction l₁ with
  | nil => rfl
  | cons m l ih =>
    cases m <;> simp [msgFrs, ih]

/-- The chain blocks of a list of chunks with their squeeze counts: the contract encoding of
    each chunk paired with its count. -/
def blocksOfChunks (E : VerifierEnv p G₁ G₂ Gₜ) (chunks : List (List (Msg (Fr p) G₁)))
    (counts : List Nat) : List (Bytes × Nat) :=
  (chunks.zip counts).map fun p => (encodeContractProof E.g1 p.1, p.2)

/-- The squeeze counts of the blocks of chunks are the counts given, when the chunk list has
    their length. -/
theorem blocksOfChunks_snd (E : VerifierEnv p G₁ G₂ Gₜ)
    {chunks : List (List (Msg (Fr p) G₁))} {counts : List Nat}
    (h : chunks.length = counts.length) :
    (blocksOfChunks E chunks counts).map Prod.snd = counts := by
  -- Strategy: unfold `blocksOfChunks`, compose the maps, and project the second component of
  -- a zip of equal lengths (`List.map_snd_zip`).
  unfold blocksOfChunks
  rw [List.map_map]
  simp only [Function.comp_def]
  rw [List.map_snd_zip (by omega)]

/-- Looking up a position after a prefix in a concatenation is looking it up in the tail. -/
theorem getD_append_left_len {α : Type} (l₁ l₂ : List α) (d : α) (k : Nat) :
    (l₁ ++ l₂).getD (l₁.length + k) d = l₂.getD k d := by
  -- Strategy: rewrite both sides as `getElem?` and use `List.getElem?_append_right`.
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]

/-- Looking up a position in the prefix of a concatenation is looking it up in the prefix. -/
theorem getD_append_left_of_lt {α : Type} (l₁ l₂ : List α) (d : α) {i : Nat}
    (h : i < l₁.length) :
    (l₁ ++ l₂).getD i d = l₁.getD i d := by
  -- Strategy: rewrite both sides as `getElem?` and use `List.getElem?_append_left`.
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Taking a prefix that lies inside the first part of a concatenation. -/
theorem take_append_of_le {α : Type} (l₁ l₂ : List α) {n : Nat} (h : n ≤ l₁.length) :
    (l₁ ++ l₂).take n = l₁.take n := by
  -- Strategy: induction on the first list; in the step, peel one element.
  induction l₁ generalizing n with
  | nil =>
    have hn : n = 0 := by simpa using h
    subst hn
    rfl
  | cons a l ih =>
    cases n with
    | zero => rfl
    | succ n =>
      simp only [List.cons_append, List.take_succ_cons]
      congr 1
      exact ih (by simpa using h)

/-- Looking up the first position of the tail of a concatenation. -/
theorem getD_append_left_len_zero {α : Type} (l₁ l₂ : List α) (d : α) :
    (l₁ ++ l₂).getD l₁.length d = l₂.getD 0 d := by
  -- Strategy: specialize `getD_append_left_len` to `k = 0`.
  simpa using getD_append_left_len l₁ l₂ d 0

/-- `blocksOfChunks` on concatenated chunks with concatenated counts is the concatenation of
    the blocks, when the first lengths agree. -/
theorem blocksOfChunks_append (E : VerifierEnv p G₁ G₂ Gₜ)
    (c₁ c₂ : List (List (Msg (Fr p) G₁))) (k₁ k₂ : List Nat)
    (h : c₁.length = k₁.length) :
    blocksOfChunks E (c₁ ++ c₂) (k₁ ++ k₂) =
      blocksOfChunks E c₁ k₁ ++ blocksOfChunks E c₂ k₂ := by
  -- Strategy: unfold `blocksOfChunks`, split the zip (`List.zip_append`), map the append.
  unfold blocksOfChunks
  rw [List.zip_append h, List.map_append]

/-- `blocks.go` on concatenated round lists: after `rs₁`, the messages are those dropped by its
    total message count. -/
theorem blocks_go_append (E : VerifierEnv p G₁ G₂ Gₜ) (rs₁ rs₂ : List (Nat × Nat))
    (ms : List (Msg (Fr p) G₁)) :
    blocks.go E (rs₁ ++ rs₂) ms =
      blocks.go E rs₁ ms ++ blocks.go E rs₂ (ms.drop (rs₁.map Prod.fst).sum) := by
  -- Strategy: induction on `rs₁`; a round takes `k` messages and the rest starts at `drop k`;
  -- `drop_drop` composes the drops.
  induction rs₁ generalizing ms with
  | nil => simp [blocks.go]
  | cons r rs ih =>
    obtain ⟨k, s⟩ := r
    simp only [List.cons_append, blocks.go, List.map_cons, List.sum_cons]
    rw [← List.drop_drop (i := (rs.map Prod.fst).sum) (j := k) (l := ms), ih (ms.drop k)]

/-- `blocks.go` on the concatenation of per-round chunks is the list of those chunks' contract
    encodings paired with the rounds' squeeze counts. -/
theorem blocks_go_chunks (E : VerifierEnv p G₁ G₂ Gₜ) (rs : List (Nat × Nat)) :
    ∀ (chunks : List (List (Msg (Fr p) G₁))) (rest : List (Msg (Fr p) G₁)),
      chunks.map List.length = rs.map Prod.fst →
      blocks.go E rs (chunks.flatten ++ rest) =
        (chunks.zip (rs.map Prod.snd)).map fun p =>
          (encodeContractProof E.g1 p.1, p.2) := by
  -- Strategy: induction on the rounds and chunks together; a chunk's length is its round's
  -- message count, so `take` is the chunk and `drop` leaves the rest (`take_left`, `drop_left`).
  induction rs with
  | nil =>
    intro chunks rest h
    cases chunks with
    | nil => rfl
    | cons c cs => simp at h
  | cons r rs ih =>
    obtain ⟨k, s⟩ := r
    intro chunks rest h
    cases chunks with
    | nil => simp at h
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨hc_len, hcs⟩ := h
      rw [List.flatten_cons, List.append_assoc, blocks_go_cons]
      have htake : (c ++ (cs.flatten ++ rest)).take k = c := by
        rw [← hc_len]
        exact List.take_left
      have hdrop : (c ++ (cs.flatten ++ rest)).drop k = cs.flatten ++ rest := by
        rw [← hc_len]
        exact List.drop_left
      rw [htake, hdrop, ih cs rest hcs]
      simp [List.map_cons, List.zip_cons_cons, Function.comp_def]

/-- **The chain blocks of per-round chunks** as `blocksOfChunks`, from `blocks_go_chunks`. -/
theorem blocks_go_eq_blocksOfChunks (E : VerifierEnv p G₁ G₂ Gₜ) (rs : List (Nat × Nat)) :
    ∀ (chunks : List (List (Msg (Fr p) G₁))) (rest : List (Msg (Fr p) G₁)),
      chunks.map List.length = rs.map Prod.fst →
      blocks.go E rs (chunks.flatten ++ rest) =
        blocksOfChunks E chunks (rs.map Prod.snd) := by
  -- Strategy: `blocks_go_chunks` and unfolding `blocksOfChunks`.
  intro chunks rest h
  rw [blocks_go_chunks E rs chunks rest h]
  rfl

/-- The remainder of `splitChunks` is the list after the total number of chunks. -/
theorem splitChunks_snd_eq_drop {α : Type} :
    ∀ (ks : List Nat) (msgs : List α),
      (splitChunks msgs ks).2 = msgs.drop ks.sum := by
  -- Strategy: induction on the lengths; unfold one chunk and use `drop_drop`.
  intro ks
  induction ks with
  | nil => intro msgs; rfl
  | cons k ks ih =>
    intro msgs
    simp only [splitChunks, List.sum_cons]
    rw [ih (msgs.drop k), List.drop_drop, Nat.add_comm]

/-- Running a `StateT` bind from a successful first computation gives the second computation
    from the returned state. -/
theorem stateT_bind_run_some {σ α β : Type} {m : StateT σ Option α}
    {f : α → StateT σ Option β} {s s₁ : σ} {a : α}
    (h : m.run s = some (a, s₁)) :
    (m >>= f).run s = (f a).run s₁ := by
  rw [StateT.run_bind, h]
  rfl

/-- One chain block of point reads followed by `s` squeezes. -/
theorem pointBlock_run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) :
    ∀ (st : Bytes) (pts : List G₁) (rest : List (Msg (Fr p) G₁)) (s : Nat),
      (do
        let ps ← timesT (pointT (q := p) (G := G₁) E.g1) pts.length
        let cs ← timesT (squeezeT (q := p) (G := G₁) H) s
        return (ps, cs)).run ⟨st, pts.map Msg.g1 ++ rest⟩ =
        some ((pts, (squeezes H (st ++ encodeContractProof (p := p) E.g1
              (pts.map Msg.g1)) s).1.map frOfDigest),
            ⟨(squeezes H (st ++ encodeContractProof (p := p) E.g1
              (pts.map Msg.g1)) s).2, rest⟩) := by
  -- Strategy: run the point reads (`timesT_pointT_pts`) and then the squeezes
  -- (`timesT_squeezeT_fields`), each by `stateT_bind_run_some`.
  intro st pts rest s
  have hA := timesT_pointT_pts (p := p) (G := G₁) E.g1 pts st rest
  have hC := timesT_squeezeT_fields (p := p) (G := G₁) H s
    (st ++ encodeContractProof (p := p) E.g1 (pts.map Msg.g1)) rest
  change StateT.run (timesT (pointT (q := p) (G := G₁) E.g1) pts.length >>=
      fun ps => timesT (squeezeT (q := p) (G := G₁) H) s >>=
        fun cs => pure (ps, cs)) ⟨st, pts.map Msg.g1 ++ rest⟩ = _
  rw [stateT_bind_run_some hA, stateT_bind_run_some hC]
  rfl

/-- One chain block of two point runs followed by `s` squeezes, returning the two point lists. -/
theorem pointBlockSplit_run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) :
    ∀ (st : Bytes) (pts₁ pts₂ : List G₁) (rest : List (Msg (Fr p) G₁)) (s : Nat),
      (do
        let zs ← timesT (pointT (q := p) (G := G₁) E.g1) pts₁.length
        let lk ← timesT (pointT (q := p) (G := G₁) E.g1) pts₂.length
        let cs ← timesT (squeezeT (q := p) (G := G₁) H) s
        return (zs, lk, cs)).run ⟨st, pts₁.map Msg.g1 ++ (pts₂.map Msg.g1 ++ rest)⟩ =
        some ((pts₁, pts₂, (squeezes H (st ++ encodeContractProof (p := p) E.g1
              (pts₁.map Msg.g1 ++ pts₂.map Msg.g1)) s).1.map frOfDigest),
            ⟨(squeezes H (st ++ encodeContractProof (p := p) E.g1
              (pts₁.map Msg.g1 ++ pts₂.map Msg.g1)) s).2, rest⟩) := by
  -- Strategy: run the two point reads and then the squeezes, by `stateT_bind_run_some`; the
  -- second state is the first bytes followed by the second, i.e. the combined encoding
  -- (`encodeContractProof_append`).
  intro st pts₁ pts₂ rest s
  have h1 := timesT_pointT_pts (p := p) (G := G₁) E.g1 pts₁ st (pts₂.map Msg.g1 ++ rest)
  have h2 := timesT_pointT_pts (p := p) (G := G₁) E.g1 pts₂
    (st ++ encodeContractProof (p := p) E.g1 (pts₁.map Msg.g1)) rest
  have h3 := timesT_squeezeT_fields (p := p) (G := G₁) H s
    ((st ++ encodeContractProof (p := p) E.g1 (pts₁.map Msg.g1)) ++
      encodeContractProof (p := p) E.g1 (pts₂.map Msg.g1)) rest
  have hstate : (st ++ encodeContractProof (p := p) E.g1 (pts₁.map Msg.g1)) ++
      encodeContractProof (p := p) E.g1 (pts₂.map Msg.g1) =
      st ++ encodeContractProof (p := p) E.g1 (pts₁.map Msg.g1 ++ pts₂.map Msg.g1) := by
    rw [encodeContractProof_append, ByteArray.append_assoc]
  rw [hstate] at h3
  change StateT.run (timesT (pointT (q := p) (G := G₁) E.g1) pts₁.length >>=
      fun zs => timesT (pointT (q := p) (G := G₁) E.g1) pts₂.length >>=
      fun lk => timesT (squeezeT (q := p) (G := G₁) H) s >>=
      fun cs => pure (zs, lk, cs)) ⟨st, pts₁.map Msg.g1 ++ (pts₂.map Msg.g1 ++ rest)⟩ = _
  rw [stateT_bind_run_some h1, stateT_bind_run_some h2]
  rw [hstate]
  change StateT.run (timesT (squeezeT (q := p) (G := G₁) H) s >>=
      fun cs => pure (pts₁, pts₂, cs)) ⟨st ++ encodeContractProof (p := p) E.g1
        (pts₁.map Msg.g1 ++ pts₂.map Msg.g1), rest⟩ = _
  rw [stateT_bind_run_some h3]
  rfl

/-- The contract encoding of the empty message list is the empty byte array. -/
theorem encodeContractProof_nil (g1 : G1Codec G₁) :
    encodeContractProof (p := p) g1 [] = Bytes.empty := rfl

/-- `squeezes` produces as many digests as it is asked to. -/
theorem squeezes_length (H : Hash) (st : Bytes) (s : Nat) :
    (squeezes H st s).1.length = s := by
  -- Strategy: induction on the number of squeezes.
  induction s generalizing st with
  | zero => rfl
  | succ s ih => simp [squeezes, ih]

/-- `chainFields` produces one field per squeeze of the blocks. -/
theorem chainFields_length (H : Hash) (st : Bytes) (bs : List (Bytes × Nat)) :
    (chainFields (p := p) H st bs).length = (bs.map Prod.snd).sum := by
  -- Strategy: induction on the blocks, generalising the state; each block contributes its
  -- squeeze count (`squeezes_length`).
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨bytes, s⟩ := b
    simp [chainFields, squeezes_length, ih]

/-- The tail of the typed trace walk (`theta` through `y`) on four point chunks: the same
    squeeze outputs as the chain blocks `(empty, 1), (mult, 2), (perm, 1), (trash, 1)`, and the
    chain's final state. -/
theorem traceTail_run_of_chunks (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (P : Midfall.Gen.ProtocolPlan) (st : Bytes)
    (multMsgs permMsgs trashMsgs rest : List (Msg (Fr p) G₁))
    (hmultLen : multMsgs.length = P.helpers.length)
    (hpermLen : permMsgs.length = P.permSets + (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length)
    (htrashLen : trashMsgs.length = P.trash)
    (hG1 : ∀ m ∈ multMsgs ++ (permMsgs ++ trashMsgs), Msg.slot m = .g1) :
    let tailBlocks := blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1]
    let tailFields := chainFields (p := p) H st tailBlocks
    let sEnd := chainEnd H st tailBlocks
    ∃ (theta beta gamma trash y : Fr p) (ms zs lk ts : List G₁) (s' : Bytes),
      (do
        let theta ← squeezeT (q := p) (G := G₁) H
        let ms ← timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length
        let beta ← squeezeT (q := p) (G := G₁) H
        let gamma ← squeezeT (q := p) (G := G₁) H
        let zs ← timesT (pointT (q := p) (G := G₁) E.g1) P.permSets
        let lk ← lookupsT (q := p) (G := G₁) E.g1 P.helpers
        let trash ← squeezeT (q := p) (G := G₁) H
        let ts ← timesT (pointT (q := p) (G := G₁) E.g1) P.trash
        let y ← squeezeT (q := p) (G := G₁) H
        return (theta, ms, beta, gamma, zs, lk, trash, ts, y)).run
        ⟨st, multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))⟩ =
        some ((theta, ms, beta, gamma, zs, lk, trash, ts, y), ⟨s', rest⟩) ∧
      theta = tailFields.getD 0 0 ∧ beta = tailFields.getD 1 0 ∧
      gamma = tailFields.getD 2 0 ∧ trash = tailFields.getD 3 0 ∧
      y = tailFields.getD 4 0 ∧
      ms ++ zs ++ lk ++ ts = msgPoints (multMsgs ++ (permMsgs ++ trashMsgs)) ∧
      s' = sEnd := by
  -- Strategy: evaluate the nine steps one after the other by `stateT_bind_run_some`
  -- (`timesT_pointT_pts` for the point runs, `lookupsT_eq` for the lookups); the states and
  -- fields are the chain blocks of `[[], multMsgs, permMsgs, trashMsgs]` by definition.
  dsimp only
  set tailBlocks := blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1] with hTB
  set tailFields := chainFields (p := p) H st tailBlocks with hTF
  set sEnd := chainEnd H st tailBlocks with hSE
  -- The point lists of the four chunks.
  let multPts : List G₁ := msgPoints multMsgs
  let permPts : List G₁ := msgPoints permMsgs
  let zs : List G₁ := permPts.take P.permSets
  let lk : List G₁ := permPts.drop P.permSets
  let trashPts : List G₁ := msgPoints trashMsgs
  have hG1mult : ∀ m ∈ multMsgs, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  have hG1perm : ∀ m ∈ permMsgs, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  have hG1trash : ∀ m ∈ trashMsgs, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  have hMultMap : multPts.map Msg.g1 = multMsgs :=
    map_g1_msgPoints multMsgs hG1mult
  have hPermMap : permPts.map Msg.g1 = permMsgs :=
    map_g1_msgPoints permMsgs hG1perm
  have hTrashMap : trashPts.map Msg.g1 = trashMsgs :=
    map_g1_msgPoints trashMsgs hG1trash
  have hMultLen' : multPts.length = P.helpers.length := by
    rw [← hmultLen, ← hMultMap, List.length_map]
  have hPermAllLen : permPts.length =
      P.permSets + (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length := by
    rw [← hpermLen, ← hPermMap, List.length_map]
  have hZsLen' : zs.length = P.permSets := by
    dsimp only [zs]; rw [List.length_take]; omega
  have hLkLen' : lk.length = (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length := by
    dsimp only [lk]; rw [List.length_drop]; omega
  have hTrashLen' : trashPts.length = P.trash := by
    rw [← htrashLen, ← hTrashMap, List.length_map]
  have hPermSplit : zs.map Msg.g1 ++ lk.map Msg.g1 = permMsgs := by
    rw [← List.map_append, ← hPermMap]
    congr 1
    exact List.take_append_drop P.permSets permPts
  -- The chain states and fields of the tail blocks.
  let th : Fr p := frOfDigest (H st)
  let st1 : Bytes := wordToBytesBE (H st)
  let prem : Bytes := st1 ++ encodeContractProof (p := p) E.g1 multMsgs
  let be : Fr p := frOfDigest (H prem)
  let st1b : Bytes := wordToBytesBE (H prem)
  let ga : Fr p := frOfDigest (H st1b)
  let st2 : Bytes := wordToBytesBE (H st1b)
  let ppre : Bytes := st2 ++ encodeContractProof (p := p) E.g1 permMsgs
  let tr : Fr p := frOfDigest (H ppre)
  let st3 : Bytes := wordToBytesBE (H ppre)
  let tpre : Bytes := st3 ++ encodeContractProof (p := p) E.g1 trashMsgs
  let yv : Fr p := frOfDigest (H tpre)
  let sEnd' : Bytes := wordToBytesBE (H tpre)
  -- The run of the tail, step by step.
  have hTheta : (squeezeT (q := p) (G := G₁) H).run
      ⟨st, multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))⟩ =
      some (th, ⟨st1, multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))⟩) := rfl
  have hMultRun : (timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length).run
      ⟨st1, multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))⟩ =
      some (multPts, ⟨st1 ++ encodeContractProof (p := p) E.g1 multMsgs,
        permMsgs ++ (trashMsgs ++ rest)⟩) := by
    rw [← hMultLen', ← hMultMap]
    exact timesT_pointT_pts (p := p) (G := G₁) E.g1 multPts st1
      (permMsgs ++ (trashMsgs ++ rest))
  have hBeta : (squeezeT (q := p) (G := G₁) H).run
      ⟨st1 ++ encodeContractProof (p := p) E.g1 multMsgs,
        permMsgs ++ (trashMsgs ++ rest)⟩ =
      some (be, ⟨st1b, permMsgs ++ (trashMsgs ++ rest)⟩) := rfl
  have hGamma : (squeezeT (q := p) (G := G₁) H).run
      ⟨st1b, permMsgs ++ (trashMsgs ++ rest)⟩ =
      some (ga, ⟨st2, permMsgs ++ (trashMsgs ++ rest)⟩) := rfl
  have hZsRun : (timesT (pointT (q := p) (G := G₁) E.g1) P.permSets).run
      ⟨st2, permMsgs ++ (trashMsgs ++ rest)⟩ =
      some (zs, ⟨st2 ++ encodeContractProof (p := p) E.g1 (zs.map Msg.g1),
        lk.map Msg.g1 ++ (trashMsgs ++ rest)⟩) := by
    rw [← hZsLen', ← hPermSplit, List.append_assoc]
    exact timesT_pointT_pts (p := p) (G := G₁) E.g1 zs st2
      (lk.map Msg.g1 ++ (trashMsgs ++ rest))
  have hLkRun : (timesT (pointT (q := p) (G := G₁) E.g1)
      (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length).run
      ⟨st2 ++ encodeContractProof (p := p) E.g1 (zs.map Msg.g1),
        lk.map Msg.g1 ++ (trashMsgs ++ rest)⟩ =
      some (lk, ⟨(st2 ++ encodeContractProof (p := p) E.g1 (zs.map Msg.g1)) ++
        encodeContractProof (p := p) E.g1 (lk.map Msg.g1), trashMsgs ++ rest⟩) := by
    rw [← hLkLen']
    exact timesT_pointT_pts (p := p) (G := G₁) E.g1 lk
      (st2 ++ encodeContractProof (p := p) E.g1 (zs.map Msg.g1))
      (trashMsgs ++ rest)
  have hPermState : (st2 ++ encodeContractProof (p := p) E.g1 (zs.map Msg.g1)) ++
      encodeContractProof (p := p) E.g1 (lk.map Msg.g1) = ppre := by
    rw [ByteArray.append_assoc, ← encodeContractProof_append, hPermSplit]
  have hTrashRun : (squeezeT (q := p) (G := G₁) H).run
      ⟨(st2 ++ encodeContractProof (p := p) E.g1 (zs.map Msg.g1)) ++
        encodeContractProof (p := p) E.g1 (lk.map Msg.g1), trashMsgs ++ rest⟩ =
      some (tr, ⟨st3, trashMsgs ++ rest⟩) := by
    rw [hPermState]
    rfl
  have hTsRun : (timesT (pointT (q := p) (G := G₁) E.g1) P.trash).run
      ⟨st3, trashMsgs ++ rest⟩ =
      some (trashPts, ⟨st3 ++ encodeContractProof (p := p) E.g1 trashMsgs, rest⟩) := by
    rw [← hTrashLen', ← hTrashMap]
    exact timesT_pointT_pts (p := p) (G := G₁) E.g1 trashPts st3 rest
  have hYRun : (squeezeT (q := p) (G := G₁) H).run
      ⟨st3 ++ encodeContractProof (p := p) E.g1 trashMsgs, rest⟩ =
      some (yv, ⟨sEnd', rest⟩) := rfl
  have hrun : (do
      let theta ← squeezeT (q := p) (G := G₁) H
      let ms ← timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length
      let beta ← squeezeT (q := p) (G := G₁) H
      let gamma ← squeezeT (q := p) (G := G₁) H
      let zs' ← timesT (pointT (q := p) (G := G₁) E.g1) P.permSets
      let lk' ← lookupsT (q := p) (G := G₁) E.g1 P.helpers
      let trash ← squeezeT (q := p) (G := G₁) H
      let ts ← timesT (pointT (q := p) (G := G₁) E.g1) P.trash
      let y ← squeezeT (q := p) (G := G₁) H
      return (theta, ms, beta, gamma, zs', lk', trash, ts, y)).run
      ⟨st, multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))⟩ =
      some ((th, multPts, be, ga, zs, lk, tr, trashPts, yv), ⟨sEnd', rest⟩) := by
    rw [lookupsT_eq (q := p) (G := G₁) E.g1 P.helpers 0]
    change StateT.run (squeezeT (q := p) (G := G₁) H >>= fun theta =>
      timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length >>= fun ms =>
      squeezeT (q := p) (G := G₁) H >>= fun beta =>
      squeezeT (q := p) (G := G₁) H >>= fun gamma =>
      timesT (pointT (q := p) (G := G₁) E.g1) P.permSets >>= fun zs' =>
      timesT (pointT (q := p) (G := G₁) E.g1)
        (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length >>= fun lk' =>
      squeezeT (q := p) (G := G₁) H >>= fun trash =>
      timesT (pointT (q := p) (G := G₁) E.g1) P.trash >>= fun ts =>
      squeezeT (q := p) (G := G₁) H >>= fun y =>
      pure (theta, ms, beta, gamma, zs', lk', trash, ts, y))
      ⟨st, multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))⟩ = _
    rw [stateT_bind_run_some hTheta, stateT_bind_run_some hMultRun,
      stateT_bind_run_some hBeta, stateT_bind_run_some hGamma,
      stateT_bind_run_some hZsRun, stateT_bind_run_some hLkRun,
      stateT_bind_run_some hTrashRun, stateT_bind_run_some hTsRun,
      stateT_bind_run_some hYRun]
    rfl
  refine ⟨th, be, ga, tr, yv, multPts, zs, lk, trashPts, sEnd', hrun, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- theta is the first tail field
    simp [tailFields, tailBlocks, blocksOfChunks, chainFields, squeezes, th,
      encodeContractProof_nil, bytes_append_empty]
  · -- beta is field 1
    simp [tailFields, tailBlocks, blocksOfChunks, chainFields, squeezes, th, st1, prem, be,
      encodeContractProof_nil, bytes_append_empty]
  · -- gamma is field 2
    simp [tailFields, tailBlocks, blocksOfChunks, chainFields, squeezes, th, st1, prem, be,
      st1b, ga, encodeContractProof_nil, bytes_append_empty]
  · -- trash is field 3
    simp [tailFields, tailBlocks, blocksOfChunks, chainFields, squeezes, th, st1, prem, be,
      st1b, ga, st2, ppre, tr, encodeContractProof_nil, bytes_append_empty]
  · -- y is field 4
    simp [tailFields, tailBlocks, blocksOfChunks, chainFields, squeezes, th, st1, prem, be,
      st1b, ga, st2, ppre, tr, st3, tpre, yv, encodeContractProof_nil, bytes_append_empty]
  · -- the point lists concatenate
    simp [multPts, permPts, zs, lk, trashPts, msgPoints_append]
  · -- the final state is the chain end
    rw [hSE]
    dsimp only [sEnd']
    simp [tailBlocks, blocksOfChunks, chainEnd, squeezes, th, st1, prem, be, st1b, ga, st2,
      ppre, tr, st3, tpre, yv, encodeContractProof_nil, bytes_append_empty]

/-- Mapping the result of a successful `StateT` computation keeps the state. -/
theorem stateT_run_pure_map {σ α β : Type} {m : StateT σ Option α} {f : α → β}
    {s : σ} {a : α} {s' : σ} (h : m.run s = some (a, s')) :
    (m >>= fun x => pure (f x)).run s = some (f a, s') := by
  -- Strategy: `stateT_bind_run_some`, then `pure` in the state monad.
  rw [stateT_bind_run_some h]
  rfl

/-- The user phases of the typed walk, from a state `st` and a list of points `pts`: if `pts`
    has as many points as the phases absorb, the walk returns `pts` and the chain's fields over
    the phase blocks, and moves the state to the chain's state after those blocks. -/
theorem phasesT_run_of_pts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) :
    ∀ (ps : List (Nat × Nat)) (pts : List G₁) (st : Bytes) (rest : List (Msg (Fr p) G₁)),
      pts.length = (ps.map Prod.fst).sum →
      (phasesT (q := p) E.g1 H ps).run ⟨st, pts.map Msg.g1 ++ rest⟩ =
        some ((pts, chainFields (p := p) H st (blocks.go E ps (pts.map Msg.g1))),
          ⟨chainEnd H st (blocks.go E ps (pts.map Msg.g1)), rest⟩) := by
  -- Strategy: induction on the phase list. A phase reads its advice points (`timesT_pointT_pts`),
  -- squeezes `c` challenges (`timesT_squeezeT_fields`), and the rest is the induction hypothesis
  -- on the dropped points; the chain's `blocks.go` is the same first block and suffix.
  intro ps
  induction ps with
  | nil =>
    intro pts st rest hlen
    have hnil : pts = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    simp [phasesT, chainFields, chainEnd, blocks.go]
  | cons r ps ih =>
    obtain ⟨a, c⟩ := r
    intro pts st rest hlen
    set A := pts.take a with hA
    set B := pts.drop a with hB
    have hAB : A ++ B = pts := List.take_append_drop a pts
    have hlen' : pts.length = a + (ps.map Prod.fst).sum := by
      simpa only [List.map_cons, List.sum_cons] using hlen
    have hlenA : A.length = a := by
      rw [hA, List.length_take]
      omega
    have hlenB : B.length = (ps.map Prod.fst).sum := by
      rw [hB, List.length_drop]
      omega
    have hmsg : pts.map Msg.g1 ++ rest =
        A.map Msg.g1 ++ (B.map Msg.g1 ++ rest) := by
      conv_lhs => rw [← hAB]
      rw [List.map_append, List.append_assoc]
    have htake : (pts.map (Msg.g1 (Fr := Fr p))).take a =
        A.map (Msg.g1 (Fr := Fr p)) := by
      rw [hA, List.map_take]
    have hdrop : (pts.map (Msg.g1 (Fr := Fr p))).drop a =
        B.map (Msg.g1 (Fr := Fr p)) := by
      rw [hB, List.map_drop]
    -- The first round: read the advice points, then squeeze the phase's challenges.
    have hA_run : (timesT (pointT (q := p) (G := G₁) E.g1) a).run
        ⟨st, A.map Msg.g1 ++ (B.map Msg.g1 ++ rest)⟩ =
        some (A, ⟨st ++ encodeContractProof (p := p) E.g1 (A.map Msg.g1),
          B.map Msg.g1 ++ rest⟩) := by
      simpa [hlenA] using timesT_pointT_pts (p := p) (G := G₁) E.g1 A st
        (B.map Msg.g1 ++ rest)
    have hC_run : (timesT (squeezeT (q := p) (G := G₁) H) c).run
        ⟨st ++ encodeContractProof (p := p) E.g1 (A.map Msg.g1),
          B.map Msg.g1 ++ rest⟩ =
        some ((squeezes H (st ++ encodeContractProof (p := p) E.g1 (A.map Msg.g1)) c).1.map
            frOfDigest,
          ⟨(squeezes H (st ++ encodeContractProof (p := p) E.g1 (A.map Msg.g1)) c).2,
            B.map Msg.g1 ++ rest⟩) :=
      timesT_squeezeT_fields (p := p) (G := G₁) H c _ _
    have hB_run := ih B
      (squeezes H (st ++ encodeContractProof (p := p) E.g1 (A.map Msg.g1)) c).2 rest hlenB
    rw [hmsg]
    simp only [phasesT]
    rw [stateT_bind_run_some hA_run, stateT_bind_run_some hC_run, stateT_bind_run_some hB_run]
    rw [blocks_go_cons, htake, hdrop]
    simp [chainFields, chainEnd, hAB]

omit [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)] in
/-- There is at least one round (the ten named ones), so the head has a block to join. -/
theorem rounds_ne_nil (vk : VerifyingKey (Fr p) G₁) (F : Features) : rounds vk F ≠ [] := by
  simp [rounds]

/-- The queries of concatenated block lists are those of `l₁`, then those of `l₂` from the state
    after `l₁`. -/
theorem chainQueries_append (H : Hash) (st : Bytes) (l₁ l₂ : List (Bytes × Nat)) :
    chainQueries H st (l₁ ++ l₂) =
      chainQueries H st l₁ ++ chainQueries H (chainEnd H st l₁) l₂ := by
  -- Strategy: induction on `l₁`, generalising the state.
  induction l₁ generalizing st with
  | nil => rfl
  | cons r rest ih =>
    obtain ⟨b, s⟩ := r
    simp only [List.cons_append, chainQueries, chainEnd]
    rw [ih (squeezes H (st ++ b) s).2, List.append_assoc]

/-- The initial block is `head` followed by the first round's bytes: the chain starting from
    `ByteArray.empty` over `blocks` is the chain starting from `head` over `blocks.go`. -/
theorem chainEnd_blocks (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    chainEnd H (ByteArray.empty : Bytes) (blocks E vk F inst ms) =
      chainEnd H (head E vk inst) (blocks.go E (rounds vk F) ms) := by
  -- Strategy: `rounds` is nonempty; split off its first round, unfold `blocks`, and cancel the
  -- empty prefix on the left of the first block.
  obtain ⟨⟨k, s⟩, rs, hr⟩ := List.exists_cons_of_ne_nil (rounds_ne_nil vk F)
  simp only [blocks, hr, blocks_go_cons]
  simp [chainEnd]

/-- Same for the field challenges of the chain. -/
theorem chainFields_blocks (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    chainFields (p := p) H (ByteArray.empty : Bytes) (blocks E vk F inst ms) =
      chainFields (p := p) H (head E vk inst) (blocks.go E (rounds vk F) ms) := by
  -- Strategy: as `chainEnd_blocks`.
  obtain ⟨⟨k, s⟩, rs, hr⟩ := List.exists_cons_of_ne_nil (rounds_ne_nil vk F)
  simp only [blocks, hr, blocks_go_cons]
  simp [chainFields]


/-- The trace walk (`traceT`) on the chunks of the trace rounds: the phases, the challenge
    `theta`, the multiplicities, the permutation products and lookups, the trash challenge and
    `y`. It returns the typed reads and the chain's fields and state over the trace blocks. -/
theorem traceT_run_of_chunks (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (P : Midfall.Gen.ProtocolPlan)
    (st : Bytes)
    (phaseChunks : List (List (Msg (Fr p) G₁)))
    (multMsgs permMsgs trashMsgs rest : List (Msg (Fr p) G₁))
    (hphaseLen : phaseChunks.map List.length =
      (((P.advicePhases.map List.length).zip (P.challengePhases.map List.length)).map Prod.fst))
    (hmultLen : multMsgs.length = P.helpers.length)
    (hpermLen : permMsgs.length = P.permSets + (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length)
    (htrashLen : trashMsgs.length = P.trash)
    (hG1 : ∀ m ∈ phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs)),
      Msg.slot m = .g1) :
    let ps := (P.advicePhases.map List.length).zip (P.challengePhases.map List.length)
    let phaseBlocks := blocksOfChunks E phaseChunks (ps.map Prod.snd)
    let tailBlocks := blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1]
    let allBlocks := phaseBlocks ++ tailBlocks
    let allFields := chainFields (p := p) H st allBlocks
    let nU := (ps.map Prod.snd).sum
    ∃ (rd : FirstReads (Fr p) G₁) (s' : Sponge (Fr p) G₁),
      (traceT (q := p) E.g1 H P).run
        ⟨st, phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++ rest)))⟩ =
        some (rd, s') ∧
      rd.pts = msgPoints (phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs))) ∧
      rd.user = allFields.take nU ∧
      rd.theta = allFields.getD nU 0 ∧
      rd.beta = allFields.getD (nU + 1) 0 ∧
      rd.gamma = allFields.getD (nU + 2) 0 ∧
      rd.trash = allFields.getD (nU + 3) 0 ∧
      rd.y = allFields.getD (nU + 4) 0 ∧
      rd.x = 0 ∧ rd.evals = [] ∧
      s'.state = chainEnd H st allBlocks ∧
      s'.rest = rest := by
  -- Strategy: split the trace into the phases (`phasesT_run_of_pts`) and the tail
  -- (`traceTail_run_of_chunks`), glue them by `stateT_bind_run_some`, and read the fields from
  -- the concatenated chain blocks (`chainFields_append`).
  dsimp only
  set ps := (P.advicePhases.map List.length).zip (P.challengePhases.map List.length) with hps
  set phaseBlocks := blocksOfChunks E phaseChunks (ps.map Prod.snd) with hPB
  set tailBlocks := blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1] with hTB
  set allBlocks := phaseBlocks ++ tailBlocks with hAB
  set allFields := chainFields (p := p) H st allBlocks with hAF
  set nU := (ps.map Prod.snd).sum with hnU
  have hphaseLen_ps : phaseChunks.map List.length = ps.map Prod.fst := by
    simpa [ps] using hphaseLen
  have hG1phase : ∀ m ∈ phaseChunks.flatten, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  have hG1mult : ∀ m ∈ multMsgs, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  have hG1perm : ∀ m ∈ permMsgs, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  have hG1trash : ∀ m ∈ trashMsgs, Msg.slot m = .g1 :=
    fun m hm => hG1 m (by simp [hm])
  let advPts : List G₁ := msgPoints phaseChunks.flatten
  have hAdvMap : advPts.map Msg.g1 = phaseChunks.flatten :=
    map_g1_msgPoints phaseChunks.flatten hG1phase
  have hAdvLen : advPts.length = (ps.map Prod.fst).sum := by
    rw [← List.length_map (f := Msg.g1), hAdvMap, List.length_flatten, hphaseLen_ps]
  let tailRest : List (Msg (Fr p) G₁) := multMsgs ++ (permMsgs ++ (trashMsgs ++ rest))
  have hPhaseRun := phasesT_run_of_pts (p := p) E H ps advPts st tailRest hAdvLen
  have hblocksPhase : blocks.go E ps (advPts.map Msg.g1) = phaseBlocks := by
    have h := blocks_go_eq_blocksOfChunks E ps phaseChunks [] hphaseLen_ps
    simpa [advPts, hAdvMap] using h
  have hPhaseRun' : (phasesT (q := p) E.g1 H ps).run
      ⟨st, phaseChunks.flatten ++ tailRest⟩ =
      some ((advPts, chainFields (p := p) H st phaseBlocks),
        ⟨chainEnd H st phaseBlocks, tailRest⟩) := by
    have h := hPhaseRun
    rw [hblocksPhase] at h
    simpa [advPts, hAdvMap] using h
  -- The tail of the trace.
  have hTailRun := traceTail_run_of_chunks (p := p) E H P (chainEnd H st phaseBlocks)
    multMsgs permMsgs trashMsgs rest hmultLen hpermLen htrashLen
    (fun m hm => by
      have hm' : m ∈ phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs)) := by
        simp [hm]
      exact hG1 m hm')
  -- Unfold the let-binders of the tail lemma and obtain its values.
  dsimp only at hTailRun
  obtain ⟨theta, beta, gamma, trash, yv, multPts, zs, lk, trashPts, sTail,
    hTailEq, hTh, hBe, hGa, hTr, hY, hTailPts, hTailState⟩ := hTailRun
  -- Rewrite the tail blocks in the obtained equalities to our named definitions.
  have hTB_eq : blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1] =
      tailBlocks := hTB.symm
  rw [hTB_eq] at hTh hBe hGa hTr hY hTailState
  -- The typed record and the combined chain.
  let rd : FirstReads (Fr p) G₁ :=
    { pts := advPts ++ multPts ++ zs ++ lk ++ trashPts
      user := chainFields (p := p) H st phaseBlocks
      theta := theta, beta := beta, gamma := gamma, trash := trash, y := yv
      x := 0, evals := [] }
  have hPhaseState : chainEnd H st phaseBlocks = chainEnd H st phaseBlocks := rfl
  have hAllFields : allFields =
      chainFields (p := p) H st phaseBlocks ++ chainFields (p := p) H
        (chainEnd H st phaseBlocks) tailBlocks := by
    rw [hAF, hAB, chainFields_append]
  -- The tail run as the continuation of the phase walk.
  have hTailDo : (do
      let theta ← squeezeT (q := p) (G := G₁) H
      let ms ← timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length
      let beta ← squeezeT (q := p) (G := G₁) H
      let gamma ← squeezeT (q := p) (G := G₁) H
      let zs ← timesT (pointT (q := p) (G := G₁) E.g1) P.permSets
      let lk ← lookupsT (q := p) (G := G₁) E.g1 P.helpers
      let trash ← squeezeT (q := p) (G := G₁) H
      let ts ← timesT (pointT (q := p) (G := G₁) E.g1) P.trash
      let y ← squeezeT (q := p) (G := G₁) H
      pure (theta, ms, beta, gamma, zs, lk, trash, ts, y)).run
      ⟨chainEnd H st phaseBlocks, tailRest⟩ =
      some ((theta, multPts, beta, gamma, zs, lk, trash, trashPts, yv),
        ⟨sTail, rest⟩) := hTailEq
  have hTailRec : (do
      let theta ← squeezeT (q := p) (G := G₁) H
      let ms ← timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length
      let beta ← squeezeT (q := p) (G := G₁) H
      let gamma ← squeezeT (q := p) (G := G₁) H
      let zs ← timesT (pointT (q := p) (G := G₁) E.g1) P.permSets
      let lk ← lookupsT (q := p) (G := G₁) E.g1 P.helpers
      let trash ← squeezeT (q := p) (G := G₁) H
      let ts ← timesT (pointT (q := p) (G := G₁) E.g1) P.trash
      let y ← squeezeT (q := p) (G := G₁) H
      pure ({ pts := advPts ++ ms ++ zs ++ lk ++ ts
              user := chainFields (p := p) H st phaseBlocks
              theta := theta, beta := beta, gamma := gamma, trash := trash, y := y
              x := 0, evals := [] } : FirstReads (Fr p) G₁)).run
      ⟨chainEnd H st phaseBlocks, tailRest⟩ = some (rd, ⟨sTail, rest⟩) := by
    -- `hTailDo` is the same run with the tuple sorted differently; map its result.
    let tupleM : StateT (Sponge (Fr p) G₁) Option
        (Fr p × List G₁ × Fr p × Fr p × List G₁ × List G₁ × Fr p × List G₁ × Fr p) := do
      let theta ← squeezeT (q := p) (G := G₁) H
      let ms ← timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length
      let beta ← squeezeT (q := p) (G := G₁) H
      let gamma ← squeezeT (q := p) (G := G₁) H
      let zs ← timesT (pointT (q := p) (G := G₁) E.g1) P.permSets
      let lk ← lookupsT (q := p) (G := G₁) E.g1 P.helpers
      let trash ← squeezeT (q := p) (G := G₁) H
      let ts ← timesT (pointT (q := p) (G := G₁) E.g1) P.trash
      let y ← squeezeT (q := p) (G := G₁) H
      pure (theta, ms, beta, gamma, zs, lk, trash, ts, y)
    have hTuple : tupleM.run ⟨chainEnd H st phaseBlocks, tailRest⟩ =
        some ((theta, multPts, beta, gamma, zs, lk, trash, trashPts, yv),
          ⟨sTail, rest⟩) := hTailDo
    let mapOut : Fr p × List G₁ × Fr p × Fr p × List G₁ × List G₁ × Fr p × List G₁ × Fr p →
        FirstReads (Fr p) G₁ := fun t =>
      { pts := advPts ++ t.2.1 ++ t.2.2.2.2.1 ++ t.2.2.2.2.2.1 ++ t.2.2.2.2.2.2.2.1
        user := chainFields (p := p) H st phaseBlocks
        theta := t.1, beta := t.2.2.1, gamma := t.2.2.2.1,
        trash := t.2.2.2.2.2.2.1, y := t.2.2.2.2.2.2.2.2,
        x := 0, evals := [] }
    have hTupleMap := stateT_run_pure_map (m := tupleM) (f := mapOut) hTuple
    have hSame : (do
        let theta ← squeezeT (q := p) (G := G₁) H
        let ms ← timesT (pointT (q := p) (G := G₁) E.g1) P.helpers.length
        let beta ← squeezeT (q := p) (G := G₁) H
        let gamma ← squeezeT (q := p) (G := G₁) H
        let zs ← timesT (pointT (q := p) (G := G₁) E.g1) P.permSets
        let lk ← lookupsT (q := p) (G := G₁) E.g1 P.helpers
        let trash ← squeezeT (q := p) (G := G₁) H
        let ts ← timesT (pointT (q := p) (G := G₁) E.g1) P.trash
        let y ← squeezeT (q := p) (G := G₁) H
        pure ({ pts := advPts ++ ms ++ zs ++ lk ++ ts
                user := chainFields (p := p) H st phaseBlocks
                theta := theta, beta := beta, gamma := gamma, trash := trash, y := y
                x := 0, evals := [] } : FirstReads (Fr p) G₁)) =
        (tupleM >>= fun t => pure (mapOut t)) := by
      simp only [tupleM, mapOut, bind_assoc, pure_bind]
    rw [hSame]
    simpa [rd, mapOut] using hTupleMap
  -- The run of `traceT` itself.
  have hTraceEq : (traceT (q := p) E.g1 H P).run
      ⟨st, phaseChunks.flatten ++ tailRest⟩ = some (rd, ⟨sTail, rest⟩) := by
    unfold traceT
    rw [← hps]
    rw [stateT_bind_run_some hPhaseRun']
    -- Now the continuation is the record-returning tail run.
    simpa [rd] using hTailRec
  have hlenPhaseFields : (chainFields (p := p) H st phaseBlocks).length = nU := by
    rw [chainFields_length]
    rw [hPB]
    have hlenChunks : phaseChunks.length = (ps.map Prod.snd).length := by
      have := congrArg List.length hphaseLen_ps
      simpa using this
    rw [blocksOfChunks_snd E hlenChunks]
  refine ⟨rd, ⟨sTail, rest⟩, hTraceEq, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_, rfl⟩
  · -- points
    show advPts ++ multPts ++ zs ++ lk ++ trashPts =
      msgPoints (phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs)))
    have hR : msgPoints (phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs))) =
        advPts ++ msgPoints (multMsgs ++ (permMsgs ++ trashMsgs)) := by
      rw [msgPoints_append]
    rw [hR]
    simp only [List.append_assoc] at hTailPts ⊢
    rw [hTailPts]
  · -- user
    show chainFields (p := p) H st phaseBlocks = allFields.take nU
    rw [hAllFields, ← hlenPhaseFields, List.take_left]
  · -- theta
    show theta = allFields.getD nU 0
    rw [hAllFields, ← hlenPhaseFields, getD_append_left_len_zero]
    simpa using hTh
  · -- beta
    show beta = allFields.getD (nU + 1) 0
    rw [hAllFields, ← hlenPhaseFields, getD_append_left_len]
    simpa using hBe
  · -- gamma
    show gamma = allFields.getD (nU + 2) 0
    rw [hAllFields, ← hlenPhaseFields, getD_append_left_len]
    simpa using hGa
  · -- trash
    show trash = allFields.getD (nU + 3) 0
    rw [hAllFields, ← hlenPhaseFields, getD_append_left_len]
    simpa using hTr
  · -- y
    show yv = allFields.getD (nU + 4) 0
    rw [hAllFields, ← hlenPhaseFields, getD_append_left_len]
    simpa using hY
  · -- final state
    show sTail = chainEnd H st allBlocks
    rw [hTailState, hAB, chainEnd_append]

/-- The algebra part of the typed walk (`algebraT`) on the quotient limbs and the evaluations:
    it returns the limbs' points and evaluation scalars, and absorbs the evaluations after the
    squeeze of `x`, so its final state is the chain state after the limbs' block plus the pending
    evaluation bytes. -/
theorem algebraT_run_of_chunks (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (P : Midfall.Gen.ProtocolPlan)
    (t : FirstReads (Fr p) G₁) (st : Bytes)
    (limbMsgs evalMsgs rest : List (Msg (Fr p) G₁))
    (hlimbLen : limbMsgs.length = P.limbs)
    (hevalLen : evalMsgs.length = P.evals.length)
    (hlimbG1 : ∀ m ∈ limbMsgs, Msg.slot m = .g1)
    (hevalFr : ∀ m ∈ evalMsgs, Msg.slot m = .fr) :
    let limbPts := msgPoints limbMsgs
    let evalVals := msgFrs evalMsgs
    let xv := frOfDigest (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs))
    let sAfter := wordToBytesBE (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs))
    (algebraT (q := p) E.g1 H P t).run
        ⟨st, limbMsgs ++ (evalMsgs ++ rest)⟩ =
      some ({ t with pts := t.pts ++ limbPts, x := xv, evals := evalVals },
        ⟨sAfter ++ encodeContractProof (p := p) E.g1 evalMsgs, rest⟩) := by
  -- Strategy: read the limbs (`timesT_pointT_pts`), squeeze `x`, read the evaluations
  -- (`timesT_scalarT_frs`), threading the state by `stateT_bind_run_some`.
  dsimp only
  let limbPts : List G₁ := msgPoints limbMsgs
  let evalVals : List (Fr p) := msgFrs evalMsgs
  have hLimbMap : limbPts.map Msg.g1 = limbMsgs := map_g1_msgPoints limbMsgs hlimbG1
  have hEvalMap : evalVals.map Msg.fr = evalMsgs := map_fr_msgFrs evalMsgs hevalFr
  have hLimbLen' : limbPts.length = P.limbs := by
    rw [← hlimbLen, ← hLimbMap, List.length_map]
  have hEvalLen' : evalVals.length = P.evals.length := by
    rw [← hevalLen, ← hEvalMap, List.length_map]
  have hLimbRun : (timesT (pointT (q := p) (G := G₁) E.g1) P.limbs).run
      ⟨st, limbMsgs ++ (evalMsgs ++ rest)⟩ =
      some (limbPts, ⟨st ++ encodeContractProof (p := p) E.g1 limbMsgs,
        evalMsgs ++ rest⟩) := by
    rw [← hLimbLen', ← hLimbMap]
    exact timesT_pointT_pts (p := p) (G := G₁) E.g1 limbPts st (evalMsgs ++ rest)
  have hXRun : (squeezeT (q := p) (G := G₁) H).run
      ⟨st ++ encodeContractProof (p := p) E.g1 limbMsgs, evalMsgs ++ rest⟩ =
      some (frOfDigest (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs)),
        ⟨wordToBytesBE (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs)),
          evalMsgs ++ rest⟩) := rfl
  have hEvalRun : (timesT (scalarT (q := p) (G := G₁)) P.evals.length).run
      ⟨wordToBytesBE (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs)),
        evalMsgs ++ rest⟩ =
      some (evalVals, ⟨wordToBytesBE (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs)) ++
        encodeContractProof (p := p) E.g1 evalMsgs, rest⟩) := by
    rw [← hEvalLen', ← hEvalMap]
    exact timesT_scalarT_frs (p := p) (G := G₁) E.g1 evalVals
      (wordToBytesBE (H (st ++ encodeContractProof (p := p) E.g1 limbMsgs))) rest
  unfold algebraT
  change StateT.run (timesT (pointT (q := p) (G := G₁) E.g1) P.limbs >>=
      fun limbs => squeezeT (q := p) (G := G₁) H >>=
      fun x => timesT (scalarT (q := p) (G := G₁)) P.evals.length >>=
      fun evals => pure { t with pts := t.pts ++ limbs, x := x, evals := evals })
      ⟨st, limbMsgs ++ (evalMsgs ++ rest)⟩ = _
  rw [stateT_bind_run_some hLimbRun, stateT_bind_run_some hXRun,
    stateT_bind_run_some hEvalRun]
  rfl

/-- Splitting the opening messages at their slots: scalar messages followed by the final
    point `pi`. -/
theorem split_scalars_tail {G : Type} :
    ∀ (n : Nat) (ms : List (Msg (Fr p) G)),
      ms.map Msg.slot = List.replicate n .fr ++ [.g1] →
      ∃ (xs : List (Fr p)) (pi : G),
        ms = xs.map Msg.fr ++ [Msg.g1 pi] ∧ xs.length = n := by
  -- Strategy: induction on `n`; a scalar slot forces a `.fr` message, and a point slot at the
  -- end forces the last message to be `.g1`.
  intro n
  induction n with
  | zero =>
    intro ms h
    cases ms with
    | nil => simp at h
    | cons m rest =>
      cases m with
      | g1 Q =>
        simp only [List.map_cons, Msg.slot, List.replicate_zero, List.nil_append,
          List.cons.injEq] at h
        have hrest : rest = [] := by
          simpa only [List.map_eq_nil_iff] using h.2
        subst hrest
        exact ⟨[], Q, rfl, rfl⟩
      | fr x => simp [Msg.slot] at h
  | succ n ih =>
    intro ms h
    cases ms with
    | nil => simp at h
    | cons m rest =>
      simp only [List.map_cons, List.replicate_succ, List.cons_append] at h
      cases m with
      | g1 Q => simp [Msg.slot] at h
      | fr x =>
        simp only [Msg.slot, List.cons.injEq, true_and] at h
        obtain ⟨xs, pi, hrest, hlen⟩ := ih rest h
        refine ⟨x :: xs, pi, ?_, ?_⟩
        · simp [hrest]
        · simp [hlen]

/-- Splitting the opening messages by their slots: the first message is the point `fCom`, then
    `n` scalar messages, then the final point `pi`. -/
theorem split_openMsgs {G : Type} (n : Nat) (ms : List (Msg (Fr p) G))
    (h : ms.map Msg.slot = openReads n) :
    ∃ (fCom : G) (qEvals : List (Fr p)) (pi : G),
      ms = Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi]) ∧ qEvals.length = n := by
  -- Strategy: split off the first message and apply `split_scalars_tail`.
  unfold openReads at h
  simp only [List.cons_append, List.nil_append, scalars] at h
  cases ms with
  | nil => simp at h
  | cons m rest =>
    simp only [List.map_cons, List.cons.injEq] at h
    obtain ⟨hm, hr⟩ := h
    cases m with
    | fr x => simp [Msg.slot] at hm
    | g1 Q =>
      obtain ⟨xs, pi, hrest, hlen⟩ := split_scalars_tail (p := p) (G := G) n rest hr
      exact ⟨Q, xs, pi, by simp [hrest], hlen⟩

/-- The opening typed walk on explicit chunks: `fCom`, `qEvals.length` scalars, then `pi`.
    It returns the squeezed challenges and ends with no message left. -/
theorem openT_run_of_msgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (trunc : Bool) (n : Nat)
    (st : Bytes) (fCom : G₁) (qEvals : List (Fr p)) (pi : G₁)
    (hn : qEvals.length = n) :
    (openT (q := p) E.g1 H trunc n).run
      ⟨st, Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])⟩ =
    (let d1 := H st
     let d2 := H (wordToBytesBE d1)
     let sF := wordToBytesBE d2 ++ E.g1.toEip fCom
     let d3 := H sF
     let sE := wordToBytesBE d3 ++ encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr)
     let d4 := H sE
     some ({ x1 := frOfDigest d1, x2 := frOfDigest d2, fCom := fCom,
             x3 := cutX3 trunc (frOfDigest d3), qEvals := qEvals,
             x4 := frOfDigest d4, pi := pi },
           ⟨wordToBytesBE d4 ++ E.g1.toEip pi, []⟩)) := by
  -- Strategy: unfold `openT`; run the seven steps in order with `stateT_bind_run_some`.
  let rest0 : List (Msg (Fr p) G₁) := Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])
  let rest1 : List (Msg (Fr p) G₁) := qEvals.map Msg.fr ++ [Msg.g1 pi]
  let rest2 : List (Msg (Fr p) G₁) := [Msg.g1 pi]
  let d1 := H st
  let s1 := wordToBytesBE d1
  let d2 := H s1
  let s2 := wordToBytesBE d2
  let sF := s2 ++ E.g1.toEip fCom
  let d3 := H sF
  let s3 := wordToBytesBE d3
  let sE := s3 ++ encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr)
  let d4 := H sE
  let s4 := wordToBytesBE d4
  let sPi := s4 ++ E.g1.toEip pi
  have h1 : (squeezeT (q := p) (G := G₁) H).run ⟨st, rest0⟩ =
      some (frOfDigest d1, ⟨s1, rest0⟩) := rfl
  have h2 : (squeezeT (q := p) (G := G₁) H).run ⟨s1, rest0⟩ =
      some (frOfDigest d2, ⟨s2, rest0⟩) := rfl
  have h3 : (pointT (q := p) (G := G₁) E.g1).run ⟨s2, rest0⟩ =
      some (fCom, ⟨sF, rest1⟩) := rfl
  have h4 : (squeezeT (q := p) (G := G₁) H).run ⟨sF, rest1⟩ =
      some (frOfDigest d3, ⟨s3, rest1⟩) := rfl
  have h5 : (timesT (scalarT (q := p) (G := G₁)) n).run ⟨s3, rest1⟩ =
      some (qEvals, ⟨sE, rest2⟩) := by
    rw [← hn]
    exact timesT_scalarT_frs (p := p) (G := G₁) E.g1 qEvals s3 rest2
  have h6 : (squeezeT (q := p) (G := G₁) H).run ⟨sE, rest2⟩ =
      some (frOfDigest d4, ⟨s4, rest2⟩) := rfl
  have h7 : (pointT (q := p) (G := G₁) E.g1).run ⟨s4, rest2⟩ =
      some (pi, ⟨sPi, []⟩) := rfl
  unfold openT
  change (do
    let x1 ← squeezeT (q := p) (G := G₁) H
    let x2 ← squeezeT (q := p) (G := G₁) H
    let fCom ← pointT (q := p) (G := G₁) E.g1
    let x3 ← squeezeT (q := p) (G := G₁) H
    let qEvals ← timesT (scalarT (q := p) (G := G₁)) n
    let x4 ← squeezeT (q := p) (G := G₁) H
    let pi ← pointT (q := p) (G := G₁) E.g1
    return ({ x1 := x1, x2 := x2, fCom := fCom, x3 := cutX3 trunc x3,
              qEvals := qEvals, x4 := x4, pi := pi } : OpenReads (Fr p) G₁)).run
      ⟨st, rest0⟩ = _
  rw [stateT_bind_run_some h1, stateT_bind_run_some h2, stateT_bind_run_some h3,
    stateT_bind_run_some h4, stateT_bind_run_some h5, stateT_bind_run_some h6,
    stateT_bind_run_some h7]
  rfl

/-- **The opening typed walk from a first-half state**: it absorbs the evaluation messages of
    the first opening round and squeezes `x1,x2`, reads `fCom` and squeezes `x3`, reads `qEvals`
    and squeezes `x4`, then reads `pi`; its result fields are the opening chain fields and its
    final state is the chain state after the opening blocks. -/
theorem openT_run_of_slots (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (trunc : Bool)
    (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (st : Bytes) (evalMsgs : List (Msg (Fr p) G₁)) (fCom : G₁) (qEvals : List (Fr p))
    (pi : G₁)
    (hevalLen : evalMsgs.length = (evalReads vk F).length)
    (hqLen : qEvals.length = pointSetCount vk F) :
    let openMsgs : List (Msg (Fr p) G₁) := Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])
    let blocksOpen := blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)
    let fields := chainFields (p := p) H st blocksOpen
    (openT (q := p) E.g1 H trunc (pointSetCount vk F)).run
        ⟨st ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ =
      some ({ x1 := fields.getD 0 0, x2 := fields.getD 1 0, fCom := fCom,
              x3 := cutX3 trunc (fields.getD 2 0), qEvals := qEvals,
              x4 := fields.getD 3 0, pi := pi },
            ⟨chainEnd H st blocksOpen, []⟩) := by
  -- Strategy: use `blocks_go_eq_blocksOfChunks` with chunks `[evalMsgs], [fCom], [qEvals], [pi]`;
  -- unfold `chainFields` block by block, matching `openT_run_of_msgs`'s squiggles state by state.
  dsimp only
  let openMsgs : List (Msg (Fr p) G₁) := Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])
  let chunks : List (List (Msg (Fr p) G₁)) :=
    [evalMsgs, [Msg.g1 fCom], qEvals.map Msg.fr, [Msg.g1 pi]]
  have hchunksLen : chunks.map List.length = (openingRounds vk F).map Prod.fst := by
    simp only [chunks, openingRounds, List.map_cons, List.map_nil, List.length_map,
      List.length_singleton]
    rw [hevalLen, hqLen]
  have hblocks : blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs) =
      [(encodeContractProof (p := p) E.g1 evalMsgs, 2),
       (encodeContractProof (p := p) E.g1 [Msg.g1 fCom], 1),
       (encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr), 1),
       (encodeContractProof (p := p) E.g1 [Msg.g1 pi], 0)] := by
    have h := blocks_go_eq_blocksOfChunks (p := p) (E := E) (openingRounds vk F)
      chunks [] hchunksLen
    have hflat : chunks.flatten ++ ([] : List (Msg (Fr p) G₁)) = evalMsgs ++ openMsgs := by
      simp [chunks, openMsgs]
    rw [hflat] at h
    rw [h]
    rfl
  have htoEipF : encodeContractProof (p := p) E.g1 [Msg.g1 fCom] = E.g1.toEip fCom := rfl
  have htoEipPi : encodeContractProof (p := p) E.g1 [Msg.g1 pi] = E.g1.toEip pi := rfl
  -- Evaluate the chain fields and end state on the four explicit blocks.
  let d1 := H (st ++ encodeContractProof (p := p) E.g1 evalMsgs)
  let s1 := wordToBytesBE d1
  let d2 := H s1
  let s2 := wordToBytesBE d2
  let sF := s2 ++ E.g1.toEip fCom
  let d3 := H sF
  let s3 := wordToBytesBE d3
  let sE := s3 ++ encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr)
  let d4 := H sE
  let s4 := wordToBytesBE d4
  let sPi := s4 ++ E.g1.toEip pi
  have hfields : chainFields (p := p) H st (blocks.go E (openingRounds vk F)
        (evalMsgs ++ openMsgs)) =
      [frOfDigest d1, frOfDigest d2, frOfDigest d3, frOfDigest d4] := by
    rw [hblocks]
    simp only [chainFields, htoEipF, htoEipPi, List.append_nil]
    -- first block: two squeezes; subsequent blocks use the final state of the previous ones.
    simp only [squeezes, s1, s2, sF, d1, d2, d3, s3, sE, d4]
    rfl
  have hend : chainEnd H st (blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)) =
      sPi := by
    rw [hblocks]
    simp only [chainEnd, htoEipF, htoEipPi, squeezes, s1, s2, sF, d1, d2, d3, s3, sE, d4,
      s4, sPi]
  -- Run the opening walk.
  have hrun := openT_run_of_msgs (p := p) E H trunc (pointSetCount vk F)
    (st ++ encodeContractProof (p := p) E.g1 evalMsgs) fCom qEvals pi hqLen
  rw [hfields, hend]
  simpa only [List.getD_cons_zero, List.getD_cons_succ, openMsgs, d1, d2, d3, d4] using hrun

/-- The opening chain's query list in closed form: four squeeze inputs in order. -/
theorem chainQueries_opening (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (st : Bytes)
    (evalMsgs : List (Msg (Fr p) G₁)) (fCom : G₁) (qEvals : List (Fr p)) (pi : G₁)
    (hevalLen : evalMsgs.length = (evalReads vk F).length)
    (hqLen : qEvals.length = pointSetCount vk F) :
    let openMsgs : List (Msg (Fr p) G₁) := Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])
    let q1 := st ++ encodeContractProof (p := p) E.g1 evalMsgs
    let q2 := wordToBytesBE (H q1)
    let q3 := wordToBytesBE (H q2) ++ E.g1.toEip fCom
    let q4 := wordToBytesBE (H q3) ++ encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr)
    chainQueries H st (blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)) =
      [q1, q2, q3, q4] := by
  -- Strategy: write the opening blocks as four explicit chunks and unfold `chainQueries` and
  -- `squeezes`.
  dsimp only
  let openMsgs : List (Msg (Fr p) G₁) := Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])
  let chunks : List (List (Msg (Fr p) G₁)) :=
    [evalMsgs, [Msg.g1 fCom], qEvals.map Msg.fr, [Msg.g1 pi]]
  have hchunksLen : chunks.map List.length = (openingRounds vk F).map Prod.fst := by
    simp only [chunks, openingRounds, List.map_cons, List.map_nil, List.length_map,
      List.length_singleton]
    rw [hevalLen, hqLen]
  have hblocks : blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs) =
      [(encodeContractProof (p := p) E.g1 evalMsgs, 2),
       (encodeContractProof (p := p) E.g1 [Msg.g1 fCom], 1),
       (encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr), 1),
       (encodeContractProof (p := p) E.g1 [Msg.g1 pi], 0)] := by
    have h := blocks_go_eq_blocksOfChunks (p := p) (E := E) (openingRounds vk F)
      chunks [] hchunksLen
    have hflat : chunks.flatten ++ ([] : List (Msg (Fr p) G₁)) = evalMsgs ++ openMsgs := by
      simp [chunks, openMsgs]
    rw [hflat] at h
    rw [h]
    rfl
  have htoEipF : encodeContractProof (p := p) E.g1 [Msg.g1 fCom] = E.g1.toEip fCom := rfl
  have htoEipPi : encodeContractProof (p := p) E.g1 [Msg.g1 pi] = E.g1.toEip pi := rfl
  rw [hblocks]
  simp only [chainQueries, squeezeQueries, squeezes, htoEipF, htoEipPi, List.append_nil]
  rfl

/-- **The blocks of the algebra round** on the quotient limbs and the remaining messages: one
    block with the limbs' encoding and squeeze count 1. -/
theorem blocks_go_alg_eq (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (limbMsgs evalMsgs openMsgs : List (Msg (Fr p) G₁))
    (hlimbLen : limbMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs) :
    blocks.go E (algebraRounds vk F) (limbMsgs ++ (evalMsgs ++ openMsgs)) =
      blocksOfChunks E [limbMsgs] [1] := by
  -- Strategy: one round; its take is the limbs (`take_left`) and its drop is the rest
  -- (`drop_left`).
  have hlimbLen' : limbMsgs.length = quotientLimbs vk F := hlimbLen
  have htake : (limbMsgs ++ (evalMsgs ++ openMsgs)).take (quotientLimbs vk F) = limbMsgs := by
    rw [← hlimbLen']
    exact List.take_left
  have hdrop : (limbMsgs ++ (evalMsgs ++ openMsgs)).drop (quotientLimbs vk F) =
      evalMsgs ++ openMsgs := by
    rw [← hlimbLen']
    exact List.drop_left
  unfold algebraRounds blocksOfChunks
  rw [blocks_go_cons, htake, hdrop]
  simp [blocks.go]

/-- **The blocks of the trace rounds** on a scheduled message list are the blocks of the
    phase chunks followed by the blocks of the four tail chunks. -/
theorem blocks_go_trace_eq (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F
      (Midfall.Gen.ProtocolPlan.ofKey vk F))
    (ms : List (Msg (Fr p) G₁))
    (phaseChunks : List (List (Msg (Fr p) G₁)))
    (multMsgs permMsgs trashMsgs rest : List (Msg (Fr p) G₁))
    (hphaseLen : phaseChunks.map List.length =
      ((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.fst))
    (hmultLen : multMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length)
    (hpermLen : permMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
      (Midfall.Gen.ProtocolPlan.lookupComs 0
        (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length)
    (htrashLen : trashMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).trash)
    (hmsEq : ms = phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++ rest)))) :
    blocks.go E (traceRounds vk F) ms =
      blocksOfChunks E phaseChunks
          ((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
            ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.snd) ++
        blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1] := by
  -- Strategy: split the trace chunks as phases plus the four tail chunks, compute their lengths
  -- by `traceRounds_eq_ofKey`, and apply `blocks_go_eq_blocksOfChunks` and
  -- `blocksOfChunks_append`.
  let P := Midfall.Gen.ProtocolPlan.ofKey vk F
  let ps := (P.advicePhases.map List.length).zip (P.challengePhases.map List.length)
  let chunksTrace := phaseChunks ++ [[], multMsgs, permMsgs, trashMsgs]
  have hchunksLen : chunksTrace.map List.length = (traceRounds vk F).map Prod.fst := by
    rw [traceRounds_eq_ofKey vk F hk]
    simp only [chunksTrace, ps, P, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc]
    rw [hphaseLen, hmultLen, hpermLen, htrashLen]
    rfl
  have hmsTrace : ms = chunksTrace.flatten ++ rest := by
    rw [hmsEq]
    simp [chunksTrace, List.append_assoc]
  have hblocks : blocks.go E (traceRounds vk F) ms =
      blocksOfChunks E chunksTrace ((traceRounds vk F).map Prod.snd) := by
    rw [hmsTrace]
    exact blocks_go_eq_blocksOfChunks E (traceRounds vk F) chunksTrace rest hchunksLen
  have hlenPhase : phaseChunks.length = (ps.map Prod.snd).length := by
    have := congrArg List.length hphaseLen
    simpa [ps, List.length_map] using this
  rw [hblocks, traceRounds_eq_ofKey vk F hk]
  simp only [chunksTrace, List.map_append, List.map_cons, List.map_nil, List.append_assoc]
  rw [blocksOfChunks_append E phaseChunks [[], multMsgs, permMsgs, trashMsgs]
    (ps.map Prod.snd) [1, 2, 1, 1] hlenPhase]

/-- Split a scheduled message list into the chunks consumed by the typed first half: the
    phase chunks, multiplicities, permutation products and lookups, trash, quotient limbs,
    evaluations, and the opening messages. -/
theorem decompose_schedule (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (P : Midfall.Gen.ProtocolPlan) (hP : P = Midfall.Gen.ProtocolPlan.ofKey vk F)
    (hcnt : CountsAgree vk F)
    (ms : List (Msg (Fr p) G₁)) (hms : ms.map Msg.slot = schedule vk F) :
    ∃ (phaseChunks : List (List (Msg (Fr p) G₁)))
      (multMsgs permMsgs trashMsgs limbMsgs evalMsgs openMsgs : List (Msg (Fr p) G₁)),
      ms = phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++
             (limbMsgs ++ (evalMsgs ++ openMsgs))))) ∧
      phaseChunks.map List.length =
        (((P.advicePhases.map List.length).zip (P.challengePhases.map List.length)).map Prod.fst) ∧
      multMsgs.length = P.helpers.length ∧
      permMsgs.length = P.permSets + (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length ∧
      trashMsgs.length = P.trash ∧
      limbMsgs.length = P.limbs ∧
      evalMsgs.length = P.evals.length ∧
      openMsgs.map Msg.slot = openReads (pointSetCount vk F) ∧
      (∀ m ∈ phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs)),
        Msg.slot m = .g1) ∧
      (∀ m ∈ limbMsgs, Msg.slot m = .g1) ∧
      (∀ m ∈ evalMsgs, Msg.slot m = .fr) := by
  -- Strategy: split at `points prefixCount`, then `scalars evalCount`, then `openReads`
  -- (`schedule_eq`, `List.map_eq_append_iff`); split the points by `splitChunks` for the phases
  -- and by `take`/`drop` for the remaining rounds; all points/scalars inherit their slot.
  subst hP
  have hms' := hms
  rw [schedule_eq] at hms'
  simp only [List.append_assoc] at hms'
  obtain ⟨mP, mRest, rfl, hPmap, hRestMap⟩ := List.map_eq_append_iff.mp hms'
  obtain ⟨mS, mO, rfl, hSmap, hOmap⟩ := List.map_eq_append_iff.mp hRestMap
  have hPull : ∀ m ∈ mP, Msg.slot m = .g1 := by
    apply all_slot_of_map_replicate
    rw [hPmap]
  have hSall : ∀ m ∈ mS, Msg.slot m = .fr := by
    apply all_slot_of_map_replicate
    rw [hSmap]
  have hmP_len : mP.length = prefixCount vk F := by
    have := congrArg List.length hPmap
    simpa [points] using this
  have hmS_len : mS.length = evalCount vk F := by
    have := congrArg List.length hSmap
    simpa [scalars] using this
  let ps := ((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
    ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)
  let phaseCounts := ps.map Prod.fst
  let phaseChunks := (splitChunks mP phaseCounts).1
  let phaseRest := mP.drop phaseCounts.sum
  have htraceSplit := traceRounds_sum_split vk F
  have hprefix := traceRounds_sum_add_limbs vk F
  have htraceLe : phaseCounts.sum ≤ mP.length := by
    rw [hmP_len, ← hprefix, htraceSplit]
    simp [phaseCounts, ps]
    omega
  have hphaseLen : phaseChunks.map List.length = ps.map Prod.fst := by
    have := splitChunks_lengths phaseCounts mP htraceLe
    simpa [phaseChunks, phaseCounts] using this
  have hphaseFlatten : phaseChunks.flatten = mP.take phaseCounts.sum := by
    simpa [phaseChunks, phaseCounts] using
      (splitChunks_flatten_eq_take phaseCounts mP)
  have hphaseRestLen : phaseRest.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length +
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
          (Midfall.Gen.ProtocolPlan.lookupComs 0
            (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length) +
        (Midfall.Gen.ProtocolPlan.ofKey vk F).trash +
        (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs := by
    dsimp only [phaseRest]
    rw [List.length_drop, hmP_len, ← hprefix, htraceSplit]
    simp [phaseCounts, ps, Midfall.Gen.ProtocolPlan.ofKey]
    omega
  let multK := (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length
  let permK := (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
    (Midfall.Gen.ProtocolPlan.lookupComs 0
      (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length
  let trashK := (Midfall.Gen.ProtocolPlan.ofKey vk F).trash
  let multMsgs := phaseRest.take multK
  let rest2 := phaseRest.drop multK
  let permMsgs := rest2.take permK
  let rest3 := rest2.drop permK
  let trashMsgs := rest3.take trashK
  let limbMsgs := rest3.drop trashK
  have hMultLen : multMsgs.length = multK := by
    dsimp only [multMsgs]
    rw [List.length_take, Nat.min_eq_left (by rw [hphaseRestLen]; omega)]
  have hrest2Len : rest2.length = permK + trashK +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs := by
    dsimp only [rest2]
    rw [List.length_drop, hphaseRestLen]
    simp [multK, permK, trashK]
    omega
  have hrest3Len : rest3.length = trashK +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs := by
    dsimp only [rest3]
    rw [List.length_drop, hrest2Len]
    omega
  have hPermLen : permMsgs.length = permK := by
    dsimp only [permMsgs]
    rw [List.length_take, Nat.min_eq_left (by rw [hrest2Len]; omega)]
  have hTrashLen : trashMsgs.length = trashK := by
    dsimp only [trashMsgs]
    rw [List.length_take, Nat.min_eq_left (by rw [hrest3Len]; omega)]
  have hLimbLen : limbMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs := by
    dsimp only [limbMsgs]
    rw [List.length_drop, hrest3Len]
    omega
  have hEvalLen : mS.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length := by
    rw [hmS_len, evals_length_ofKey vk F hcnt, evalReads_eq]
    simp [scalars]
  -- Membership of the slices in `mP` (hence their slot is `g1`).
  have hMemRest : ∀ m ∈ phaseRest, m ∈ mP := by
    intro m hm; exact List.mem_of_mem_drop hm
  have hMemRest2 : ∀ m ∈ rest2, m ∈ mP := fun m hm =>
    hMemRest m (List.mem_of_mem_drop hm)
  have hMemRest3 : ∀ m ∈ rest3, m ∈ mP := fun m hm =>
    hMemRest2 m (List.mem_of_mem_drop hm)
  have hMemPhase : ∀ m ∈ phaseChunks.flatten, m ∈ mP := by
    intro m hm
    rw [hphaseFlatten] at hm
    exact List.mem_of_mem_take hm
  have hMemMult : ∀ m ∈ multMsgs, m ∈ mP := fun m hm =>
    hMemRest m (List.mem_of_mem_take hm)
  have hMemPerm : ∀ m ∈ permMsgs, m ∈ mP := fun m hm =>
    hMemRest2 m (List.mem_of_mem_take hm)
  have hMemTrash : ∀ m ∈ trashMsgs, m ∈ mP := fun m hm =>
    hMemRest3 m (List.mem_of_mem_take hm)
  have hMemLimb : ∀ m ∈ limbMsgs, m ∈ mP := by
    intro m hm
    dsimp only [limbMsgs] at hm
    exact hMemRest3 m (List.mem_of_mem_drop hm)
  -- Build the decomposition equalities.
  have hPhaseRest : phaseChunks.flatten ++ phaseRest = mP := by
    rw [hphaseFlatten, List.take_append_drop]
  have hRestSplit1 : phaseRest = multMsgs ++ rest2 := by
    change phaseRest = phaseRest.take multK ++ phaseRest.drop multK
    rw [List.take_append_drop]
  have hRestSplit2 : rest2 = permMsgs ++ rest3 := by
    change rest2 = rest2.take permK ++ rest2.drop permK
    rw [List.take_append_drop]
  have hRestSplit3 : rest3 = trashMsgs ++ limbMsgs := by
    change rest3 = rest3.take trashK ++ rest3.drop trashK
    rw [List.take_append_drop]
  have hmsEq : mP ++ (mS ++ mO) =
      phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++
        (limbMsgs ++ (mS ++ mO))))) := by
    conv_lhs => rw [← hPhaseRest]
    rw [hRestSplit1, hRestSplit2, hRestSplit3]
    simp only [List.append_assoc]
  refine ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, mS, mO,
    hmsEq, ?_, ?_, ?_, ?_, ?_, ?_, hOmap, ?_, ?_, ?_⟩
  · simpa [ps] using hphaseLen
  · simpa [multK] using hMultLen
  · simpa [permK] using hPermLen
  · simpa [trashK] using hTrashLen
  · simpa using hLimbLen
  · exact hEvalLen
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hPull m (hMemPhase m hm)
    · rcases List.mem_append.mp hm with hm | hm
      · exact hPull m (hMemMult m hm)
      · rcases List.mem_append.mp hm with hm | hm
        · exact hPull m (hMemPerm m hm)
        · exact hPull m (hMemTrash m hm)
  · intro m hm
    exact hPull m (hMemLimb m hm)
  · exact hSall

/-- **The first half of the typed walk on a scheduled message list**: the trace walk and the
    algebra walk, cut into the schedule chunks. The trace fields and `x` are the chain fields over
    `traceRounds ++ algebraRounds`, the evaluations are the `fr` messages, and the state is the
    chain state followed by the pending evaluation bytes. -/
theorem firstT_run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (P : Midfall.Gen.ProtocolPlan) (hP : P = Midfall.Gen.ProtocolPlan.ofKey vk F)
    (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F P)
    (ms : List (Msg (Fr p) G₁)) (hms : ms.map Msg.slot = schedule vk F) :
    ∃ (phaseChunks : List (List (Msg (Fr p) G₁)))
      (multMsgs permMsgs trashMsgs limbMsgs evalMsgs openMsgs : List (Msg (Fr p) G₁))
      (rd : FirstReads (Fr p) G₁) (s : Sponge (Fr p) G₁),
      ms = phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++
             (limbMsgs ++ (evalMsgs ++ openMsgs))))) ∧
      (firstT (q := p) E.g1 H P vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ =
        some (rd, s) ∧
      let nU := ((((P.advicePhases.map List.length).zip
        (P.challengePhases.map List.length)).map Prod.snd).sum)
      let fields := chainFields (p := p) H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
      rd.pts = msgPoints (phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++
        (trashMsgs ++ limbMsgs)))) ∧
      rd.user = fields.take nU ∧
      rd.theta = fields.getD nU 0 ∧
      rd.beta = fields.getD (nU + 1) 0 ∧
      rd.gamma = fields.getD (nU + 2) 0 ∧
      rd.trash = fields.getD (nU + 3) 0 ∧
      rd.y = fields.getD (nU + 4) 0 ∧
      rd.x = fields.getD (nU + 5) 0 ∧
      rd.evals = msgFrs evalMsgs ∧
      s.state = chainEnd H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
          encodeContractProof (p := p) E.g1 evalMsgs ∧
      s.rest = openMsgs ∧
      phaseChunks.map List.length =
        (((P.advicePhases.map List.length).zip (P.challengePhases.map List.length)).map Prod.fst) ∧
      multMsgs.length = P.helpers.length ∧
      permMsgs.length = P.permSets + (Midfall.Gen.ProtocolPlan.lookupComs 0 P.helpers).length ∧
      trashMsgs.length = P.trash ∧
      limbMsgs.length = P.limbs ∧
      evalMsgs.length = P.evals.length ∧
      openMsgs.map Msg.slot = openReads (pointSetCount vk F) ∧
      (∀ m ∈ phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ trashMsgs)),
        Msg.slot m = .g1) ∧
      (∀ m ∈ limbMsgs, Msg.slot m = .g1) ∧
      (∀ m ∈ evalMsgs, Msg.slot m = .fr) := by
  -- Strategy: split by `decompose_schedule`, run `traceT` (`traceT_run_of_chunks`) and
  -- `algebraT` (`algebraT_run_of_chunks`), glue the runs with `stateT_bind_run_some`, and match
  -- the blocks by `blocks_go_trace_eq`, `blocks_go_alg_eq` and `blocks_go_append`.
  subst hP
  obtain ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, evalMsgs, openMsgs,
    hmsEq, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen, hevalLen, hopenSlots,
    hTraceG1, hLimbG1, hEvalFr⟩ :=
    decompose_schedule vk F (Midfall.Gen.ProtocolPlan.ofKey vk F) rfl hk.counts ms hms
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  let ps := (P0.advicePhases.map List.length).zip (P0.challengePhases.map List.length)
  let nU := (ps.map Prod.snd).sum
  have hnU : nU = (((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
      ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.snd).sum) :=
    rfl
  let phaseBlocks := blocksOfChunks E phaseChunks (ps.map Prod.snd)
  let tailBlocks := blocksOfChunks E [[], multMsgs, permMsgs, trashMsgs] [1, 2, 1, 1]
  let traceBlocks := phaseBlocks ++ tailBlocks
  let algBlock := blocksOfChunks E [limbMsgs] [1]
  let tailRest := limbMsgs ++ (evalMsgs ++ openMsgs)
  have htraceLen : phaseChunks.map List.length = ps.map Prod.fst := hphaseLen
  have hTraceBlocks : blocks.go E (traceRounds vk F) ms = traceBlocks :=
    blocks_go_trace_eq E vk F hk ms phaseChunks multMsgs permMsgs trashMsgs tailRest
      hphaseLen hmultLen hpermLen htrashLen hmsEq
  have hAlgBlocks : blocks.go E (algebraRounds vk F) tailRest = algBlock :=
    blocks_go_alg_eq E vk F limbMsgs evalMsgs openMsgs hlimbLen
  have hBlocksAll : blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms =
      traceBlocks ++ algBlock := by
    rw [blocks_go_append, hTraceBlocks]
    have hchunksLen : (phaseChunks ++ [[], multMsgs, permMsgs, trashMsgs]).map List.length =
        (traceRounds vk F).map Prod.fst := by
      rw [traceRounds_eq_ofKey vk F hk]
      simp only [List.map_append, List.map_cons, List.map_nil, ps, P0, List.append_assoc]
      rw [hphaseLen, hmultLen, hpermLen, htrashLen]
      rfl
    have hflatLen : (phaseChunks ++ [[], multMsgs, permMsgs, trashMsgs]).flatten.length =
        ((traceRounds vk F).map Prod.fst).sum := by
      rw [List.length_flatten, hchunksLen]
    have hmsChunks : ms = (phaseChunks ++ [[], multMsgs, permMsgs, trashMsgs]).flatten ++
        tailRest := by
      rw [hmsEq]
      simp only [tailRest, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.nil_append, List.append_assoc]
    have hdrop : ms.drop ((traceRounds vk F).map Prod.fst).sum = tailRest := by
      rw [hmsChunks, ← hflatLen, List.drop_left]
    rw [hdrop, hAlgBlocks]
  -- The trace run.
  have hTraceRun := traceT_run_of_chunks (p := p) E H P0 (head E vk inst)
    phaseChunks multMsgs permMsgs trashMsgs tailRest hphaseLen hmultLen hpermLen htrashLen
    hTraceG1
  dsimp only at hTraceRun
  obtain ⟨rdTrace, sTrace, hTraceExec, hTracePts, hTraceUser, hTraceTheta,
    hTraceBeta, hTraceGamma, hTraceTrash, hTraceY, hTraceX, hTraceEvals,
    hTraceState, hTraceRest⟩ := hTraceRun
  -- Fields and state of the trace blocks and their append with the algebra block.
  let traceFields := chainFields (p := p) H (head E vk inst) traceBlocks
  let fields := chainFields (p := p) H (head E vk inst) (traceBlocks ++ algBlock)
  have hTraceFieldsLen : traceFields.length = nU + 5 := by
    change (chainFields (p := p) H (head E vk inst) traceBlocks).length = nU + 5
    rw [chainFields_length]
    have hlenPhase : phaseChunks.length = (ps.map Prod.snd).length := by
      have := congrArg List.length hphaseLen
      simpa [ps, P0, List.length_map] using this
    have heq : traceBlocks.map Prod.snd = ps.map Prod.snd ++ [1, 2, 1, 1] := by
      dsimp only [traceBlocks, phaseBlocks, tailBlocks]
      rw [List.map_append, blocksOfChunks_snd E hlenPhase, blocksOfChunks_snd E (by rfl)]
    rw [heq, List.sum_append]
    simp [nU]
  have hFieldsSplit : fields = traceFields ++
      chainFields (p := p) H (chainEnd H (head E vk inst) traceBlocks) algBlock := by
    dsimp only [fields]
    rw [chainFields_append]
  have hChainTrace : traceFields = chainFields (p := p) H (head E vk inst)
      (blocks.go E (traceRounds vk F) ms) := by
    rw [hTraceBlocks]
  -- The algebra run on the tail state.
  have hsTraceEq : sTrace = ⟨chainEnd H (head E vk inst) traceBlocks, tailRest⟩ := by
    cases sTrace with
    | mk st rest =>
      simp only at hTraceState hTraceRest
      rw [hTraceState, hTraceRest]
  have hAlgRun := algebraT_run_of_chunks (p := p) E H P0 rdTrace
    (chainEnd H (head E vk inst) traceBlocks) limbMsgs evalMsgs openMsgs
    hlimbLen hevalLen hLimbG1 hEvalFr
  dsimp only at hAlgRun
  -- The head run.
  have hHead : (headT (q := p) E.g1 vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ =
      some ((), ⟨head E vk inst, ms⟩) := by
    have h := headT_run_eq_head E vk inst (st := Bytes.empty) (rest := ms)
    simpa only [bytes_empty_append] using h
  -- Glue the three runs.
  let rd : FirstReads (Fr p) G₁ :=
    { rdTrace with
      pts := rdTrace.pts ++ msgPoints limbMsgs
      x := frOfDigest (H (chainEnd H (head E vk inst) traceBlocks ++
        encodeContractProof (p := p) E.g1 limbMsgs))
      evals := msgFrs evalMsgs }
  have hTraceExec' : (traceT (q := p) E.g1 H P0).run
      ⟨head E vk inst, ms⟩ =
      some (rdTrace, sTrace) := by
    have h := hTraceExec
    have hrestEq : phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++
        (trashMsgs ++ tailRest))) = ms := by
      rw [hmsEq]
    rw [hrestEq] at h
    exact h
  have hAlgExec : (algebraT (q := p) E.g1 H P0 rdTrace).run
      ⟨chainEnd H (head E vk inst) traceBlocks, tailRest⟩ =
      some (rd, ⟨wordToBytesBE (H (chainEnd H (head E vk inst) traceBlocks ++
          encodeContractProof (p := p) E.g1 limbMsgs)) ++
        encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩) := by
    simpa [rd] using hAlgRun
  -- The final state bytes and the glued run.
  let finalBytes : Bytes := chainEnd H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
      encodeContractProof (p := p) E.g1 evalMsgs
  have hChainEq : chainEnd H (head E vk inst) (traceBlocks ++ algBlock) =
      wordToBytesBE (H (chainEnd H (head E vk inst) traceBlocks ++
        encodeContractProof (p := p) E.g1 limbMsgs)) := by
    rw [chainEnd_append]
    dsimp only [algBlock, blocksOfChunks]
    simp [chainEnd, squeezes]
  have hFinalEq : wordToBytesBE (H (chainEnd H (head E vk inst) traceBlocks ++
        encodeContractProof (p := p) E.g1 limbMsgs)) ++
        encodeContractProof (p := p) E.g1 evalMsgs = finalBytes := by
    rw [← hChainEq, ← hBlocksAll]
  have hFirstRun : (firstT (q := p) E.g1 H P0 vk.transcriptRepr inst).run
      ⟨Bytes.empty, ms⟩ = some (rd, ⟨finalBytes, openMsgs⟩) := by
    unfold firstT bodyT
    change StateT.run (headT (q := p) E.g1 vk.transcriptRepr inst >>= fun _ =>
      traceT (q := p) E.g1 H P0 >>= fun t =>
      algebraT (q := p) E.g1 H P0 t) ⟨Bytes.empty, ms⟩ = _
    rw [stateT_bind_run_some hHead]
    rw [stateT_bind_run_some hTraceExec']
    rw [hsTraceEq, ← hFinalEq]
    exact hAlgExec
  -- The fields of the full first half are those of the trace blocks followed by `x`.
  have hAlgFields : chainFields (p := p) H (chainEnd H (head E vk inst) traceBlocks) algBlock =
      [frOfDigest (H (chainEnd H (head E vk inst) traceBlocks ++
        encodeContractProof (p := p) E.g1 limbMsgs))] := by
    dsimp only [algBlock, blocksOfChunks]
    simp [chainFields, squeezes]
  have hFieldsTarget : chainFields (p := p) H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) =
      traceFields ++ chainFields (p := p) H
        (chainEnd H (head E vk inst) traceBlocks) algBlock := by
    rw [hBlocksAll]
    simpa only [fields] using hFieldsSplit
  have hTraceTheta' : rdTrace.theta = traceFields.getD nU 0 := hTraceTheta
  have hTraceBeta' : rdTrace.beta = traceFields.getD (nU + 1) 0 := hTraceBeta
  have hTraceGamma' : rdTrace.gamma = traceFields.getD (nU + 2) 0 := hTraceGamma
  have hTraceTrash' : rdTrace.trash = traceFields.getD (nU + 3) 0 := hTraceTrash
  have hTraceY' : rdTrace.y = traceFields.getD (nU + 4) 0 := hTraceY
  have hTraceUser' : rdTrace.user = traceFields.take nU := hTraceUser
  have hTracePts' : rdTrace.pts = msgPoints (phaseChunks.flatten ++
      (multMsgs ++ (permMsgs ++ trashMsgs))) := hTracePts
  refine ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, evalMsgs, openMsgs,
    rd, ⟨finalBytes, openMsgs⟩, hmsEq, hFirstRun, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · -- points
    dsimp only [rd]
    rw [hTracePts']
    simp only [msgPoints_append, List.append_assoc]
  · -- user
    dsimp only [rd]
    rw [hTraceUser', hFieldsTarget,
      take_append_of_le _ _ (by have h := hTraceFieldsLen; rw [hnU] at h; omega)]
  · -- theta
    dsimp only [rd]
    rw [hTraceTheta', hFieldsTarget,
      getD_append_left_of_lt _ _ _ (by have h := hTraceFieldsLen; rw [hnU] at h; omega)]
  · -- beta
    dsimp only [rd]
    rw [hTraceBeta', hFieldsTarget,
      getD_append_left_of_lt _ _ _ (by have h := hTraceFieldsLen; rw [hnU] at h; omega)]
  · -- gamma
    dsimp only [rd]
    rw [hTraceGamma', hFieldsTarget,
      getD_append_left_of_lt _ _ _ (by have h := hTraceFieldsLen; rw [hnU] at h; omega)]
  · -- trash
    dsimp only [rd]
    rw [hTraceTrash', hFieldsTarget,
      getD_append_left_of_lt _ _ _ (by have h := hTraceFieldsLen; rw [hnU] at h; omega)]
  · -- y
    dsimp only [rd]
    rw [hTraceY', hFieldsTarget,
      getD_append_left_of_lt _ _ _ (by have h := hTraceFieldsLen; rw [hnU] at h; omega)]
  · -- x
    dsimp only [rd]
    rw [hFieldsTarget]
    have hlenEq : nU + 5 = traceFields.length := by
      have h := hTraceFieldsLen; rw [hnU] at h; omega
    rw [hlenEq, getD_append_left_len_zero, hAlgFields]
    rfl
  · -- evals
    rfl
  · -- state
    rfl
  · -- rest
    rfl
  · exact hphaseLen
  · exact hmultLen
  · exact hpermLen
  · exact htrashLen
  · exact hlimbLen
  · exact hevalLen
  · exact hopenSlots
  · exact hTraceG1
  · exact hLimbG1
  · exact hEvalFr

/-- Two hashes that agree on the chain's queries give the same final state. -/
theorem chainEnd_congr (H H' : Hash) (st : Bytes) (bs : List (Bytes × Nat))
    (h : ∀ q ∈ chainQueries H st bs, H q = H' q) :
    chainEnd H st bs = chainEnd H' st bs := by
  -- Strategy: induction on the blocks; per block `squeezes_congr` gives the same next state,
  -- and the hypothesis restricts to the remaining queries.
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨bytes, s⟩ := b
    have hsq := squeezes_congr H H' (st ++ bytes) s fun q hq =>
      h q (by simp [chainQueries, hq])
    have hst : (squeezes H (st ++ bytes) s).2 = (squeezes H' (st ++ bytes) s).2 :=
      congrArg Prod.snd hsq
    rw [chainEnd, chainEnd, hst]
    exact ih (squeezes H' (st ++ bytes) s).2 fun q hq =>
      h q (by
        simp only [chainQueries, List.mem_append]
        exact Or.inr (by rw [← hst] at hq; exact hq))

/-- Two hashes that agree on the chain's queries give the same field challenges. -/
theorem chainFields_congr (H H' : Hash) (st : Bytes) (bs : List (Bytes × Nat))
    (h : ∀ q ∈ chainQueries H st bs, H q = H' q) :
    chainFields (p := p) H st bs = chainFields (p := p) H' st bs := by
  -- Strategy: as `chainEnd_congr`; the first block's fields agree because its squeezes agree.
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨bytes, s⟩ := b
    have hsq := squeezes_congr H H' (st ++ bytes) s fun q hq =>
      h q (by simp [chainQueries, hq])
    have hst : (squeezes H (st ++ bytes) s).2 = (squeezes H' (st ++ bytes) s).2 :=
      congrArg Prod.snd hsq
    rw [chainFields, chainFields, hsq]
    congr 1
    exact ih (squeezes H' (st ++ bytes) s).2 fun q hq =>
      h q (by
        simp only [chainQueries, List.mem_append]
        exact Or.inr (by rw [← hst] at hq; exact hq))

/-- `chainFields` is `chainDigests` reduced modulo `p`. -/
theorem chainFields_eq_map_chainDigests (H : Hash) (st : Bytes) (bs : List (Bytes × Nat)) :
    chainFields (p := p) H st bs = (chainDigests H st bs).map frOfDigest := by
  -- Strategy: induction on the blocks, generalising the state; map the squeeze digests and push
  -- the map through append.
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    obtain ⟨bytes, s⟩ := b
    simp only [chainFields, chainDigests, List.map_append, ih (squeezes H (st ++ bytes) s).2]

/-- `blocks.go` returns one block per round. -/
theorem blocks_go_length (E : VerifierEnv p G₁ G₂ Gₜ) (rs : List (Nat × Nat))
    (ms : List (Msg (Fr p) G₁)) : (blocks.go E rs ms).length = rs.length := by
  -- Strategy: induction on the rounds.
  induction rs generalizing ms with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k, s⟩ := r
    simp only [List.length_cons, blocks.go, ih]

/-- The squeeze counts of `blocks.go` are those of the rounds. -/
theorem blocks_go_map_snd (E : VerifierEnv p G₁ G₂ Gₜ) (rs : List (Nat × Nat))
    (ms : List (Msg (Fr p) G₁)) :
    (blocks.go E rs ms).map Prod.snd = rs.map Prod.snd := by
  -- Strategy: induction on the rounds.
  induction rs generalizing ms with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨k, s⟩ := r
    simp only [List.map_cons, blocks.go, ih]

/-- Looking up a position after dropping a prefix. -/
theorem getD_drop {α : Type} (l : List α) (n k : Nat) (d : α) :
    (l.drop n).getD k d = l.getD (n + k) d := by
  -- Strategy: induction on the dropped prefix; `List.getD_cons_succ` strips one element.
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp [List.getD]
    | cons a l =>
      rw [List.drop_succ_cons, ih l, Nat.succ_add, List.getD_cons_succ]

/-- The chain fields over the whole run are the fields of `traceRounds ++ algebraRounds`,
    followed by the fields of the opening rounds. -/
theorem chainFields_blocks_split (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    chainFields (p := p) H (ByteArray.empty : Bytes) (blocks E vk F inst ms) =
      chainFields (p := p) H (head E vk inst)
          (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
        chainFields (p := p) H
          (chainEnd H (head E vk inst)
            (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms))
          (blocks.go E (openingRounds vk F)
            (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum)) := by
  -- Strategy: `chainFields_blocks`, `rounds_eq_parts`, `blocks_go_append`,
  -- `chainFields_append`.
  rw [chainFields_blocks]
  have hr : rounds vk F =
      (traceRounds vk F ++ algebraRounds vk F) ++ openingRounds vk F := by
    rw [rounds_eq_parts]
  rw [hr, blocks_go_append, chainFields_append]

/-- The queries of the first block include the head prefix. -/
theorem chainQueries_blocks (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    chainQueries H (ByteArray.empty : Bytes) (blocks E vk F inst ms) =
      chainQueries H (head E vk inst) (blocks.go E (rounds vk F) ms) := by
  -- Strategy: split off the first round and cancel the empty prefix.
  obtain ⟨⟨k, s⟩, rs, hr⟩ := List.exists_cons_of_ne_nil (rounds_ne_nil vk F)
  simp only [blocks, hr, blocks_go_cons, chainQueries, ByteArray.empty_append]

/-- The chain queries of the whole run are those of `traceRounds ++ algebraRounds`, then those
    of the opening rounds. -/
theorem chainQueries_blocks_split (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    chainQueries H (ByteArray.empty : Bytes) (blocks E vk F inst ms) =
      chainQueries H (head E vk inst)
          (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
        chainQueries H
          (chainEnd H (head E vk inst)
            (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms))
          (blocks.go E (openingRounds vk F)
            (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum)) := by
  -- Strategy: `chainQueries_blocks`, `rounds_eq_parts`, `blocks_go_append`,
  -- `chainQueries_append`.
  rw [chainQueries_blocks]
  have hr : rounds vk F =
      (traceRounds vk F ++ algebraRounds vk F) ++ openingRounds vk F := by
    rw [rounds_eq_parts]
  rw [hr, blocks_go_append, chainQueries_append]

/-- `prefixCount` is the sum of the chunk lengths of the typed first half. -/
theorem prefixCount_eq_traceParts (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    prefixCount vk F =
      (((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.fst).sum) +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length +
      ((Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
        (Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length) +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).trash +
      (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs := by
  -- Strategy: combine `traceRounds_sum_add_limbs` and `traceRounds_sum_split`.
  have h1 := traceRounds_sum_add_limbs vk F
  have h2 := traceRounds_sum_split vk F
  rw [h2] at h1
  simpa [Midfall.Gen.ProtocolPlan.ofKey] using h1.symm

/-- The point and evaluation lists read by any successful typed first half are fixed slices of
    the message list: the first `prefixCount` points and the next `evalReads.length` scalars. -/
theorem firstT_run_pts_evals (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F
      (Midfall.Gen.ProtocolPlan.ofKey vk F))
    (ms : List (Msg (Fr p) G₁))
    (phaseChunks : List (List (Msg (Fr p) G₁)))
    (multMsgs permMsgs trashMsgs limbMsgs evalMsgs openMsgs : List (Msg (Fr p) G₁))
    (rd : FirstReads (Fr p) G₁)
    (hmsEq : ms = phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++
      (limbMsgs ++ (evalMsgs ++ openMsgs))))))
    (hphaseLen : phaseChunks.map List.length =
      ((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.fst))
    (hmultLen : multMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length)
    (hpermLen : permMsgs.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
        (Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length)
    (htrashLen : trashMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).trash)
    (hlimbLen : limbMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs)
    (hevalLen : evalMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (hPts : rd.pts = msgPoints (phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++
      (trashMsgs ++ limbMsgs)))))
    (hEvals : rd.evals = msgFrs evalMsgs) :
    rd.pts = msgPoints (ms.take (prefixCount vk F)) ∧
    rd.evals = msgFrs ((ms.drop (prefixCount vk F)).take (evalReads vk F).length) := by
  -- Strategy: the chunk lengths add to `prefixCount`; split the message list at that point.
  let Ppre : List (Msg (Fr p) G₁) := phaseChunks.flatten ++
    (multMsgs ++ (permMsgs ++ (trashMsgs ++ limbMsgs)))
  have hPpreLen : Ppre.length = prefixCount vk F := by
    dsimp only [Ppre]
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_flatten, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen,
      prefixCount_eq_traceParts]
    omega
  have hmsSplit : ms = Ppre ++ (evalMsgs ++ openMsgs) := by
    rw [hmsEq]
    dsimp only [Ppre]
    simp only [List.append_assoc]
  have hPreEq : ms.take (prefixCount vk F) = Ppre := by
    rw [hmsSplit, ← hPpreLen, List.take_left]
  have hDropEq : ms.drop (prefixCount vk F) = evalMsgs ++ openMsgs := by
    rw [hmsSplit, ← hPpreLen, List.drop_left]
  have hEvalLenEq : (evalReads vk F).length = evalMsgs.length := by
    rw [← evals_length_ofKey vk F hk.counts]
    exact hevalLen.symm
  have hTakeEval : (ms.drop (prefixCount vk F)).take (evalReads vk F).length = evalMsgs := by
    rw [hDropEq, hEvalLenEq, List.take_left]
  constructor
  · rw [hPts, hPreEq]
  · rw [hEvals, hTakeEval]

/-- **The Reference first half follows the typed first half** for the key's own plan: the same
    `Follows` composition as `first_follows`, without a `Plan` argument. -/
theorem firstT_follows_scheduled (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (hE : EnvOk E F) (hk : KeyShape vk F) (hni : inst.size < 2 ^ 31) :
    Follows E H
      (fun v (b : FirstReads (Fr p) G₁) =>
        b.pts.length + 2 = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length ∧
        b.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length ∧
        b.user.length =
          (Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.flatten.length ∧
        ∀ o : OpenReads (Fr p) G₁,
          v = (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk (.ofParts b o),
            algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst (.ofParts b o)))
      (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst))
      (firstT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F) vk.transcriptRepr inst) := by
  -- Strategy: as `first_follows` (`Stages/TranscriptV.lean`), using `parseTrace_follows'`
  -- and `readAlgebra_follows'` at the key's plan.
  unfold prepareUpToAlgebra firstT bodyT
  rw [← bind_assoc]
  refine Follows.bind (parseTrace_follows' hE.codec hk.trace inst) fun tr a ⟨h1, h2, h3⟩ => ?_
  rw [ite_eq_left hk.trace.committed]
  dsimp only
  have h4 : (solCommitted : Array (Array G₁)).isEmpty = false := by simp [solCommitted]
  have h5 : ((solCommitted : Array (Array G₁))[0]?.map fun r => r.size).getD 0 = 1 := by
    simp [solCommitted]
  have h6 : (solInstances inst).size = 1 := by simp [solInstances]
  rw [h4, h5, h6, ite_eq_right Bool.false_ne_true, ← bind_pure (algebraT _ _ _ _)]
  refine Follows.bind (readAlgebra_follows' hE.small hE.codec hk.trace inst hni tr a h1 h3)
    fun alg b ⟨h7, h8, h9⟩ => Follows.pure ⟨h7, h8, ?_, fun o => ?_⟩
  · have h := (h9 ⟨0, 0, 1, 0, [], 0, 1⟩).1.user
    rw [← h2, ← h]
    rfl
  · obtain ⟨h10, h11⟩ := h9 o
    rw [h11, h3 _ h10]

/-- The Reference's starting transcript is the typed starting sponge, for every prime `p`. -/
theorem same_start_generic (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (ms : List (Msg (Fr p) G₁)) :
    SameSponge E H (Transcript.initWithHash H (msgsWire E ms)) ⟨Bytes.empty, ms⟩ :=
  ⟨rfl, rfl, Bytes.empty, (ByteArray.empty_append (b := msgsWire E ms)).symm, rfl⟩

/-- **The connection between the Reference first half and the typed one** on a successful run:
    the trace and algebra records are those made by name from the typed reads, and the transcripts
    are in the same sponge state. -/
theorem firstT_mirror (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (hE : EnvOk E F) (hk : KeyShape vk F) (hni : inst.size < 2 ^ 31)
    (ms : List (Msg (Fr p) G₁))
    (rd : FirstReads (Fr p) G₁) (s : Sponge (Fr p) G₁)
    (hfirst : (firstT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F)
      vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ = some (rd, s))
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    let o₀ : OpenReads (Fr p) G₁ := ⟨0, 0, 1, 0, [], 0, 1⟩
    tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk (.ofParts rd o₀) ∧
    alg = algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst (.ofParts rd o₀) ∧
    SameSponge E H t₁ s ∧
    rd.pts.length + 2 = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length ∧
    rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length ∧
    rd.user.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.flatten.length := by
  -- Strategy: `firstT_follows_scheduled` applied to the typed run; `hrun` identifies the
  -- Reference output and state; extract the components of the relation.
  dsimp only
  have hsame0 := same_start_generic E H ms
  obtain ⟨v, t', hprep, hRel, hsSame⟩ :=
    (firstT_follows_scheduled E H F vk inst hE hk hni)
      (Transcript.initWithHash H (msgsWire E ms)) ⟨Bytes.empty, ms⟩ rd s hsame0 hfirst
  unfold runUpToAlgebra at hrun
  rw [hrun] at hprep
  simp only [Except.ok.injEq, Prod.mk.injEq] at hprep
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hprep
  obtain ⟨hptsLen, hevalsLen, huserLen, hRO⟩ := hRel
  have hR := hRO ⟨0, 0, 1, 0, [], 0, 1⟩
  exact ⟨congrArg Prod.fst hR, congrArg Prod.snd hR, hsSame, hptsLen, hevalsLen, huserLen⟩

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
  -- Strategy: get the typed first half (`firstT_run`) and the Reference equality
  -- (`firstT_mirror`). `Abs.challenges` reads the chain fields over the whole run, whose first
  -- `nU + 6` entries are the fields over `traceRounds ++ algebraRounds`; these are the typed
  -- values, and `scatter_named` turns the phase-order user challenges into `traceOf`'s array.
  obtain ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, evalMsgs, openMsgs,
    rd, s, hmsEq, hfirstRun, hrest⟩ :=
    firstT_run E H F vk inst (Midfall.Gen.ProtocolPlan.ofKey vk F) rfl hk.trace ms hms
  dsimp only at hrest
  obtain ⟨hPts, hUser, hTheta, hBeta, hGamma, hTrash, hY, hX, hEvals, hState, hRest,
    hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen, hevalLen, hopenSlots,
    hTraceG1, hLimbG1, hEvalFr⟩ := hrest
  obtain ⟨htr, halg, hSame, hptsLen, hevalsLen, huserLen⟩ :=
    firstT_mirror E H F vk inst hE hk hni ms rd s hfirstRun tr alg t₁ hrun
  let rdFull : Reads (Fr p) G₁ := .ofParts rd ⟨0, 0, 1, 0, [], 0, 1⟩
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  let ps := (P0.advicePhases.map List.length).zip (P0.challengePhases.map List.length)
  let nU := (ps.map Prod.snd).sum
  let fieldsPrefix := chainFields (p := p) H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let openingFields := chainFields (p := p) H
    (chainEnd H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms))
    (blocks.go E (openingRounds vk F)
      (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum))
  have hfieldsPrefixLen : fieldsPrefix.length = nU + 6 := by
    dsimp only [fieldsPrefix]
    rw [chainFields_length, blocks_go_map_snd, traceRounds_eq_ofKey vk F hk.trace]
    simp [algebraRounds, ps, nU, P0, List.sum_append, List.map_append, List.append_assoc]
  have hps_snd : ps.map Prod.snd = P0.challengePhases.map List.length := by
    dsimp only [ps, P0]
    exact List.map_snd_zip (by simp [Midfall.Gen.ProtocolPlan.ofKey])
  have hchLen : P0.challengePhases.map List.length =
      vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph) := by
    simp only [P0, Midfall.Gen.ProtocolPlan.ofKey, List.map_map]
    congr 1
    funext ph
    exact (phaseChallenges_eq_gen_length vk.cs hk.trace.challengeSize ph).symm
  have hnUeq : nU = (vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph)).sum := by
    dsimp only [nU]
    rw [hps_snd, hchLen]
  -- Full chain fields and their prefix relation.
  let csFull : List (Fr p) :=
    (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest
  let fieldsAll : List (Fr p) :=
    chainFields (p := p) H (head E vk inst) (blocks.go E (rounds vk F) ms)
  have hcsFull : csFull = fieldsAll := by
    dsimp only [csFull, fieldsAll]
    rw [← chainFields_eq_map_chainDigests, chainFields_blocks]
  have hfieldsAll : fieldsAll = fieldsPrefix ++ openingFields := by
    have h1 : fieldsAll = chainFields (p := p) H (ByteArray.empty : Bytes)
        (blocks E vk F inst ms) := (chainFields_blocks E H vk F inst ms).symm
    rw [h1]
    dsimp only [fieldsPrefix, openingFields]
    exact chainFields_blocks_split E H F vk inst ms
  have hAllActual : (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest =
      fieldsPrefix ++ openingFields := by
    simpa only [csFull] using hcsFull.trans hfieldsAll
  have hTake : csFull.take nU = rdFull.user := by
    rw [hcsFull, hfieldsAll,
      take_append_of_le _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hUser.symm
  have hTakeActual : List.take nU
      (List.map frOfDigest (chainDigests H ByteArray.empty (blocks E vk F inst ms))) =
      rdFull.user := by
    rw [hAllActual, take_append_of_le _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hUser.symm
  have hUserIdx : (vk.cs.phases.flatMap fun ph =>
      (List.range vk.cs.numChallenges).filter fun i =>
        (vk.cs.challengePhase[i]?.map (·.val)) == some ph.val) =
      P0.challengePhases.flatten := by
    congr 1
  have hUserNodup : P0.challengePhases.flatten.Nodup := by
    simpa [P0, Midfall.Gen.ProtocolPlan.ofKey] using
      (Midfall.Proofs.Algebra.Stages.challenges_nodup vk.cs)
  have huserLen' : rdFull.user.length = P0.challengePhases.flatten.length := by
    dsimp only [rdFull, Reads.ofParts, P0]
    exact huserLen
  have hUserMap : (vk.cs.phases.flatMap fun ph =>
      (List.range vk.cs.numChallenges).filter fun i =>
        (vk.cs.challengePhase[i]?.map (·.val)) == some ph.val).map
        (fun j => rdFull.userNamed P0 j) = rdFull.user := by
    rw [hUserIdx]
    simpa [Reads.userNamed] using
      (Midfall.Proofs.Algebra.Stages.map_getD_idxOf hUserNodup
        (vs := rdFull.user) (d := 0) huserLen')
  have hUserMem : ∀ i < vk.cs.numChallenges,
      i ∈ (vk.cs.phases.flatMap fun ph =>
        (List.range vk.cs.numChallenges).filter fun i =>
          (vk.cs.challengePhase[i]?.map (·.val)) == some ph.val) := by
    intro i hi
    have h := Midfall.Proofs.Algebra.Stages.mem_challenges (cs := vk.cs)
      hk.trace.challengeSize hk.trace.challenges hi
    simpa [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.phaseChallenges] using h
  have hUserScatter :=
    Midfall.Proofs.Algebra.Stages.scatter_named (A := Fr p) (n := vk.cs.numChallenges)
      (d := 0) (g := fun j => rdFull.userNamed P0 j) hUserMap hUserMem
  -- `Abs.challenges` evaluates to these values.
  have hAbsUser : (Abs.challenges H E F vk inst ms).user.toList =
      (List.range vk.cs.numChallenges).map (fun j => rdFull.userNamed P0 j) := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hTakeActual, hUserScatter]
  have hAbsTheta : (Abs.challenges H E F vk inst ms).θ = rd.theta := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hAllActual]
    -- `csFull.drop nU` has `theta` at position 0
    change ((fieldsPrefix ++ openingFields).drop nU).getD 0 0 = rd.theta
    rw [getD_drop]
    rw [Nat.add_zero]
    rw [getD_append_left_of_lt _ _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hTheta.symm
  have hAbsBeta : (Abs.challenges H E F vk inst ms).β = rd.beta := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hAllActual]
    change ((fieldsPrefix ++ openingFields).drop nU).getD 1 0 = rd.beta
    rw [getD_drop, getD_append_left_of_lt _ _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hBeta.symm
  have hAbsGamma : (Abs.challenges H E F vk inst ms).γ = rd.gamma := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hAllActual]
    change ((fieldsPrefix ++ openingFields).drop nU).getD 2 0 = rd.gamma
    rw [getD_drop, getD_append_left_of_lt _ _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hGamma.symm
  have hAbsTrash : (Abs.challenges H E F vk inst ms).trash = rd.trash := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hAllActual]
    change ((fieldsPrefix ++ openingFields).drop nU).getD 3 0 = rd.trash
    rw [getD_drop, getD_append_left_of_lt _ _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hTrash.symm
  have hAbsY : (Abs.challenges H E F vk inst ms).y = rd.y := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hAllActual]
    change ((fieldsPrefix ++ openingFields).drop nU).getD 4 0 = rd.y
    rw [getD_drop, getD_append_left_of_lt _ _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hY.symm
  have hAbsX : (Abs.challenges H E F vk inst ms).x = rd.x := by
    dsimp only [Abs.challenges]
    rw [← hnUeq, hAllActual]
    change ((fieldsPrefix ++ openingFields).drop nU).getD 5 0 = rd.x
    rw [getD_drop, getD_append_left_of_lt _ _ _ (by rw [hfieldsPrefixLen]; omega)]
    exact hX.symm
  -- The Reference records are those by name.
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- user array
    rw [htr, hAbsUser]
    simp [traceOf, rdFull, P0]
  · rw [htr, hAbsTheta]; rfl
  · rw [htr, hAbsBeta]; rfl
  · rw [htr, hAbsGamma]; rfl
  · rw [htr, hAbsTrash]; rfl
  · rw [htr, hAbsY]; rfl
  · rw [halg, hAbsX]; rfl

/-- Two transcripts that differ only in the hash function: same state, buffer, position and
    log. -/
structure TAgree (H H' : Hash) (t t' : Transcript) : Prop where
  /-- The first hash. -/
  hash1 : t.hash = H
  /-- The second hash. -/
  hash2 : t'.hash = H'
  /-- Same absorbed state. -/
  state : t.state = t'.state
  /-- Same proof bytes. -/
  buffer : t.buffer = t'.buffer
  /-- Same cursor. -/
  pos : t.pos = t'.pos
  /-- Same read log. -/
  log : t.log = t'.log

/-- The initial transcripts with two hashes are related. -/
theorem tAgree_init (H H' : Hash) (bytes : Bytes) :
    TAgree H H' (Transcript.initWithHash H bytes) (Transcript.initWithHash H' bytes) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The same transcript with its hash function replaced. -/
def rehash (H' : Hash) (t : Transcript) : Transcript := { t with hash := H' }

/-- A successful read keeps the hash function. -/
theorem read_hash {T : Type} (hsh : Midfall.Halo2.Hashable T)
    {t : Transcript} {v : T} {t2 : Transcript} (h2 : t.read hsh = .ok (v, t2)) :
    t2.hash = t.hash := by
  -- Strategy: follow the branches of `Transcript.read`; `common` and the log push leave the hash.
  unfold Transcript.read at h2
  split at h2
  · cases h2
  · rename_i repr _
    split at h2
    · cases h2
    · rename_i val _
      cases h2
      rfl

/-- Reading on a rehashed transcript gives the same value and the rehashed next transcript. -/
theorem read_rehash {T : Type} (hsh : Midfall.Halo2.Hashable T) (H' : Hash)
    {t : Transcript} {v : T} {t2 : Transcript} (h2 : t.read hsh = .ok (v, t2)) :
    (rehash H' t).read hsh = .ok (v, rehash H' t2) := by
  -- Strategy: `Transcript.read` never inspects the hash; unfold and follow the same branches.
  unfold Transcript.read at h2 ⊢
  cases hbt : bytesTake t.buffer t.pos hsh.width with
  | none => simp [hbt] at h2
  | some repr =>
    cases hrr : hsh.readRepr? repr with
    | none => simp [hbt, hrr] at h2
    | some val =>
      simp only [hbt, hrr, Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp [rehash, Transcript.common, hbt, hrr]

/-- Reading on a rehashed transcript fails with the same error. -/
theorem read_rehash_error {T : Type} (hsh : Midfall.Halo2.Hashable T) (H' : Hash)
    {t : Transcript} {e : Fault} (h2 : t.read hsh = .error e) :
    (rehash H' t).read hsh = .error e := by
  -- Strategy: as `read_rehash`, following the failure branches.
  unfold Transcript.read at h2 ⊢
  cases hbt : bytesTake t.buffer t.pos hsh.width with
  | none => simpa [rehash, hbt] using h2
  | some repr =>
    cases hrr : hsh.readRepr? repr with
    | none => simpa [rehash, hbt, hrr] using h2
    | some val => simp [hbt, hrr] at h2

/-- Two related transcripts: `t'` is `rehash H' t`, `t` uses `H`, and the hash fields agree. -/
theorem TAgree.rehash_eq {H H' : Hash} {t t' : Transcript} (h : TAgree H H' t t') :
    t' = rehash H' t := by
  -- Strategy: fields are equal except the hash, which `rehash` replaces by `H'`.
  obtain ⟨hH, hH', hst, hbuf, hpos, hlog⟩ := h
  cases t with | mk st buf pos has log =>
  cases t' with | mk st' buf' pos' has' log' =>
  dsimp only at hH hH' hst hbuf hpos hlog ⊢
  subst hst; subst hbuf; subst hpos; subst hlog; subst hH'
  rfl

/-- A read on related transcripts has the same outcome and keeps them related. -/
theorem read_rel {T : Type} (hsh : Midfall.Halo2.Hashable T) {H H' : Hash} {t t' : Transcript}
    (h : TAgree H H' t t') :
    (∀ e, t.read hsh = .error e → t'.read hsh = .error e) ∧
    (∀ v t2, t.read hsh = .ok (v, t2) →
      ∃ t2', t'.read hsh = .ok (v, t2') ∧ TAgree H H' t2 t2') := by
  -- Strategy: rewrite `t'` as `rehash H' t`; `read_rehash` translates the read; rebuild the
  -- agreement of the next transcripts.
  have ht' := h.rehash_eq
  constructor
  · intro e he
    rw [ht']
    exact read_rehash_error hsh H' he
  · intro v t2 h2
    refine ⟨rehash H' t2, ?_, ?_⟩
    · rw [ht']
      exact read_rehash hsh H' h2
    · have hhash : t2.hash = H := by
        rw [read_hash hsh h2]
        exact h.hash1
      exact ⟨hhash, rfl, rfl, rfl, rfl, rfl⟩

/-- Two splits of the same list at equal prefix lengths have equal prefix and suffix. -/
theorem append_eq_of_eq_append {α : Type} {a b a' b' : List α}
    (h : a ++ b = a' ++ b') (hlen : a.length = a'.length) : a = a' ∧ b = b' := by
  -- Strategy: both prefixes are the take of the common list at the same length; both suffixes
  -- are its drop at that length.
  constructor
  · calc
      a = (a ++ b).take a.length := (List.take_left (l₁ := a) (l₂ := b)).symm
      _ = (a' ++ b').take a'.length := by rw [h, hlen]
      _ = a' := List.take_left
  · calc
      b = (a ++ b).drop a.length := (List.drop_left (l₁ := a) (l₂ := b)).symm
      _ = (a' ++ b').drop a'.length := by rw [h, hlen]
      _ = b' := List.drop_left

/-- A list of chunks is determined by its lengths and its flattened list. -/
theorem chunks_eq_of_flatten_lengths {α : Type} :
    ∀ (cs cs' : List (List α)) (ls : List Nat),
      cs.map List.length = ls → cs'.map List.length = ls →
      cs.flatten = cs'.flatten → cs = cs' := by
  -- Strategy: induction on the common length list; the first chunks are the take of the common
  -- flatten at the common first length, and the remaining chunks are handled recursively.
  intro cs cs' ls
  induction ls generalizing cs cs' with
  | nil =>
    intro h1 h2 _
    cases cs with
    | nil =>
      cases cs' with
      | nil => rfl
      | cons _ _ => simp at h2
    | cons _ _ => simp at h1
  | cons k ks ih =>
    intro h1 h2 hflat
    cases cs with
    | nil => simp at h1
    | cons c cs =>
      cases cs' with
      | nil => simp at h2
      | cons c' cs' =>
        simp only [List.map_cons, List.cons.injEq] at h1 h2
        obtain ⟨hcLen, hcsLen⟩ := h1
        obtain ⟨hc'Len, hcs'Len⟩ := h2
        have hcl : c.length = c'.length := by
          calc c.length = k := by simpa using hcLen
            _ = c'.length := by simpa using hc'Len.symm
        have hflatCons : c ++ cs.flatten = c' ++ cs'.flatten := by
          simpa only [List.flatten_cons] using hflat
        obtain ⟨hcc, hrest⟩ := append_eq_of_eq_append hflatCons hcl
        congr 1
        exact ih cs cs' hcsLen hcs'Len hrest

/-- The trace-plus-algebra message count is `prefixCount`. -/
theorem prefix_sum_eq_prefixCount (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum = prefixCount vk F := by
  -- Strategy: append the two round lists, rewrite `traceRounds_sum_add_limbs`, and identify the
  -- algebra round's count with `quotientLimbs`.
  rw [List.map_append, List.sum_append]
  simp only [algebraRounds, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  rw [traceRounds_sum_add_limbs]

/-- The messages after the trace and algebra rounds are the evaluations followed by the opening
    messages. -/
theorem drop_prefixCount_eq (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (phaseChunks : List (List (Msg (Fr p) G₁)))
    (multMsgs permMsgs trashMsgs limbMsgs evalMsgs openMsgs : List (Msg (Fr p) G₁))
    (ms : List (Msg (Fr p) G₁))
    (hmsEq : ms = phaseChunks.flatten ++ (multMsgs ++ (permMsgs ++ (trashMsgs ++
      (limbMsgs ++ (evalMsgs ++ openMsgs))))))
    (hphaseLen : phaseChunks.map List.length =
      ((((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.map List.length).zip
        ((Midfall.Gen.ProtocolPlan.ofKey vk F).challengePhases.map List.length)).map Prod.fst))
    (hmultLen : multMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length)
    (hpermLen : permMsgs.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets +
        (Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length)
    (htrashLen : trashMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).trash)
    (hlimbLen : limbMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs) :
    ms.drop (prefixCount vk F) = evalMsgs ++ openMsgs := by
  -- Strategy: set `Ppre` to the prefix before the evaluations and show its length is
  -- `prefixCount`; `List.drop_left` then cancels it.
  let Ppre : List (Msg (Fr p) G₁) := phaseChunks.flatten ++
    (multMsgs ++ (permMsgs ++ (trashMsgs ++ limbMsgs)))
  have hPpreLen : Ppre.length = prefixCount vk F := by
    dsimp only [Ppre]
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      List.length_flatten, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen,
      prefixCount_eq_traceParts]
    omega
  have hmsSplit : ms = Ppre ++ (evalMsgs ++ openMsgs) := by
    rw [hmsEq]
    dsimp only [Ppre]
    simp only [List.append_assoc]
  rw [hmsSplit, ← hPpreLen, List.drop_left]

/-- **The typed first half is independent of the hash outside its chain queries**: two hashes
    that agree on the chain queries of the trace-plus-algebra blocks give the same first-half
    reads and the same final typed sponge. -/
theorem firstT_eq_of_queries (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F)
    (h : ∀ q ∈ chainQueries H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms), H q = H' q) :
    ∃ (rd : FirstReads (Fr p) G₁) (s : Sponge (Fr p) G₁),
      (firstT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F)
        vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ = some (rd, s) ∧
      (firstT (q := p) E.g1 H' (Midfall.Gen.ProtocolPlan.ofKey vk F)
        vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ = some (rd, s) := by
  -- Strategy: obtain the decompositions for `H` and `H'` from `firstT_run`; the chunk list is
  -- determined by the message list and the fixed chunk lengths (`chunks_eq_of_flatten_lengths`),
  -- and every field is a `chainFields` slice or a message list, equal by `chainFields_congr` and
  -- `chainEnd_congr`.
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  have hrun := firstT_run (p := p) E H F vk inst P0 rfl hk.trace ms hms
  obtain ⟨pc1, mult1, perm1, trash1, limb1, eval1, open1, rd1, s1,
    hms1, hrun1, r1⟩ := hrun
  dsimp only at r1
  obtain ⟨hpts1, huser1, htheta1, hbeta1, hgamma1, htrash1, hy1, hx1, hevals1,
    hstate1, hrest1, hphase1, hmult1L, hperm1L, htrash1L, hlimb1L, heval1L,
    hopen1, -, -, -⟩ := r1
  have hrun2 := firstT_run (p := p) E H' F vk inst P0 rfl hk.trace ms hms
  obtain ⟨pc2, mult2, perm2, trash2, limb2, eval2, open2, rd2, s2,
    hms2, hrun2', r2⟩ := hrun2
  dsimp only at r2
  obtain ⟨hpts2, huser2, htheta2, hbeta2, hgamma2, htrash2, hy2, hx2, hevals2,
    hstate2, hrest2, hphase2, hmult2L, hperm2L, htrash2L, hlimb2L, heval2L,
    hopen2, -, -, -⟩ := r2
  -- Equality of the chunk decompositions.
  have hrestEq : mult1 ++ (perm1 ++ (trash1 ++ (limb1 ++ (eval1 ++ open1)))) =
      mult2 ++ (perm2 ++ (trash2 ++ (limb2 ++ (eval2 ++ open2)))) := by
    have hflat : pc1.flatten ++ (mult1 ++ (perm1 ++ (trash1 ++ (limb1 ++
        (eval1 ++ open1))))) =
        pc2.flatten ++ (mult2 ++ (perm2 ++ (trash2 ++ (limb2 ++ (eval2 ++ open2))))) := by
      rw [← hms1, ← hms2]
    have hpcLenEq : pc1.map List.length = pc2.map List.length := hphase1.trans hphase2.symm
    have hflatLen : pc1.flatten.length = pc2.flatten.length := by
      rw [List.length_flatten, List.length_flatten, hpcLenEq]
    obtain ⟨hpcFlat, hrestEq⟩ := append_eq_of_eq_append hflat hflatLen
    have hpcEq : pc1 = pc2 :=
      chunks_eq_of_flatten_lengths pc1 pc2 (pc1.map List.length) rfl hpcLenEq.symm hpcFlat
    -- `hpcEq` is not needed in the tail, but is used below for `pts`.
    have hpcEq_saved : pc1 = pc2 := hpcEq
    -- tail splits
    have hmultEq : mult1 = mult2 := by
      exact (append_eq_of_eq_append hrestEq (hmult1L.trans hmult2L.symm)).1
    have hrest1' : perm1 ++ (trash1 ++ (limb1 ++ (eval1 ++ open1))) =
        perm2 ++ (trash2 ++ (limb2 ++ (eval2 ++ open2))) :=
      (append_eq_of_eq_append hrestEq (hmult1L.trans hmult2L.symm)).2
    have hpermEq : perm1 = perm2 :=
      (append_eq_of_eq_append hrest1' (hperm1L.trans hperm2L.symm)).1
    have hrest2' : trash1 ++ (limb1 ++ (eval1 ++ open1)) =
        trash2 ++ (limb2 ++ (eval2 ++ open2)) :=
      (append_eq_of_eq_append hrest1' (hperm1L.trans hperm2L.symm)).2
    have htrashEq : trash1 = trash2 :=
      (append_eq_of_eq_append hrest2' (htrash1L.trans htrash2L.symm)).1
    have hrest3' : limb1 ++ (eval1 ++ open1) = limb2 ++ (eval2 ++ open2) :=
      (append_eq_of_eq_append hrest2' (htrash1L.trans htrash2L.symm)).2
    have hlimbEq : limb1 = limb2 :=
      (append_eq_of_eq_append hrest3' (hlimb1L.trans hlimb2L.symm)).1
    have hrest4' : eval1 ++ open1 = eval2 ++ open2 :=
      (append_eq_of_eq_append hrest3' (hlimb1L.trans hlimb2L.symm)).2
    have hevalEq : eval1 = eval2 :=
      (append_eq_of_eq_append hrest4' (heval1L.trans heval2L.symm)).1
    have hopenEq : open1 = open2 :=
      (append_eq_of_eq_append hrest4' (heval1L.trans heval2L.symm)).2
    rw [hmultEq, hpermEq, htrashEq, hlimbEq, hevalEq, hopenEq]
  -- fields and state equalities.
  have hfieldsEq : chainFields (p := p) H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) =
      chainFields (p := p) H' (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) :=
    chainFields_congr H H' (head E vk inst) _ h
  have hendEq : chainEnd H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) =
      chainEnd H' (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) :=
    chainEnd_congr H H' (head E vk inst) _ h
  -- chunks equalities (re-derived to keep names in scope).
  have hpcLenEq : pc1.map List.length = pc2.map List.length := hphase1.trans hphase2.symm
  have hflat : pc1.flatten ++ (mult1 ++ (perm1 ++ (trash1 ++ (limb1 ++
      (eval1 ++ open1))))) =
      pc2.flatten ++ (mult2 ++ (perm2 ++ (trash2 ++ (limb2 ++ (eval2 ++ open2))))) := by
    rw [← hms1, ← hms2]
  have hflatLen : pc1.flatten.length = pc2.flatten.length := by
    rw [List.length_flatten, List.length_flatten, hpcLenEq]
  have hpcEqFinal : pc1 = pc2 :=
    chunks_eq_of_flatten_lengths pc1 pc2 (pc1.map List.length) rfl hpcLenEq.symm
      (append_eq_of_eq_append hflat hflatLen).1
  have hmultEqFinal : mult1 = mult2 :=
    (append_eq_of_eq_append hrestEq (hmult1L.trans hmult2L.symm)).1
  have hpermEqFinal : perm1 = perm2 :=
    (append_eq_of_eq_append
      (append_eq_of_eq_append hrestEq (hmult1L.trans hmult2L.symm)).2
      (hperm1L.trans hperm2L.symm)).1
  have htrashEqFinal : trash1 = trash2 :=
    (append_eq_of_eq_append
      (append_eq_of_eq_append
        (append_eq_of_eq_append hrestEq (hmult1L.trans hmult2L.symm)).2
        (hperm1L.trans hperm2L.symm)).2
      (htrash1L.trans htrash2L.symm)).1
  have hrestAfterTrash :
      limb1 ++ (eval1 ++ open1) = limb2 ++ (eval2 ++ open2) :=
    (append_eq_of_eq_append
      (append_eq_of_eq_append
        (append_eq_of_eq_append hrestEq (hmult1L.trans hmult2L.symm)).2
        (hperm1L.trans hperm2L.symm)).2
      (htrash1L.trans htrash2L.symm)).2
  have hlimbEqFinal : limb1 = limb2 :=
    (append_eq_of_eq_append hrestAfterTrash (hlimb1L.trans hlimb2L.symm)).1
  have hrestAfterLimb : eval1 ++ open1 = eval2 ++ open2 :=
    (append_eq_of_eq_append hrestAfterTrash (hlimb1L.trans hlimb2L.symm)).2
  have hevalEqFinal : eval1 = eval2 :=
    (append_eq_of_eq_append hrestAfterLimb (heval1L.trans heval2L.symm)).1
  have hopenEqFinal : open1 = open2 :=
    (append_eq_of_eq_append hrestAfterLimb (heval1L.trans heval2L.symm)).2
  -- components of the reads.
  have hptsEq : rd1.pts = rd2.pts := by
    calc
      rd1.pts = msgPoints (pc1.flatten ++ (mult1 ++ (perm1 ++ (trash1 ++ limb1)))) := hpts1
      _ = msgPoints (pc2.flatten ++ (mult2 ++ (perm2 ++ (trash2 ++ limb2)))) := by
        rw [hpcEqFinal, hmultEqFinal, hpermEqFinal, htrashEqFinal, hlimbEqFinal]
      _ = rd2.pts := hpts2.symm
  have huserEq : rd1.user = rd2.user := by
    rw [huser1, hfieldsEq, ← huser2]
  have hthetaEq : rd1.theta = rd2.theta := by
    rw [htheta1, hfieldsEq, ← htheta2]
  have hbetaEq : rd1.beta = rd2.beta := by
    rw [hbeta1, hfieldsEq, ← hbeta2]
  have hgammaEq : rd1.gamma = rd2.gamma := by
    rw [hgamma1, hfieldsEq, ← hgamma2]
  have htrashEqR : rd1.trash = rd2.trash := by
    rw [htrash1, hfieldsEq, ← htrash2]
  have hyEq : rd1.y = rd2.y := by
    rw [hy1, hfieldsEq, ← hy2]
  have hxEq : rd1.x = rd2.x := by
    rw [hx1, hfieldsEq, ← hx2]
  have hevalsEq : rd1.evals = rd2.evals := by
    calc
      rd1.evals = msgFrs eval1 := hevals1
      _ = msgFrs eval2 := by rw [hevalEqFinal]
      _ = rd2.evals := hevals2.symm
  have hrdEq : rd1 = rd2 := by
    cases rd1 with
    | mk p1 u1 t1 b1 g1 r1 y1 x1 e1 =>
      cases rd2 with
      | mk p2 u2 t2 b2 g2 r2 y2 x2 e2 =>
        simp only [FirstReads.mk.injEq]
        exact ⟨hptsEq, huserEq, hthetaEq, hbetaEq, hgammaEq, htrashEqR, hyEq, hxEq, hevalsEq⟩
  have hsEq : s1 = s2 := by
    cases s1 with
    | mk st1 rest1 =>
      cases s2 with
      | mk st2 rest2 =>
        simp only [Sponge.mk.injEq]
        constructor
        · calc
            st1 = chainEnd H (head E vk inst)
                (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
                encodeContractProof (p := p) E.g1 eval1 := hstate1
            _ = chainEnd H' (head E vk inst)
                (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
                encodeContractProof (p := p) E.g1 eval1 := by rw [hendEq]
            _ = chainEnd H' (head E vk inst)
                (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) ++
                encodeContractProof (p := p) E.g1 eval2 := by rw [hevalEqFinal]
            _ = st2 := hstate2.symm
        · calc
            rest1 = open1 := hrest1
            _ = open2 := hopenEqFinal
            _ = rest2 := hrest2.symm
  refine ⟨rd1, s1, hrun1, ?_⟩
  have hrun2'' := hrun2'
  rw [← hrdEq, ← hsEq] at hrun2''
  exact hrun2''

/-- **The typed opening walk is independent of the hash outside the opening chain queries**:
    given agreement on the trace-plus-algebra queries and on the opening queries, the first half
    and the opening read the same values for `H` and `H'` and end in the same typed sponge. -/
theorem openT_eq_of_queries (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F) (trunc : Bool)
    (hpre : ∀ q ∈ chainQueries H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms), H q = H' q)
    (hop : ∀ q ∈ chainQueries H
      (chainEnd H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms))
      (blocks.go E (openingRounds vk F)
        (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum)), H q = H' q) :
    ∃ (rd : FirstReads (Fr p) G₁) (b : OpenReads (Fr p) G₁)
      (s s' : Sponge (Fr p) G₁),
      (firstT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F)
        vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ = some (rd, s) ∧
      (firstT (q := p) E.g1 H' (Midfall.Gen.ProtocolPlan.ofKey vk F)
        vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ = some (rd, s) ∧
      (openT (q := p) E.g1 H trunc (pointSetCount vk F)).run s = some (b, s') ∧
      (openT (q := p) E.g1 H' trunc (pointSetCount vk F)).run s = some (b, s') := by
  -- Strategy: use `firstT_run` to get the chunk decomposition and `firstT_eq_of_queries` for the
  -- shared first-half result; split the opening messages (`split_openMsgs`), rewrite the drop at
  -- `prefixCount`, and apply `openT_run_of_slots` under both hashes. The opening fields and end
  -- state agree by `chainFields_congr` / `chainEnd_congr`.
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨rd1, s1, hrun1, hrun2⟩ := firstT_eq_of_queries E H H' F vk inst ms hk hms hpre
  -- get one decomposition of `ms` from `firstT_run H`.
  obtain ⟨pc, mult, perm, trash, limb, evalMsgs, openMsgs, rd0, s0,
    hmsEq, hr0, r0⟩ := firstT_run (p := p) E H F vk inst P0 rfl hk.trace ms hms
  dsimp only at r0
  obtain ⟨-, -, -, -, -, -, -, -, -, hstate0, hrest0, hphaseLen, hmultLen, hpermLen,
    htrashLen, hlimbLen, hevalLen, hopenSlots, hTraceG1, hLimbG1, hEvalFr⟩ := r0
  -- opening messages split.
  obtain ⟨fCom, qEvals, pi, hopenMsg, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) openMsgs hopenSlots
  have hevalLen' : evalMsgs.length = (evalReads vk F).length := by
    rw [hevalLen, evals_length_ofKey vk F hk.trace.counts]
  -- drop at `prefixCount`.
  have hdropPrefix := drop_prefixCount_eq vk F pc mult perm trash limb evalMsgs openMsgs
    ms hmsEq hphaseLen hmultLen hpermLen htrashLen hlimbLen
  have hdropSum : ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum =
      evalMsgs ++ openMsgs := by
    rw [prefix_sum_eq_prefixCount, hdropPrefix]
  -- chain states and opening blocks.
  let stH := chainEnd H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let blocksOpen := blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)
  have hstEq : stH = chainEnd H' (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) :=
    chainEnd_congr H H' (head E vk inst) _ hpre
  have hopenAgree : ∀ q ∈ chainQueries H stH blocksOpen, H q = H' q := by
    intro q hq
    apply hop q
    dsimp only [stH, blocksOpen] at hq ⊢
    rw [hdropSum]
    exact hq
  have hfieldsOpen : chainFields (p := p) H stH blocksOpen =
      chainFields (p := p) H' stH blocksOpen :=
    chainFields_congr H H' stH blocksOpen hopenAgree
  have hendOpen : chainEnd H stH blocksOpen = chainEnd H' stH blocksOpen :=
    chainEnd_congr H H' stH blocksOpen hopenAgree
  have hfieldsOpen' : chainFields (p := p) H stH
      (blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)) =
      chainFields (p := p) H' stH
      (blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)) := by
    simpa only [blocksOpen] using hfieldsOpen
  have hendOpen' : chainEnd H stH
      (blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)) =
      chainEnd H' stH
      (blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)) := by
    simpa only [blocksOpen] using hendOpen
  have hfieldsOpenExp : chainFields (p := p) H stH
      (blocks.go E (openingRounds vk F)
        (evalMsgs ++ (Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])))) =
      chainFields (p := p) H' stH
      (blocks.go E (openingRounds vk F)
        (evalMsgs ++ (Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])))) := by
    simpa only [hopenMsg] using hfieldsOpen'
  have hendOpenExp : chainEnd H stH
      (blocks.go E (openingRounds vk F)
        (evalMsgs ++ (Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])))) =
      chainEnd H' stH
      (blocks.go E (openingRounds vk F)
        (evalMsgs ++ (Msg.g1 fCom :: (qEvals.map Msg.fr ++ [Msg.g1 pi])))) := by
    simpa only [hopenMsg] using hendOpen'
  -- run the opening walk under both hashes.
  have hrunH := openT_run_of_slots E H trunc vk F stH evalMsgs fCom qEvals pi
    hevalLen' hqLen
  have hrunH' := openT_run_of_slots E H' trunc vk F stH evalMsgs fCom qEvals pi
    hevalLen' hqLen
  -- relate `s1` to the concatenated state/rest of the first-half run.
  have hs0 : s0 = s1 := by
    have hp := hr0.symm.trans hrun1
    simp only [Option.some.injEq, Prod.mk.injEq] at hp
    exact hp.2
  have hs1state : s1.state = stH ++ encodeContractProof (p := p) E.g1 evalMsgs := by
    rw [← hs0]
    exact hstate0
  have hs1rest : s1.rest = openMsgs := by
    rw [← hs0]
    exact hrest0
  -- build the result.
  let fieldsOpen := chainFields (p := p) H stH blocksOpen
  let endOpen := chainEnd H stH blocksOpen
  let b : OpenReads (Fr p) G₁ :=
    { x1 := fieldsOpen.getD 0 0, x2 := fieldsOpen.getD 1 0, fCom := fCom,
      x3 := cutX3 trunc (fieldsOpen.getD 2 0), qEvals := qEvals,
      x4 := fieldsOpen.getD 3 0, pi := pi }
  let sFinal : Sponge (Fr p) G₁ := ⟨endOpen, []⟩
  have hrunH'eq : (openT (q := p) E.g1 H' trunc (pointSetCount vk F)).run
      ⟨stH ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ =
      some (b, sFinal) := by
    have h := hrunH'
    dsimp only [b, sFinal, fieldsOpen, endOpen] at h
    rw [← hfieldsOpenExp, ← hendOpenExp] at h
    simpa only [b, sFinal, fieldsOpen, endOpen, blocksOpen, hopenMsg] using h
  have hrunHmain : (openT (q := p) E.g1 H trunc (pointSetCount vk F)).run
      ⟨stH ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ =
      some (b, sFinal) := by
    have h := hrunH
    dsimp only [b, sFinal, fieldsOpen, endOpen] at h ⊢
    simpa only [hopenMsg, blocksOpen] using h
  refine ⟨rd1, b, s1, sFinal, hrun1, hrun2, ?_, ?_⟩
  · cases s1 with
    | mk st rest =>
      simp only at hs1state hs1rest
      rw [hs1state, hs1rest]
      exact hrunHmain
  · cases s1 with
    | mk st rest =>
      simp only at hs1state hs1rest
      rw [hs1state, hs1rest]
      exact hrunH'eq

/-- Two transcripts agree in the fields the transcript operations inspect: the absorbed state,
    the proof buffer and the cursor. The hash function and the diagnostic log are ignored. -/
structure SameExceptHash (t t' : Transcript) : Prop where
  /-- The absorbed state. -/
  state : t.state = t'.state
  /-- The proof buffer. -/
  buffer : t.buffer = t'.buffer
  /-- The cursor. -/
  pos : t.pos = t'.pos

/-- An action of the transcript monad is hash-free when it has the same outcome from transcripts
    that differ only in their hash function, and leaves the same relation. -/
structure HashFree {α : Type} (m : TranscriptM α) : Prop where
  /-- A successful run has the same value and next transcript data. -/
  ok : ∀ t t' a t2, SameExceptHash t t' → m.run t = .ok (a, t2) →
    ∃ t2', m.run t' = .ok (a, t2') ∧ SameExceptHash t2 t2'
  /-- A failing run fails with the same fault. -/
  err : ∀ t t' e, SameExceptHash t t' → m.run t = .error e → m.run t' = .error e

/-- The identity of `pure` on transcripts differing only in the hash. -/
theorem sameExceptHash_refl (t : Transcript) : SameExceptHash t t :=
  ⟨rfl, rfl, rfl⟩

/-- A successful read of any hashable agrees on transcripts differing only in the hash, and the
    next transcripts still differ only in the hash. -/
theorem read_sameExceptHash {T : Type} (h : Midfall.Halo2.Hashable T) {t t' : Transcript}
    (ht : SameExceptHash t t') :
    (∀ e, t.read h = .error e → t'.read h = .error e) ∧
    (∀ v t2, t.read h = .ok (v, t2) →
      ∃ t2', t'.read h = .ok (v, t2') ∧ SameExceptHash t2 t2') := by
  -- Strategy: `Transcript.read` never inspects the hash; follow the same `bytesTake` and
  -- `readRepr?` branches.
  obtain ⟨hst, hbuf, hpos⟩ := ht
  cases t with | mk st buf pos has log =>
  cases t' with | mk st' buf' pos' has' log' =>
  dsimp only at hst hbuf hpos
  subst hst; subst hbuf; subst hpos
  unfold Transcript.read
  constructor
  · intro e he
    cases hbt : bytesTake buf pos h.width with
    | none => simpa [hbt] using he
    | some repr =>
      cases hrr : h.readRepr? repr with
      | none => simpa [hbt, hrr] using he
      | some val => simp [hbt, hrr] at he
  · intro v t2 h2
    cases hbt : bytesTake buf pos h.width with
    | none => simp [hbt] at h2
    | some repr =>
      cases hrr : h.readRepr? repr with
      | none => simp [hbt, hrr] at h2
      | some val =>
        simp only [hbt, hrr, Except.ok.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2
        refine ⟨{ state := ByteArray.append st (h.toInput val), buffer := buf, pos := pos + h.width,
                  hash := has', log := log'.push (h.width, repr) }, ?_, ?_⟩
        · simp only [Transcript.common, hbt, hrr]
        · exact ⟨rfl, rfl, rfl⟩

/-- `Transcript.read` run in the monad is the same read. -/
theorem tmRead_run_eq {T : Type} (h : Midfall.Halo2.Hashable T) (t : Transcript) :
    (tmRead h).run t = t.read h := by
  -- Strategy: case on the transcript fields and use `tmRead_run_fields`.
  cases t with | mk st buf pos hash log =>
    rw [tmRead_run_fields h st buf pos hash log]

/-- `tmReadN` run in the monad is the same `readN`. -/
theorem tmReadN_run_eq {T : Type} (h : Midfall.Halo2.Hashable T) (n : Nat) (t : Transcript) :
    (tmReadN h n).run t = t.readN h n := by
  -- Strategy: case on the transcript fields and use `tmReadN_run_fields`.
  cases t with | mk st buf pos hash log =>
    rw [tmReadN_run_fields h st buf pos hash log n]

/-- `tmCommon` run in the monad returns the common-absorbed transcript. -/
theorem tmCommon_run_eq {T : Type} (h : Midfall.Halo2.Hashable T) (input : T)
    (t : Transcript) :
    (tmCommon h input).run t = .ok ((), t.common h input) := by
  -- Strategy: case on the transcript fields and use `tmCommon_run_fields`.
  cases t with | mk st buf pos hash log =>
    rw [tmCommon_run_fields h st buf pos hash log input]

/-- A successful `readN` at an accumulator agrees on transcripts differing only in the hash. -/
theorem readN_go_sameExceptHash {T : Type} (h : Midfall.Halo2.Hashable T) :
    ∀ (n : Nat) (t t' : Transcript), SameExceptHash t t' →
      ∀ (acc : Array T) (vs : Array T) (t2 : Transcript),
        Transcript.readN.go h t acc n = .ok (vs, t2) →
        ∃ t2', Transcript.readN.go h t' acc n = .ok (vs, t2') ∧ SameExceptHash t2 t2'
  | 0, t, t', ht, acc, vs, t2, hrun => by
      simp only [Transcript.readN.go, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      exact ⟨t', by simp only [Transcript.readN.go], ht⟩
  | n + 1, t, t', ht, acc, vs, t2, hrun => by
      simp only [Transcript.readN.go] at hrun
      cases hread : t.read h with
      | error e =>
        rw [hread] at hrun
        change (Except.error e : Except Fault (Array T × Transcript)) = _ at hrun
        cases hrun
      | ok p =>
        obtain ⟨v, t1⟩ := p
        simp only [hread, Except.bind, bind] at hrun
        obtain ⟨t1', hread', ht1'⟩ := (read_sameExceptHash h ht).2 v t1 hread
        obtain ⟨t2', hgo, ht2'⟩ := readN_go_sameExceptHash h n t1 t1' ht1' (acc.push v) vs t2
          hrun
        refine ⟨t2', ?_, ht2'⟩
        simp only [Transcript.readN.go, hread', Except.bind, bind, hgo]

/-- A failed `readN` agrees on transcripts differing only in the hash. -/
theorem readN_go_sameExceptHash_error {T : Type} (h : Midfall.Halo2.Hashable T) :
    ∀ (n : Nat) (t t' : Transcript), SameExceptHash t t' →
      ∀ (acc : Array T) (e : Fault),
        Transcript.readN.go h t acc n = .error e →
        Transcript.readN.go h t' acc n = .error e
  | 0, t, t', ht, acc, e, hrun => by
      simp only [Transcript.readN.go] at hrun
      cases hrun
  | n + 1, t, t', ht, acc, e, hrun => by
      simp only [Transcript.readN.go] at hrun
      cases hread : t.read h with
      | error f =>
        simp only [hread, Except.bind, bind, Except.error.injEq] at hrun
        subst hrun
        obtain ⟨e1, -⟩ := read_sameExceptHash h ht
        simp only [Transcript.readN.go, e1 f hread, Except.bind, bind]
      | ok p =>
        obtain ⟨v, t1⟩ := p
        simp only [hread, Except.bind, bind] at hrun
        obtain ⟨t1', hread', ht1'⟩ := (read_sameExceptHash h ht).2 v t1 hread
        simp only [Transcript.readN.go, hread', Except.bind, bind]
        exact readN_go_sameExceptHash_error h n t1 t1' ht1' (acc.push v) e hrun

/-- A successful `readN` agrees on transcripts differing only in the hash. -/
theorem readN_sameExceptHash {T : Type} (h : Midfall.Halo2.Hashable T) (n : Nat)
    {t t' : Transcript} (ht : SameExceptHash t t') :
    ∀ (vs : Array T) (t2 : Transcript), t.readN h n = .ok (vs, t2) →
      ∃ t2', t'.readN h n = .ok (vs, t2') ∧ SameExceptHash t2 t2' := by
  intro vs t2 hrun
  have hrun' : Transcript.readN.go h t #[] n = .ok (vs, t2) := by
    simpa only [Transcript.readN] using hrun
  obtain ⟨t2', hgo, ht2'⟩ := readN_go_sameExceptHash h n t t' ht #[] vs t2 hrun'
  exact ⟨t2', by simpa only [Transcript.readN] using hgo, ht2'⟩

/-- A failed `readN` agrees on transcripts differing only in the hash. -/
theorem readN_sameExceptHash_error {T : Type} (h : Midfall.Halo2.Hashable T) (n : Nat)
    {t t' : Transcript} (ht : SameExceptHash t t') (e : Fault) :
    t.readN h n = .error e → t'.readN h n = .error e := by
  intro hrun
  have hrun' : Transcript.readN.go h t #[] n = .error e := by
    simpa only [Transcript.readN] using hrun
  exact (by simpa only [Transcript.readN] using
    readN_go_sameExceptHash_error h n t t' ht #[] e hrun')

/-- Running `pure` returns its value and leaves the transcript. -/
theorem stateT_pure_run {α : Type} (x : α) (t : Transcript) :
    (pure x : TranscriptM α).run t = .ok (x, t) := rfl

/-- Running `get` returns the transcript and leaves it in place. -/
theorem stateT_get_run (t : Transcript) :
    (StateT.get : TranscriptM Transcript).run t = .ok (t, t) := rfl

/-- Running `set` replaces the transcript. -/
theorem stateT_set_run (s t : Transcript) :
    (StateT.set s : TranscriptM Unit).run t = .ok ((), s) := rfl

/-- Injective pairing of `Except.ok`. -/
private theorem ok_pair_aux {α : Type} {A B : α × Transcript}
    (h : (Except.ok A : Except Fault (α × Transcript)) = .ok B) : A = B := by
  cases h; rfl

/-- Components of an equality of pairs. -/
private theorem pair_eq_aux {α β : Type} {a a' : α} {b b' : β}
    (h : (a, b) = (a', b')) : a = a' ∧ b = b' := by
  cases h; exact ⟨rfl, rfl⟩

/-- `pure` is hash-free. -/
theorem hashFree_pure {α : Type} (x : α) : HashFree (pure x : TranscriptM α) := by
  constructor
  · intro t t' a t2 ht h
    rw [stateT_pure_run] at h
    cases h
    exact ⟨t', by rw [stateT_pure_run], ht⟩
  · intro t t' e ht h
    rw [stateT_pure_run] at h
    cases h

/-- A lifted computation is hash-free. -/
theorem hashFree_lift {α : Type} (e : Except Fault α) : HashFree (StateT.lift e : TranscriptM α) := by
  constructor
  · intro t t' a t2 ht h
    cases e with
    | error f => simp [StateT.lift, StateT.run] at h
    | ok x =>
      simp only [StateT.lift, StateT.run, StateT.pure, Pure.pure, Except.pure] at h
      cases h
      exact ⟨t', by rfl, ht⟩
  · intro t t' e' ht h
    cases e with
    | error f =>
      simp only [StateT.lift, StateT.run, Except.bind, bind, Except.error.injEq] at h
      subst h
      simp only [StateT.lift, StateT.run, Except.bind, bind]
    | ok x => simp [StateT.lift, StateT.run] at h

/-- Setting the transcript is hash-free. -/
theorem hashFree_set (s : Transcript) : HashFree (StateT.set s : TranscriptM Unit) := by
  constructor
  · intro t t' a t2 ht h
    rw [stateT_set_run] at h
    cases h
    exact ⟨s, by rw [stateT_set_run], sameExceptHash_refl s⟩
  · intro t t' e ht h
    rw [stateT_set_run] at h
    cases h

/-- `tmRead` is hash-free. -/
theorem hashFree_read {T : Type} (h : Midfall.Halo2.Hashable T) : HashFree (tmRead h) := by
  constructor
  · intro t t' a t2 ht hrun
    rw [tmRead_run_eq] at hrun
    obtain ⟨t2', hread', ht2'⟩ := (read_sameExceptHash h ht).2 a t2 hrun
    refine ⟨t2', ?_, ht2'⟩
    rw [tmRead_run_eq]
    exact hread'
  · intro t t' e ht hrun
    rw [tmRead_run_eq] at hrun
    have hread' := (read_sameExceptHash h ht).1 e hrun
    rw [tmRead_run_eq]
    exact hread'

/-- `tmReadN` is hash-free. -/
theorem hashFree_readN {T : Type} (h : Midfall.Halo2.Hashable T) (n : Nat) :
    HashFree (tmReadN h n) := by
  constructor
  · intro t t' a t2 ht hrun
    rw [tmReadN_run_eq] at hrun
    obtain ⟨t2', hread', ht2'⟩ := readN_sameExceptHash h n ht a t2 hrun
    refine ⟨t2', ?_, ht2'⟩
    rw [tmReadN_run_eq]
    exact hread'
  · intro t t' e ht hrun
    rw [tmReadN_run_eq] at hrun
    have hread' := readN_sameExceptHash_error h n ht e hrun
    rw [tmReadN_run_eq]
    exact hread'

/-- `tmCommon` is hash-free. -/
theorem hashFree_common {T : Type} (h : Midfall.Halo2.Hashable T) (input : T) :
    HashFree (tmCommon h input) := by
  constructor
  · intro t t' a t2 ht hrun
    rw [tmCommon_run_eq] at hrun
    cases hrun
    refine ⟨t'.common h input, ?_, ?_⟩
    · rw [tmCommon_run_eq]
    · refine ⟨?_, ?_, ?_⟩
      · simp only [Transcript.common]
        rw [ht.state]
      · simp only [Transcript.common]
        rw [ht.buffer]
      · simp only [Transcript.common]
        rw [ht.pos]
  · intro t t' e ht hrun
    rw [tmCommon_run_eq] at hrun
    cases hrun

/-- `HashFree` is closed under bind. -/
theorem hashFree_bind {α β : Type} {m : TranscriptM α} {f : α → TranscriptM β}
    (hm : HashFree m) (hf : ∀ a, HashFree (f a)) : HashFree (m >>= f) := by
  constructor
  · intro t t' a t2 ht hrun
    rw [StateT.run_bind] at hrun
    cases hmt : m.run t with
    | error e =>
      rw [hmt] at hrun
      change (Except.error e : Except Fault (β × Transcript)) = .ok (a, t2) at hrun
      cases hrun
    | ok p =>
      obtain ⟨b, t1⟩ := p
      rw [hmt] at hrun
      have hfb : (f b).run t1 = .ok (a, t2) := hrun
      obtain ⟨t1', hmt', ht1'⟩ := hm.ok t t' b t1 ht hmt
      cases hfr : (f b).run t1 with
      | error e =>
        rw [hfr] at hfb
        cases hfb
      | ok q =>
        obtain ⟨c, t2o⟩ := q
        obtain ⟨t2', hf'c, ht2'⟩ := (hf b).ok t1 t1' c t2o ht1' hfr
        have hpair : (Except.ok (c, t2o) : Except Fault (β × Transcript)) = .ok (a, t2) :=
          hfr.symm.trans hfb
        cases hpair
        refine ⟨t2', ?_, ht2'⟩
        rw [StateT.run_bind, hmt']
        simpa only [Except.bind, bind] using hf'c
  · intro t t' e ht hrun
    rw [StateT.run_bind] at hrun
    cases hmt : m.run t with
    | error f0 =>
      rw [hmt] at hrun
      have hmt' := hm.err t t' f0 ht hmt
      have hfe : (Except.error f0 : Except Fault (β × Transcript)) = .error e := hrun
      cases hfe
      rw [StateT.run_bind, hmt']
      rfl
    | ok p =>
      obtain ⟨b, t1⟩ := p
      rw [hmt] at hrun
      have hfb : (f b).run t1 = .error e := hrun
      obtain ⟨t1', hmt', ht1'⟩ := hm.ok t t' b t1 ht hmt
      have hferr := (hf b).err t1 t1' e ht1' hfb
      rw [StateT.run_bind, hmt']
      simpa only [Except.bind, bind] using hferr

/-- `HashFree` is closed under `if`. -/
theorem hashFree_ite {α : Type} {c : Prop} [Decidable c] {m n : TranscriptM α}
    (hm : HashFree m) (hn : HashFree n) : HashFree (if c then m else n) := by
  by_cases hc : c
  · simp [hc, hm]
  · simp [hc, hn]

/-- `HashFree` is closed under map. -/
theorem hashFree_fmap {α β : Type} (g : α → β) {m : TranscriptM α} (hm : HashFree m) :
    HashFree (g <$> m) := by
  constructor
  · intro t t' b t2 ht h
    have h2 : (fun p : α × Transcript => (g p.1, p.2)) <$> m.run t =
        (.ok (b, t2) : Except Fault (β × Transcript)) := h
    cases hrun : m.run t with
    | error e =>
      rw [hrun] at h2
      simp only [Functor.map, Except.map] at h2
      cases h2
    | ok p =>
      obtain ⟨a, t1⟩ := p
      rw [hrun] at h2
      have h3 : (Except.ok (g a, t1) : Except Fault (β × Transcript)) = .ok (b, t2) := h2
      obtain ⟨h1, rfl⟩ := pair_eq_aux (ok_pair_aux h3)
      subst h1
      obtain ⟨t1', hm', ht1'⟩ := hm.ok t t' a t1 ht hrun
      refine ⟨t1', ?_, ht1'⟩
      have h4 : (fun p : α × Transcript => (g p.1, p.2)) <$> m.run t' =
          (.ok (g a, t1') : Except Fault (β × Transcript)) := by
        rw [hm']
        rfl
      exact h4
  · intro t t' e ht h
    have h2 : (fun p : α × Transcript => (g p.1, p.2)) <$> m.run t =
        (.error e : Except Fault (β × Transcript)) := h
    cases hrun : m.run t with
    | error f0 =>
      rw [hrun] at h2
      have hmt' := hm.err t t' f0 ht hrun
      have hfe : (Except.error f0 : Except Fault (β × Transcript)) = .error e := h2
      cases hfe
      have h3 : (fun p : α × Transcript => (g p.1, p.2)) <$> m.run t' =
          (.error e : Except Fault (β × Transcript)) := by
        rw [hmt']
        rfl
      exact h3
    | ok p =>
      obtain ⟨a, t1⟩ := p
      rw [hrun] at h2
      simp only [Functor.map, Except.map] at h2
      cases h2

/-- Reading a list of elements preserves hash-freeness. -/
theorem hashFree_listMapM {α β : Type} (l : List α) {f : α → TranscriptM β}
    (hf : ∀ x, HashFree (f x)) : HashFree (List.mapM f l) := by
  -- Strategy: induction on the list; each step is a bind and a pure.
  induction l with
  | nil => exact hashFree_pure []
  | cons a t ih =>
    rw [List.mapM_cons]
    exact hashFree_bind (hf a) fun _ => hashFree_bind ih fun _ => hashFree_pure _

/-- A monadic fold over a list preserves hash-freeness. -/
theorem hashFree_listFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, HashFree (f b x)) :
    ∀ (l : List α) (init : β), HashFree (List.foldlM (init := init) f l) := by
  -- Strategy: induction on the list; the empty fold is pure and the step is a bind.
  intro l
  induction l with
  | nil => intro init; exact hashFree_pure init
  | cons a t ih =>
    intro init
    rw [List.foldlM_cons]
    exact hashFree_bind (hf init a) fun b => ih b

/-- A monadic fold over an array preserves hash-freeness. -/
theorem hashFree_arrayFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, HashFree (f b x)) (init : β) (as : Array α) :
    HashFree (Array.foldlM (init := init) f as) := by
  rw [← Array.foldlM_toList]
  exact hashFree_listFoldlM hf as.toList init

/-- A monadic map over an array preserves hash-freeness. -/
theorem hashFree_arrayMapM {α β : Type} (as : Array α) {f : α → TranscriptM β}
    (hf : ∀ x, HashFree (f x)) : HashFree (Array.mapM f as) := by
  rw [Array.mapM_eq_foldlM]
  exact hashFree_arrayFoldlM (fun bs a => hashFree_fmap (fun x => bs.push x) (hf a)) #[] as

/-- A `for` loop over a list preserves hash-freeness. -/
theorem hashFree_listForIn {α β : Type} (l : List α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, HashFree (f x b)) :
    HashFree (forIn l init f) := by
  classical
  rw [List.forIn_eq_foldlM]
  refine hashFree_fmap _ (hashFree_listFoldlM ?_ l (ForInStep.yield init))
  intro b x
  cases b with
  | yield b => exact hf x b
  | done b => exact hashFree_pure _

/-- A `for` loop over an array preserves hash-freeness. -/
theorem hashFree_arrayForIn {α β : Type} (as : Array α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, HashFree (f x b)) :
    HashFree (forIn as init f) := by
  rw [← Array.forIn_toList]
  exact hashFree_listForIn as.toList init hf

/-- A guard that throws in one branch is hash-free: the throwing branch never returns, and the
    other branch is hash-free. -/
theorem hashFree_guard {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : HashFree k) (h : α → HashFree k) :
    HashFree (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  hashFree_ite (hashFree_bind (hashFree_lift (Except.error f)) (fun _ => hk)) hk

/-- The unless form of `hashFree_guard`. -/
theorem hashFree_guard' {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : HashFree k) (h : α → HashFree k) :
    HashFree (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  hashFree_ite hk (hashFree_bind (hashFree_lift (Except.error f)) (fun _ => hk))

/-- The single-hypothesis guard form. -/
theorem hashFree_guardWhen {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : HashFree k) :
    HashFree (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  hashFree_ite (hashFree_bind (hashFree_lift (Except.error f)) (fun _ => hk)) hk

/-- The single-hypothesis unless form. -/
theorem hashFree_guardUnless {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : HashFree k) :
    HashFree (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  hashFree_ite hk (hashFree_bind (hashFree_lift (Except.error f)) (fun _ => hk))

/-- Reading a lookup's multiplicity commitment is hash-free. -/
theorem hashFree_readMultiplicities {F : Type} {G₁ : Type} (argument : LogupChunkedArgument F)
    (h : Midfall.Halo2.Hashable G₁) : HashFree (Logup.readMultiplicities argument h) := by
  unfold Logup.readMultiplicities
  refine hashFree_bind (hashFree_read _) (fun _ => hashFree_pure _)

/-- Reading a trash argument's commitment is hash-free. -/
theorem hashFree_trashReadCommitted {F : Type} {G₁ : Type} (argument : TrashArgument F)
    (h : Midfall.Halo2.Hashable G₁) : HashFree (Trash.readCommitted argument h) := by
  unfold Trash.readCommitted
  refine hashFree_bind (hashFree_read _) (fun _ => hashFree_pure _)

/-- Reading a lookup's helper and accumulator commitments is hash-free. -/
theorem hashFree_readCommitment {G₁ : Type} (cm : Logup.CommittedMultiplicities G₁)
    (nbChunks : Nat) (h : Midfall.Halo2.Hashable G₁) :
    HashFree (Logup.CommittedMultiplicities.readCommitment cm nbChunks h) := by
  unfold Logup.CommittedMultiplicities.readCommitment
  refine hashFree_bind (hashFree_readN _ _) (fun _ => ?_)
  refine hashFree_bind (hashFree_read _) (fun _ => hashFree_pure _)

/-- Reading the permutation product commitments is hash-free. -/
theorem hashFree_permReadProductCommitments {G₁ : Type} (perm : PermutationArgument)
    (csDegree : Nat) (h : Midfall.Halo2.Hashable G₁) :
    HashFree (Permutation.readProductCommitments perm csDegree h) := by
  unfold Permutation.readProductCommitments
  refine hashFree_ite ?_ ?_
  · refine hashFree_bind (hashFree_readN _ _) (fun _ => hashFree_pure _)
  · exact hashFree_lift (Except.error (Fault.panic
      "proofs/src/plonk/permutation/verifier.rs:45"))

/-- Reading the permutation verifying key's evaluations is hash-free. -/
theorem hashFree_permVKevaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : Permutation.VerifyingKey G₁) :
    HashFree (Permutation.VerifyingKey.evaluate (p := p) vk) := by
  unfold Permutation.VerifyingKey.evaluate
  refine hashFree_bind (hashFree_readN _ _) (fun _ => hashFree_pure _)

/-- Reading the evaluations of the permutation product polynomials is hash-free. -/
theorem hashFree_permCommittedEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Permutation.Committed G₁) :
    HashFree (Permutation.Committed.evaluate (p := p) coms) := by
  unfold Permutation.Committed.evaluate
  refine hashFree_bind (hashFree_listForIn (List.range coms.permutationProductCommitments.size)
      (#[] : Array (Permutation.SetEvaluated (Fr p))) (fun i s => ?_))
    (fun _ => hashFree_pure _)
  refine hashFree_bind (hashFree_read _) (fun _ => ?_)
  refine hashFree_bind (hashFree_read _) (fun _ => ?_)
  refine hashFree_ite (hashFree_bind (hashFree_read _) (fun _ => hashFree_pure _))
    (hashFree_pure _)

/-- Reading a lookup's evaluations is hash-free. -/
theorem hashFree_logupEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Logup.Committed G₁) : HashFree (Logup.Committed.evaluate (p := p) coms) := by
  unfold Logup.Committed.evaluate
  refine hashFree_bind (hashFree_read _) (fun _ => ?_)
  refine hashFree_bind (hashFree_readN _ _) (fun _ => ?_)
  refine hashFree_bind (hashFree_read _) (fun _ => ?_)
  refine hashFree_bind (hashFree_read _) (fun _ => hashFree_pure _)

/-- Reading a trash argument's evaluation is hash-free. -/
theorem hashFree_trashEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Trash.Committed G₁) : HashFree (Trash.Committed.evaluate (p := p) coms) := by
  unfold Trash.Committed.evaluate
  refine hashFree_bind (hashFree_read _) (fun _ => hashFree_pure _)

/-- Reading the fixed-column evaluations is hash-free. -/
theorem hashFree_readFixedEvals {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) : HashFree (Verifier.readFixedEvals (p := p) cs) := by
  unfold Verifier.readFixedEvals
  apply hashFree_guard
  · refine hashFree_bind (hashFree_readN _ _) (fun read => ?_)
    refine hashFree_bind (hashFree_listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => hashFree_pure _)
    refine hashFree_ite (hashFree_lift _) (hashFree_pure _)
  · intro z
    refine hashFree_bind (hashFree_readN _ _) (fun read => ?_)
    refine hashFree_bind (hashFree_listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => hashFree_pure _)
    refine hashFree_ite (hashFree_lift _) (hashFree_pure _)

/-- The part of `Verifier.readAlgebra` after the limb read and the squeeze of `x`: it contains
    no transcript squeeze, only reads, lifts and pure computations. -/
def readAlgebraTail {p : ℕ} [Fact (Nat.Prime p)] (g1 : G1Codec G₁) (feat : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p))))
    (quotientLimbComs : Array G₁) (x : Fr p) :
    TranscriptM (Verifier.AlgebraRead (Fr p) G₁) := do
  let splittingFactor := powVartime x (vk.n - 1)
  let xn := splittingFactor * x
  let rotBounds := vk.cs.instanceQueries.toList.foldl (init := ((0 : Int), (0 : Int)))
    fun st q =>
      let r := q.2.int
      if r < st.1 then (r, st.2) else if r > st.2 then (st.1, r) else st
  let minRot := rotBounds.1
  let maxRot := rotBounds.2
  let maxInstanceLen := (instances.toList.flatMap (fun row =>
      (row.toList.map (fun col => col.size)))).foldl (init := 0) max
  let absMin ← StateT.lift (Verifier.i32Abs minRot "proofs/src/plonk/verifier.rs:348")
  let windowStart := Permutation.negI32 maxRot
  let windowStop := Permutation.wrapI32 (Permutation.asI32 maxInstanceLen + absMin)
  let rotations :=
    if windowStop > windowStart then
      (List.range ((windowStop - windowStart).toNat)).map (fun i => windowStart + (i : Int))
    else
      []
  let lIS := vk.domain.lIRange x xn rotations
  let oneInstanceQuery (row : Array (Array (Fr p))) (q : Column × Rotation) :
      TranscriptM (Fr p) := do
    if q.1.index < nbCommitted then
      tmRead (hashableFr (p := p))
    else
      let colIdx := q.1.index - nbCommitted
      match row[colIdx]? with
      | none => throw (Fault.panic "proofs/src/plonk/verifier.rs:366")
      | some col =>
        let offset := (maxRot - q.2.int).toNat
        let slice := (lIS.toList.drop offset).take col.size
        unless slice.length == col.size do
          throw (Fault.panic "proofs/src/plonk/verifier.rs:370")
        StateT.lift (computeInnerProduct col slice.toArray)
  let instanceEvalsList ← instances.toList.mapM (fun row =>
      vk.cs.instanceQueries.toList.mapM (oneInstanceQuery row))
  let instanceEvals := (instanceEvalsList.map (fun l => l.toArray)).toArray
  let adviceEvalsList ← (List.range numProofs).mapM (fun _ =>
      tmReadN (hashableFr (p := p)) vk.cs.adviceQueries.size)
  let adviceEvals := adviceEvalsList.toArray
  let fixedEvals ← Verifier.readFixedEvals (p := p) vk.cs
  let permutationsCommon ← Permutation.VerifyingKey.evaluate (p := p) vk.permutation
  let permutationsEvaluatedList ← permutations.toList.mapM (fun pc =>
      Permutation.Committed.evaluate (p := p) pc)
  let permutationsEvaluated := permutationsEvaluatedList.toArray
  let lookupsEvaluatedList ← lookups.toList.mapM (fun row =>
      row.toList.mapM (fun l => Logup.Committed.evaluate (p := p) l))
  let lookupsEvaluated := (lookupsEvaluatedList.map (fun r => r.toArray)).toArray
  let trashcansEvaluatedList ← trashcans.toList.mapM (fun row =>
      row.toList.mapM (fun t => Trash.Committed.evaluate (p := p) t))
  let trashcansEvaluated := (trashcansEvaluatedList.map (fun r => r.toArray)).toArray
  return { nbCommitted := nbCommitted, quotientLimbComs := quotientLimbComs, x := x, splittingFactor := splittingFactor, xn := xn, minRot := minRot, maxRot := maxRot, maxInstanceLen := maxInstanceLen, rotations := rotations, lIS := lIS, instanceEvals := instanceEvals, adviceEvals := adviceEvals, fixedEvals := fixedEvals, permutationsCommon := permutationsCommon, permutationsEvaluated := permutationsEvaluated, lookupsEvaluated := lookupsEvaluated, trashcansEvaluated := trashcansEvaluated }

/-- `readAlgebra` is the limb read, the squeeze of `x`, then `readAlgebraTail`. -/
theorem readAlgebra_eq_prefix_tail {p : ℕ} [Fact (Nat.Prime p)] (g1 : G1Codec G₁)
    (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p)))) :
    Verifier.readAlgebra (p := p) g1 feat vk permutations lookups trashcans
        nbCommitted numProofs instances =
      (do
        let nbQuotientComs :=
          if feat.outerSingleHCommitment then 1 else vk.domain.getQuotientPolyDegree
        let quotientLimbComs ← tmReadN (hashableG1 g1) nbQuotientComs
        let x ← tmSqueezeChallenge
        readAlgebraTail (p := p) g1 feat vk permutations lookups trashcans
          nbCommitted numProofs instances quotientLimbComs x) := by
  unfold Verifier.readAlgebra readAlgebraTail
  rfl

/-- The hash-free tail of `readAlgebra` is hash-free. -/
theorem hashFree_readAlgebraTail {p : ℕ} [Fact (Nat.Prime p)] (g1 : G1Codec G₁)
    (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p))))
    (quotientLimbComs : Array G₁) (x : Fr p) :
    HashFree (readAlgebraTail (p := p) g1 feat vk permutations lookups trashcans
      nbCommitted numProofs instances quotientLimbComs x) := by
  -- Strategy: walk the do-block after `x`; every transcript step is a read or a hash-free
  -- helper (the instance-query function is a read or a guarded lift), and all other steps are
  -- lifts/pures.
  unfold readAlgebraTail
  refine hashFree_bind (hashFree_lift _) (fun absMin => ?_)
  refine hashFree_bind ?_ (fun instanceEvalsList => ?_)
  · refine hashFree_listMapM instances.toList (fun row => ?_)
    refine hashFree_listMapM vk.cs.instanceQueries.toList (fun q => ?_)
    dsimp only
    by_cases hq : q.1.index < nbCommitted
    · simp only [hq, if_true]
      exact hashFree_read _
    · simp only [hq, if_false]
      cases hrow : row[q.1.index - nbCommitted]? with
      | none =>
        exact (hashFree_lift (Except.error
          (Fault.panic "proofs/src/plonk/verifier.rs:366")) :
          HashFree (throw (Fault.panic "proofs/src/plonk/verifier.rs:366")))
      | some col =>
        dsimp only
        apply hashFree_guard'
        · exact hashFree_lift _
        · intro z
          exact hashFree_lift _
  refine hashFree_bind (hashFree_listMapM (List.range numProofs)
      (fun _ => hashFree_readN _ _)) (fun _ => ?_)
  refine hashFree_bind (hashFree_readFixedEvals vk.cs) (fun _ => ?_)
  refine hashFree_bind (hashFree_permVKevaluate vk.permutation) (fun _ => ?_)
  refine hashFree_bind (hashFree_listMapM permutations.toList
      (fun pc => hashFree_permCommittedEvaluate pc)) (fun _ => ?_)
  refine hashFree_bind (hashFree_listMapM lookups.toList (fun row =>
      hashFree_listMapM row.toList (fun l => hashFree_logupEvaluate l))) (fun _ => ?_)
  refine hashFree_bind (hashFree_listMapM trashcans.toList (fun row =>
      hashFree_listMapM row.toList (fun t => hashFree_trashEvaluate t)))
      (fun _ => hashFree_pure _)

/-- **`readAlgebra` follows the typed evaluation walk when there is no public-column instance
    query.** With no public query the window of Lagrange values is never used for a transcript
    read or a slice check, so the walk reads exactly the typed evaluations. -/
theorem readAlgebra_follows_noPublic (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hq : p ≤ 2 ^ 256) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (P : Midfall.Gen.ProtocolPlan)
    (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F P) (inst : Array (Fr p))
    (hpub : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 1)
    (pc : Permutation.Committed G₁) (ls : List (Logup.Committed G₁))
    (ts : List (Trash.Committed G₁)) (hpc : pc.permutationProductCommitments.size = P.permSets)
    (hls : P.helpers = ls.map fun c => c.helperPolys.size) (hts : ts.length = P.trash) :
    Follows E H (fun _ _ => True)
      (Verifier.readAlgebra (p := p) E.g1 F vk #[pc] #[ls.toArray] #[ts.toArray] 1 1
        (solInstances inst))
      (do let limbs ← timesT (pointT E.g1) P.limbs
          let x ← squeezeT H
          let evals ← timesT scalarT P.evals.length
          return (limbs, x, evals)) := by
  -- Strategy: copy the reads-by-name walk of `readAlgebra_named`; the only public-column
  -- branch is impossible (`hpub`), and the relation only requires the walk to succeed.
  have hlimbs : (if F.outerSingleHCommitment = true then 1 else vk.domain.getQuotientPolyDegree) =
      P.limbs := by rw [hk.plan]; rfl
  have hn : 1 ≤ vk.n := by rw [hk.rows]; exact Nat.one_le_two_pow
  unfold Verifier.readAlgebra
  rw [solInstances_eq]
  dsimp only
  rw [rotBounds_zero _ hk.rotations, hlimbs]
  refine Follows.bind ((Follows.point hc).timesLen _) fun _ limbs hl => ?_
  obtain ⟨rfl, hl⟩ := hl
  refine Follows.bind Follows.squeeze fun x _ hx => ?_
  subst hx
  refine Follows.lift (a := 0) rfl ?_
  have hx : x ^ (vk.n - 1) * x = x ^ vk.n := by rw [← pow_succ]; congr 1; omega
  -- the actual rotations/lIS of a run with no public query (kept in the relation)
  let rotActual : List Int :=
    if Permutation.wrapI32 (Permutation.asI32 inst.size + 0) > Permutation.negI32 0 then
      (List.range ((Permutation.wrapI32 (Permutation.asI32 inst.size + 0) -
        Permutation.negI32 0).toNat)).map (fun i => Permutation.negI32 0 + (i : Int))
    else []
  let Φ : (CommitSlot × Int → Fr p) → Verifier.AlgebraRead (Fr p) G₁ := fun f =>
    { recordOf P vk inst limbs.toArray x pc ls ts f with
      rotations := rotActual
      lIS := vk.domain.lIRange x (x ^ vk.n) rotActual }
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
    List.foldl_cons, List.foldl_nil, Nat.zero_max, Midfall.Proofs.powVartime_eq x (vk.n - 1), hx]
  rw [← bind_pure (Bind.bind _ _ : TranscriptM _)]
  refine Follows.bind (R := Named (fun _ => True) P.evals Φ) ?_
    fun alg bs _ => Follows.pure trivial
  show ReadsN E H scalarT (fun _ => True) P.evals _ Φ
  rw [evals_blocks hk ls ts hls hts]
  refine ReadsN.bind (Φ₁ := fun f => [vk.cs.instanceQueries.toList.map fun e =>
      if e.1.index < 1 then f (.instance_ 0 e.1.index, e.2.int) else publicEvalOf vk inst x]) ?_
    fun a₁ => ReadsN.bind (Φ₁ := fun f => [(vk.cs.adviceQueries.toList.map fun e =>
      f (.advice 0 e.1.index, e.2.int)).toArray]) ?_
    fun a₂ => ReadsN.bind (Φ₁ := fun f => (vk.cs.fixedQueries.toList.map fun e =>
      if vk.cs.hasSimpleSelectorCol e.1.index then 1
      else f (.fixed e.1.index, e.2.int)).toArray) ?_
    fun a₃ => ReadsN.bind (Φ₁ := fun f =>
      ⟨((List.range P.permColumns).map fun i => f (.sigma i, 0)).toArray⟩) ?_
    fun a₄ => ReadsN.bind (Φ₁ := fun f => [⟨pc, ((List.range P.permSets).map fun i =>
      permSetOf P P.permSets i f).toArray⟩]) ?_
    fun a₅ => ReadsN.bind (Φ₁ := fun f =>
      [ls.mapIdx fun l c => ⟨c, lookupSetOf l c.helperPolys.size f⟩]) ?_
    fun a₆ => ReadsN.bindEnd (Φ₁ := fun f =>
      [ts.mapIdx fun i c => ⟨c, ⟨f (.trash 0 i, 0)⟩⟩]) ?_
    fun a₇ => .pure fun f hf => ?_
  · refine ReadsN.single ((ReadsN.mapM _ (φ := fun _ e f => if e.1.index < 1 then
      f (.instance_ 0 e.1.index, e.2.int) else publicEvalOf vk inst x) fun i e he => ?_).imp rfl
        fun f _ => mapIdx_const _ _)
    have he := List.mem_of_getElem? he
    unfold instNames
    have h := hpub e he
    simp only [h, ite_true]
    exact evalsN_one hq _
  · refine ReadsN.single ((evalsN_many hq _ ?_).imp rfl fun f _ => ?_)
    · rw [List.length_map, Array.length_toList]
    · rw [List.map_map]; rfl
  · refine evalsN_fixed hq vk.cs ?_ ?_
    · rw [hk.selectors]
      exact (List.length_filter_le _ _).trans (by simp)
    · refine hk.counts.1.trans ?_
      unfold Schedule.openedFixedQueries openedQueries
      rw [List.filter_map, List.length_map]
      rfl
  · refine (evalsN_many hq ((List.range P.permColumns).map fun i => (.sigma i, 0)) ?_).bindEnd
      fun a => .pure fun f hf => by rw [hf.2, List.map_map]; rfl
    rw [List.length_map, List.length_range, hk.counts.2.1, hk.plan]; rfl
  · rw [← hpc]
    exact ReadsN.single (evalsN_perm hq P pc)
  · exact ReadsN.single (ReadsN.mapM ls fun l c _ => evalsN_lookup hq c l)
  · exact ReadsN.single (ReadsN.mapM ts fun i c _ => evalsN_trash hq c i)
  · obtain ⟨⟨⟨⟨⟨⟨⟨-, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := hf
    rfl

/-- Two Reference transcripts that are both in the same typed sponge (`SameSponge` with the same
    `Sponge`) and have the same buffer agree in every field a transcript operation inspects. -/
theorem sameSponge_sameExceptHash {E : VerifierEnv p G₁ G₂ Gₜ} {H H' : Hash}
    {t t' : Transcript} {s : Sponge (Fr p) G₁}
    (ht : SameSponge E H t s) (ht' : SameSponge E H' t' s)
    (hbuf : t.buffer = t'.buffer) : SameExceptHash t t' := by
  -- Strategy: states are both `s.state`; positions are both `buffer.size - msgsWire s.rest.size`.
  obtain ⟨-, hst, d, hb, hp⟩ := ht
  obtain ⟨-, hst', d', hb', hp'⟩ := ht'
  have hstEq : t.state = t'.state := hst.trans hst'.symm
  have hbufEq := hbuf
  have hdsize : d.size = d'.size := by
    have h := congrArg ByteArray.size hbuf
    rw [hb, hb', ByteArray.size_append, ByteArray.size_append] at h
    omega
  refine ⟨hstEq, hbuf, ?_⟩
  rw [hp, hp', hdsize]

/-- A successful `readN` preserves the hash function of the transcript. -/
theorem readN_go_hash {T : Type} (h : Midfall.Halo2.Hashable T) :
    ∀ (n : Nat) (t : Transcript) (acc : Array T) (vs : Array T) (t2 : Transcript),
      Transcript.readN.go h t acc n = .ok (vs, t2) → t2.hash = t.hash
  | 0, t, acc, vs, t2, hrun => by
      simp only [Transcript.readN.go, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨-, rfl⟩ := hrun
      rfl
  | n + 1, t, acc, vs, t2, hrun => by
      simp only [Transcript.readN.go] at hrun
      cases hread : t.read h with
      | error e =>
        rw [hread] at hrun
        change (Except.error e : Except Fault (Array T × Transcript)) = _ at hrun
        cases hrun
      | ok p =>
        obtain ⟨v, t1⟩ := p
        simp only [hread, Except.bind, bind] at hrun
        have h1 : t1.hash = t.hash := read_hash h hread
        exact (readN_go_hash h n t1 (acc.push v) vs t2 hrun).trans h1

/-- A successful `tmReadN` preserves the hash function of the transcript. -/
theorem tmReadN_hash {T : Type} (h : Midfall.Halo2.Hashable T) (n : Nat)
    {t t2 : Transcript} {vs : Array T}
    (hrun : (tmReadN h n).run t = .ok (vs, t2)) : t2.hash = t.hash := by
  rw [tmReadN_run_eq] at hrun
  have hrun' : Transcript.readN.go h t #[] n = .ok (vs, t2) := by
    simpa only [Transcript.readN] using hrun
  exact readN_go_hash h n t #[] vs t2 hrun'

/-- A successful `tmSqueezeChallenge` preserves the hash function. -/
theorem tmSqueeze_hash {t t2 : Transcript} {x : Fr p}
    (hrun : (tmSqueezeChallenge (p := p)).run t = .ok (x, t2)) : t2.hash = t.hash := by
  cases t with | mk st buf pos hash log =>
  rw [tmSqueeze_run_fields] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl⟩ := hrun
  simp [Transcript.squeezeChallenge, Transcript.squeeze]

/-- Field effects of a successful `tmRead`: absorb the value, leave buffer/hash, advance the
    cursor by the hashable's width. -/
theorem tmRead_run_props {T : Type} (h : Midfall.Halo2.Hashable T) {t t2 : Transcript} {v : T}
    (hrun : (tmRead h).run t = .ok (v, t2)) :
    t2.state = t.state ++ h.toInput v ∧ t2.buffer = t.buffer ∧
      t2.pos = t.pos + h.width ∧ t2.hash = t.hash := by
  cases t with | mk st buf pos hash log =>
  rw [tmRead_run_fields h] at hrun
  unfold Transcript.read at hrun
  cases hbt : bytesTake buf pos h.width with
  | none => simp [hbt] at hrun
  | some repr =>
    cases hrr : h.readRepr? repr with
    | none => simp [hbt, hrr] at hrun
    | some val =>
      simp only [hbt, hrr, Except.ok.injEq, Prod.mk.injEq] at hrun
      obtain ⟨rfl, rfl⟩ := hrun
      refine ⟨rfl, rfl, rfl, rfl⟩

/-- Field effects of a successful squeeze: the state becomes the digest word, buffer/cursor/hash
    are unchanged. -/
theorem tmSqueeze_run_props {t t2 : Transcript} {x : Fr p}
    (hrun : (tmSqueezeChallenge (p := p)).run t = .ok (x, t2)) :
    t2.state = wordToBytesBE (t.hash t.state) ∧ t2.buffer = t.buffer ∧
      t2.pos = t.pos ∧ t2.hash = t.hash := by
  cases t with | mk st buf pos hash log =>
  rw [tmSqueeze_run_fields] at hrun
  simp only [Transcript.squeezeChallenge, Transcript.squeeze] at hrun
  simp only [Except.ok.injEq, Prod.mk.injEq] at hrun
  obtain ⟨-, rfl⟩ := hrun
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Field effects of a list of scalar reads: length of result, absorbed encoding, unchanged
    buffer/hash, cursor advanced by 32 per read. -/
theorem tmReadScalars_props (g1 : G1Codec G₁) :
    ∀ (l : List Nat) (t t2 : Transcript) (vals : List (Fr p)),
      (l.mapM fun _ => tmRead (hashableFr (p := p))).run t = .ok (vals, t2) →
      vals.length = l.length ∧
      t2.state = t.state ++ encodeContractProof (p := p) g1 (vals.map Msg.fr) ∧
      t2.buffer = t.buffer ∧ t2.hash = t.hash ∧ t2.pos = t.pos + 32 * l.length := by
  -- Strategy: induction on the index list; each step uses `tmRead_run_props` and
  -- `encodeContractProof_cons`.
  intro l
  induction l with
  | nil =>
    intro t t2 vals hrun
    simp only [List.mapM_nil, StateT.run, StateT.pure, Pure.pure, Except.pure,
      Except.ok.injEq, Prod.mk.injEq] at hrun
    obtain ⟨rfl, rfl⟩ := hrun
    refine ⟨rfl, ?_, rfl, rfl, by simp⟩
    simp only [List.map_nil, encodeContractProof_nil, bytes_append_empty]
  | cons a l ih =>
    intro t t2 vals hrun
    rw [List.mapM_cons] at hrun
    rw [StateT.run_bind] at hrun
    cases h1 : (tmRead (hashableFr (p := p))).run t with
    | error e => rw [h1] at hrun; cases hrun
    | ok p =>
      obtain ⟨v, t1⟩ := p
      rw [h1] at hrun
      have hrem : ((l.mapM fun _ => tmRead (hashableFr (p := p))) >>=
          fun bs => pure (v :: bs)).run t1 = .ok (vals, t2) := hrun
      rw [StateT.run_bind] at hrem
      cases h2 : (l.mapM fun _ => tmRead (hashableFr (p := p))).run t1 with
      | error e => rw [h2] at hrem; cases hrem
      | ok q =>
        obtain ⟨rest, t3⟩ := q
        rw [h2] at hrem
        simp only [StateT.run, StateT.pure, Pure.pure, Except.pure, Except.bind, bind,
          Except.ok.injEq, Prod.mk.injEq] at hrem
        obtain ⟨rfl, rfl⟩ := hrem
        obtain ⟨hv, hbufv, hposv, hhashv⟩ := tmRead_run_props (hashableFr (p := p)) h1
        obtain ⟨hlen, hstate, hbufl, hhashl, hposl⟩ := ih t1 t3 rest h2
        refine ⟨by simp [hlen], ?_, hbufl.trans hbufv, hhashl.trans hhashv, ?_⟩
        · rw [hstate, hv]
          simp only [List.map_cons, encodeContractProof_cons]
          rw [ByteArray.append_assoc]
          rfl
        · rw [hposl, hposv]
          simp only [hashableFr_width]
          simp [hlen]
          omega

/-- Two transcript computations have the same outcome relation: equal faults, or equal results
    with transcripts that agree outside the hash. -/
def OutcomeSame {α : Type} (r₁ r₂ : Except Fault (α × Transcript)) : Prop :=
  (∀ e, r₁ = .error e → r₂ = .error e) ∧
  (∀ a t₁, r₁ = .ok (a, t₁) → ∃ t₂, r₂ = .ok (a, t₂) ∧ SameExceptHash t₁ t₂)

/-- Equal faults at the empty outcome relation. -/
theorem outcomeSame_error {α : Type} {e : Fault} :
    OutcomeSame (α := α) (.error e) (.error e) := by
  constructor
  · intro _ h
    exact h
  · intro _ _ h
    cases h

/-- Equal successful values with related transcripts. -/
theorem outcomeSame_ok {α : Type} {a : α} {t t' : Transcript}
    (h : SameExceptHash t t') : OutcomeSame (.ok (a, t)) (.ok (a, t')) := by
  constructor
  · intro _ he
    cases he
  · intro a' t1 h1
    cases h1
    exact ⟨t', rfl, h⟩

/-- A hash-free action has related outcomes from related transcripts. -/
theorem hashFree_outcomeSame {α : Type} {m : TranscriptM α} (hm : HashFree m)
    {t t' : Transcript} (ht : SameExceptHash t t') :
    OutcomeSame (m.run t) (m.run t') := by
  constructor
  · intro e h
    exact hm.err t t' e ht h
  · intro a t1 h
    exact hm.ok t t' a t1 ht h

/-- Two squeezes from transcripts differing only in the hash, with the two hashes agreeing on
    the absorbed state, return the same challenge and leave transcripts differing only in the
    hash. -/
theorem tmSqueeze_same {t t' : Transcript} {H H' : Hash}
    (ht : SameExceptHash t t') (hth : t.hash = H) (ht'h : t'.hash = H')
    (hH : H t.state = H' t'.state) :
    ∃ (x : Fr p) (t2 t2' : Transcript),
      (tmSqueezeChallenge (p := p)).run t = .ok (x, t2) ∧
      (tmSqueezeChallenge (p := p)).run t' = .ok (x, t2') ∧ SameExceptHash t2 t2' := by
  -- Strategy: expand `squeezeChallenge`; the digest bytes are equal by `hH`, and the new state
  -- is the same word in both runs.
  cases t with | mk st buf pos has log =>
  cases t' with | mk st' buf' pos' has' log' =>
  obtain ⟨hst, hbuf, hpos⟩ := ht
  dsimp only at hst hbuf hpos hth ht'h hH
  subst hst; subst hbuf; subst hpos; subst has; subst has'
  let d : H256 := H st
  let t2 : Transcript := { state := wordToBytesBE d, buffer := buf, pos := pos, hash := H, log := log }
  let t2' : Transcript := { state := wordToBytesBE d, buffer := buf, pos := pos, hash := H', log := log' }
  have hrun : (tmSqueezeChallenge (p := p)).run (Transcript.mk st buf pos H log) =
      .ok (frOfDigest d, t2) := by
    rw [tmSqueeze_run_fields]
    simp only [Transcript.squeezeChallenge, Transcript.squeeze, d, bytesToWordBE_wordToBytesBE, t2]
  have hrun' : (tmSqueezeChallenge (p := p)).run (Transcript.mk st buf pos H' log') =
      .ok (frOfDigest d, t2') := by
    rw [tmSqueeze_run_fields]
    simp only [Transcript.squeezeChallenge, Transcript.squeeze, d, t2']
    have hst' : H' st = H st := hH.symm
    rw [hst']
    simp only [bytesToWordBE_wordToBytesBE]
  exact ⟨frOfDigest d, t2, t2', hrun, hrun', ⟨rfl, rfl, rfl⟩⟩

set_option maxHeartbeats 800000 in
/-- **The Reference's `parseTrace` outcome is the same for any two hashes agreeing on the trace
    chain queries**: it succeeds with the same trace and transcripts that differ only in the hash,
    both in the same typed sponge state as `traceT`. -/
theorem parseTrace_eq_of_queries (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpre : ∀ q ∈ chainQueries H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms), H q = H' q) :
    ∃ (rdTrace : FirstReads (Fr p) G₁) (sTrace : Sponge (Fr p) G₁)
      (tr : VerifierTrace (Fr p) G₁) (tH tH' : Transcript)
      (pc : List (List (Msg (Fr p) G₁)))
      (mult perm trash limb evalMsgs openMsgs : List (Msg (Fr p) G₁)),
      (traceT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F)).run
        ⟨head E vk inst, ms⟩ = some (rdTrace, sTrace) ∧
      (traceT (q := p) E.g1 H' (Midfall.Gen.ProtocolPlan.ofKey vk F)).run
        ⟨head E vk inst, ms⟩ = some (rdTrace, sTrace) ∧
      (parseTrace E.g1 F vk solCommitted (solInstances inst)).run
        (Transcript.initWithHash H (msgsWire E ms)) = .ok (tr, tH) ∧
      (parseTrace E.g1 F vk solCommitted (solInstances inst)).run
        (Transcript.initWithHash H' (msgsWire E ms)) = .ok (tr, tH') ∧
      SameSponge E H tH sTrace ∧
      SameSponge E H' tH' sTrace ∧
      SameExceptHash tH tH' ∧
      rdTrace.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length ∧
      (∀ rd, Extends (Midfall.Gen.ProtocolPlan.ofKey vk F) rdTrace rd →
        tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd) ∧
      ms = pc.flatten ++ (mult ++ (perm ++ (trash ++
        (limb ++ (evalMsgs ++ openMsgs))))) ∧
      sTrace.rest = limb ++ (evalMsgs ++ openMsgs) ∧
      sTrace.state = chainEnd H (head E vk inst)
        (blocks.go E (traceRounds vk F) ms) ∧
      ms.drop ((traceRounds vk F).map Prod.fst).sum = limb ++ (evalMsgs ++ openMsgs) ∧
      limb.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs ∧
      evalMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length ∧
      openMsgs.map Msg.slot = openReads (pointSetCount vk F) ∧
      (∀ m ∈ limb, Msg.slot m = .g1) ∧
      (∀ m ∈ evalMsgs, Msg.slot m = .fr) := by
  -- Strategy: obtain the chunk decomposition from `firstT_run`, compute the typed trace walk
  -- under both hashes with `traceT_run_of_chunks`, compare its fields via `chainFields_congr` /
  -- `chainEnd_congr`, and apply `parseTrace_follows'` under each hash.
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨pc, mult, perm, trash, limb, evalMsgs, openMsgs, rdFull, sFull,
    hmsEq, hrunFull, rFull⟩ := firstT_run (p := p) E H F vk inst P0 rfl hk.trace ms hms
  dsimp only at rFull
  obtain ⟨-, hUserFull, hThetaFull, hBetaFull, hGammaFull, hTrashFull, hYFull, hXFull,
    hEvalsFull, hStateFull, hRestFull, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen,
    hevalLen, hopenSlots, hTraceG1, hLimbG1, hEvalFr⟩ := rFull
  let ps := (P0.advicePhases.map List.length).zip (P0.challengePhases.map List.length)
  let nU := (ps.map Prod.snd).sum
  let tailRest : List (Msg (Fr p) G₁) := limb ++ (evalMsgs ++ openMsgs)
  let traceBlocks := blocksOfChunks E [[], mult, perm, trash] [1, 2, 1, 1]
  -- The trace blocks under both hashes equal the chain's trace rounds.
  let allBlocksH : List (Bytes × Nat) :=
    blocksOfChunks E pc (ps.map Prod.snd) ++ traceBlocks
  have hmsChunks : ms = (pc ++ [[], mult, perm, trash]).flatten ++ tailRest := by
    rw [hmsEq]
    simp only [tailRest, List.flatten_append, List.flatten_cons, List.flatten_nil,
      List.nil_append, List.append_assoc]
  have htraceChunksLen : (pc ++ [[], mult, perm, trash]).map List.length =
      (traceRounds vk F).map Prod.fst := by
    rw [traceRounds_eq_ofKey vk F hk.trace]
    simp only [List.map_append, List.map_cons, List.map_nil, ps, P0, List.append_assoc]
    rw [hphaseLen, hmultLen, hpermLen, htrashLen]
    rfl
  have hflatLen : (pc ++ [[], mult, perm, trash]).flatten.length =
      ((traceRounds vk F).map Prod.fst).sum := by
    rw [List.length_flatten, htraceChunksLen]
  have hdropTrace : ms.drop ((traceRounds vk F).map Prod.fst).sum = tailRest := by
    rw [hmsChunks, ← hflatLen, List.drop_left]
  have hTraceBlocks : blocks.go E (traceRounds vk F) ms =
      blocksOfChunks E pc (ps.map Prod.snd) ++ traceBlocks := by
    exact blocks_go_trace_eq (E := E) (vk := vk) (F := F) (hk := hk.trace)
      (ms := ms) (phaseChunks := pc) (multMsgs := mult) (permMsgs := perm)
      (trashMsgs := trash) (rest := tailRest) hphaseLen hmultLen hpermLen htrashLen hmsEq
  have hall : allBlocksH = blocks.go E (traceRounds vk F) ms := by
    dsimp only [allBlocksH]
    rw [hTraceBlocks]
  have hpreAll : ∀ q ∈ chainQueries H (head E vk inst) allBlocksH, H q = H' q := by
    intro q hq
    have hq' : q ∈ chainQueries H (head E vk inst)
        (blocksOfChunks E pc (ps.map Prod.snd) ++ traceBlocks) := by
      have hq0 := hq
      rw [hall, hTraceBlocks] at hq0
      exact hq0
    have hmem : q ∈ chainQueries H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) := by
      rw [blocks_go_append, hTraceBlocks, chainQueries_append]
      exact List.mem_append_left _ hq'
    exact hpre q hmem
  have hfieldsEq : chainFields (p := p) H (head E vk inst) allBlocksH =
      chainFields (p := p) H' (head E vk inst) allBlocksH :=
    chainFields_congr H H' (head E vk inst) allBlocksH hpreAll
  have hendEq : chainEnd H (head E vk inst) allBlocksH =
      chainEnd H' (head E vk inst) allBlocksH :=
    chainEnd_congr H H' (head E vk inst) allBlocksH hpreAll
  -- The typed trace run under H.
  have hTraceRunH := traceT_run_of_chunks (p := p) E H P0 (head E vk inst)
    pc mult perm trash tailRest hphaseLen hmultLen hpermLen htrashLen hTraceG1
  dsimp only at hTraceRunH
  obtain ⟨rdT, sT, hExecT, hPtsT, hUserT, hThetaT, hBetaT, hGammaT, hTrashT, hYT,
    hXT, hEvalsT, hStateT, hRestT⟩ := hTraceRunH
  have hrestEq : pc.flatten ++ (mult ++ (perm ++ (trash ++ tailRest))) = ms := by
    rw [hmsEq]
  have hExecT' : (traceT (q := p) E.g1 H P0).run ⟨head E vk inst, ms⟩ =
      some (rdT, sT) := by
    rw [← hrestEq]; exact hExecT
  have hTraceRunH' := traceT_run_of_chunks (p := p) E H' P0 (head E vk inst)
    pc mult perm trash tailRest hphaseLen hmultLen hpermLen htrashLen hTraceG1
  dsimp only at hTraceRunH'
  obtain ⟨rdT', sT', hExecT2, hPtsT', hUserT', hThetaT', hBetaT', hGammaT', hTrashT', hYT',
    hXT', hEvalsT', hStateT', hRestT'⟩ := hTraceRunH'
  have hExecT'' : (traceT (q := p) E.g1 H' P0).run ⟨head E vk inst, ms⟩ =
      some (rdT', sT') := by
    rw [← hrestEq]; exact hExecT2
  -- Compare the typed trace results.
  have hrdPts : rdT.pts = rdT'.pts := by
    rw [hPtsT, hPtsT']
  have hrdUser : rdT.user = rdT'.user := by
    rw [hUserT, hfieldsEq, ← hUserT']
  have hrdTheta : rdT.theta = rdT'.theta := by
    rw [hThetaT, hfieldsEq, ← hThetaT']
  have hrdBeta : rdT.beta = rdT'.beta := by
    rw [hBetaT, hfieldsEq, ← hBetaT']
  have hrdGamma : rdT.gamma = rdT'.gamma := by
    rw [hGammaT, hfieldsEq, ← hGammaT']
  have hrdTrash : rdT.trash = rdT'.trash := by
    rw [hTrashT, hfieldsEq, ← hTrashT']
  have hrdY : rdT.y = rdT'.y := by
    rw [hYT, hfieldsEq, ← hYT']
  have hrdX : rdT.x = rdT'.x := by
    rw [hXT, hXT']
  have hrdEvals : rdT.evals = rdT'.evals := by
    rw [hEvalsT, hEvalsT']
  have hrdT : rdT = rdT' := by
    cases rdT with
    | mk p1 u1 t1 b1 g1 r1 y1 x1 e1 =>
      cases rdT' with
      | mk p2 u2 t2 b2 g2 r2 y2 x2 e2 =>
        simp only [FirstReads.mk.injEq]
        exact ⟨hrdPts, hrdUser, hrdTheta, hrdBeta, hrdGamma, hrdTrash, hrdY, hrdX,
          hrdEvals⟩
  have hsTState : sT.state = sT'.state := by
    calc sT.state = chainEnd H (head E vk inst) allBlocksH := hStateT
      _ = chainEnd H' (head E vk inst) allBlocksH := hendEq
      _ = sT'.state := hStateT'.symm
  have hsTRest : sT.rest = sT'.rest := hRestT.trans hRestT'.symm
  have hsT : sT = sT' := by
    cases sT with | mk st rst =>
    cases sT' with | mk st' rst' =>
      simp only [Sponge.mk.injEq]
      exact ⟨hsTState, hsTRest⟩
  have hExecT'2 : (traceT (q := p) E.g1 H' P0).run ⟨head E vk inst, ms⟩ =
      some (rdT, sT) := by
    rw [hrdT, hsT]
    exact hExecT''
  -- Typed actions `headT; traceT` under both hashes.
  have hHead : (headT (q := p) E.g1 vk.transcriptRepr inst).run ⟨Bytes.empty, ms⟩ =
      some ((), ⟨head E vk inst, ms⟩) := by
    have h := headT_run_eq_head E vk inst (st := Bytes.empty) (rest := ms)
    simpa only [bytes_empty_append] using h
  have hTypedH : ((headT (q := p) E.g1 vk.transcriptRepr inst >>=
      fun _ => traceT (q := p) E.g1 H P0).run ⟨Bytes.empty, ms⟩ = some (rdT, sT)) := by
    rw [StateT.run_bind, hHead]
    exact hExecT'
  have hTypedH' : ((headT (q := p) E.g1 vk.transcriptRepr inst >>=
      fun _ => traceT (q := p) E.g1 H' P0).run ⟨Bytes.empty, ms⟩ = some (rdT, sT)) := by
    rw [StateT.run_bind, hHead]
    exact hExecT'2
  -- Follows parseTrace under H and H'.
  have hFollH := parseTrace_follows' (q := p) (E := E) (H := H) (F := F)
    (vk := vk) (P := P0) hc hk.trace inst
  obtain ⟨trH, tH, hParseH, hRelH, hSameH⟩ :=
    hFollH _ _ _ _ (same_start_generic E H ms) hTypedH
  have hFollH' := parseTrace_follows' (q := p) (E := E) (H := H') (F := F)
    (vk := vk) (P := P0) hc hk.trace inst
  obtain ⟨trH', tH', hParseH', hRelH', hSameH'⟩ :=
    hFollH' _ _ _ _ (same_start_generic E H' ms) hTypedH'
  -- The trace value is fixed by any extension of the typed reads.
  let o0 : OpenReads (Fr p) G₁ := ⟨0, 0, 1, 0, [], 0, 1⟩
  let rdExt : Reads (Fr p) G₁ :=
    { (Reads.ofParts rdT o0) with
      pts := rdT.pts ++ List.replicate (P0.limbs + 2) 1 }
  have hpoints : P0.points = (P0.commitments.map .com ++ (List.range P0.limbs).map .limb) ++
      [.fCom, .pi] := rfl
  have hpointsLen : P0.points.length = P0.commitments.length + P0.limbs + 2 := by
    rw [hpoints]
    simp [Nat.add_assoc]
  have hExt : Extends P0 rdT rdExt := by
    refine ⟨List.prefix_append _ _, ?_, rfl, rfl⟩
    dsimp only [rdExt, Reads.ofParts]
    rw [List.length_append, List.length_replicate, hRelH.1, hpointsLen]
    omega
  have htrEq : trH = trH' :=
    (hRelH.2.2 rdExt hExt).trans (hRelH'.2.2 rdExt hExt).symm
  -- Buffers are both the initial buffer, hence equal.
  have hbufH : tH.buffer = msgsWire E ms :=
    Pres.buffer (pres_parseTrace (p := p) E.g1 F vk solCommitted (solInstances inst))
      (Transcript.tiled_initWithHash H (msgsWire E ms)) hParseH
  have hbufH' : tH'.buffer = msgsWire E ms :=
    Pres.buffer (pres_parseTrace (p := p) E.g1 F vk solCommitted (solInstances inst))
      (Transcript.tiled_initWithHash H' (msgsWire E ms)) hParseH'
  have hSameEH : SameExceptHash tH tH' :=
    sameSponge_sameExceptHash hSameH hSameH' (hbufH.trans hbufH'.symm)
  refine ⟨rdT, sT, trH, tH, tH', pc, mult, perm, trash, limb, evalMsgs, openMsgs,
    hExecT', hExecT'2, hParseH, ?_, hSameH, hSameH', hSameEH, hRelH.1, hRelH.2.2,
    hmsEq, ?_, ?_, ?_, hlimbLen, hevalLen, hopenSlots, hLimbG1, hEvalFr⟩
  · rwa [htrEq]
  · change sT.rest = tailRest
    exact hRestT
  · rw [← hall]
    exact hStateT
  · change ms.drop ((traceRounds vk F).map Prod.fst).sum = tailRest
    rw [hmsChunks, ← hflatLen, List.drop_left]

/-- The state at which the algebra round squeezes `x` is one of the chain's queries. -/
theorem algebra_x_query_mem (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hk : KeyShape vk F)
    (limbMsgs evalMsgs openMsgs : List (Msg (Fr p) G₁))
    (hdrop : ms.drop ((traceRounds vk F).map Prod.fst).sum =
      limbMsgs ++ (evalMsgs ++ openMsgs))
    (hlimbLen : limbMsgs.length = quotientLimbs vk F) :
    chainEnd H (head E vk inst) (blocks.go E (traceRounds vk F) ms) ++
        encodeContractProof (p := p) E.g1 limbMsgs ∈
      chainQueries H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) := by
  -- Strategy: split the rounds at the algebra round; the algebra block's first squeeze query
  -- is exactly the absorbed trace state followed by the limb bytes.
  rw [blocks_go_append, hdrop]
  have halg : blocks.go E (algebraRounds vk F) (limbMsgs ++ (evalMsgs ++ openMsgs)) =
      blocksOfChunks E [limbMsgs] [1] := by
    exact blocks_go_alg_eq (E := E) (vk := vk) (F := F) (limbMsgs := limbMsgs)
      (evalMsgs := evalMsgs) (openMsgs := openMsgs) (by
        simpa [Midfall.Gen.ProtocolPlan.ofKey] using hlimbLen)
  rw [halg, chainQueries_append]
  have hm : (chainEnd H (head E vk inst) (blocks.go E (traceRounds vk F) ms) ++
        encodeContractProof (p := p) E.g1 limbMsgs) ∈
      chainQueries H (chainEnd H (head E vk inst) (blocks.go E (traceRounds vk F) ms))
        (blocksOfChunks E [limbMsgs] [1]) := by
    simp [blocksOfChunks, chainQueries, squeezeQueries]
  exact List.mem_append_right _ hm

set_option maxHeartbeats 1200000 in
/-- **The `readAlgebra` stage is the same for hashes agreeing on the trace-plus-algebra chain
    queries**: the two reference runs have related outcomes, and the typed `algebraT` walk has the
    same result under both hashes. -/
theorem readAlgebra_stage (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (tr : VerifierTrace (Fr p) G₁) (tP tP' : Transcript)
    (rdTrace : FirstReads (Fr p) G₁) (sTrace : Sponge (Fr p) G₁)
    (pc : List (List (Msg (Fr p) G₁)))
    (mult perm trash limb evalMsgs openMsgs : List (Msg (Fr p) G₁))
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hk : KeyShape vk F)
    (hParseH : (parseTrace E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) = .ok (tr, tP))
    (hParseH' : (parseTrace E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H' (msgsWire E ms)) = .ok (tr, tP'))
    (hSameH : SameSponge E H tP sTrace)
    (hSameH' : SameSponge E H' tP' sTrace)
    (hSameTP : SameExceptHash tP tP')
    (hTraceState : sTrace.state = chainEnd H (head E vk inst)
      (blocks.go E (traceRounds vk F) ms))
    (hTraceRest : sTrace.rest = limb ++ (evalMsgs ++ openMsgs))
    (hDropTrace : ms.drop ((traceRounds vk F).map Prod.fst).sum =
      limb ++ (evalMsgs ++ openMsgs))
    (hLimbLen : limb.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs)
    (hEvalLen : evalMsgs.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (hLimbG1 : ∀ m ∈ limb, Msg.slot m = .g1)
    (hEvalFr : ∀ m ∈ evalMsgs, Msg.slot m = .fr)
    (hpre : ∀ q ∈ chainQueries H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms), H q = H' q) :
    let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
    let algAction := Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups
      tr.trashcans 1 1 (solInstances inst)
    ∃ (rdFull : FirstReads (Fr p) G₁) (sFull : Sponge (Fr p) G₁),
      (algebraT (q := p) E.g1 H P0 rdTrace).run sTrace = some (rdFull, sFull) ∧
      (algebraT (q := p) E.g1 H' P0 rdTrace).run sTrace = some (rdFull, sFull) ∧
      OutcomeSame (algAction.run tP) (algAction.run tP') := by
  -- Strategy: the limb reads and the squeeze of `x` follow the typed walk under `H`; the rest of
  -- `readAlgebra` is hash-free and compared by `hashFree_readAlgebraTail`.
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  let algAction : TranscriptM (Verifier.AlgebraRead (Fr p) G₁) :=
    Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
      1 1 (solInstances inst)
  have hlimbLenQ : limb.length = quotientLimbs vk F := by
    simpa only [P0, Midfall.Gen.ProtocolPlan.ofKey] using hLimbLen
  have hMemX : sTrace.state ++ encodeContractProof (p := p) E.g1 limb ∈
      chainQueries H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) := by
    have h := algebra_x_query_mem E H F vk inst ms hk limb evalMsgs openMsgs
      hDropTrace hlimbLenQ
    rw [← hTraceState] at h
    exact h
  have hHx : H (sTrace.state ++ encodeContractProof (p := p) E.g1 limb) =
      H' (sTrace.state ++ encodeContractProof (p := p) E.g1 limb) :=
    hpre _ hMemX
  let xstate : Bytes := sTrace.state ++ encodeContractProof (p := p) E.g1 limb
  -- typed algebra walks.
  have hStart : (Sponge.mk sTrace.state (limb ++ (evalMsgs ++ openMsgs)) :
      Sponge (Fr p) G₁) = sTrace := by
    cases sTrace with | mk st rst =>
      cases hTraceRest
      rfl
  have hAlgRunH := algebraT_run_of_chunks (p := p) E H P0 rdTrace sTrace.state
    limb evalMsgs openMsgs hLimbLen hEvalLen hLimbG1 hEvalFr
  dsimp only at hAlgRunH
  rw [hStart] at hAlgRunH
  have hAlgRunH' := algebraT_run_of_chunks (p := p) E H' P0 rdTrace sTrace.state
    limb evalMsgs openMsgs hLimbLen hEvalLen hLimbG1 hEvalFr
  dsimp only at hAlgRunH'
  rw [hStart] at hAlgRunH'
  let rdFull : FirstReads (Fr p) G₁ := { rdTrace with pts := rdTrace.pts ++ msgPoints limb, x := frOfDigest (H xstate), evals := msgFrs evalMsgs }
  let sFull : Sponge (Fr p) G₁ :=
    ⟨wordToBytesBE (H xstate) ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩
  have hAlgH : (algebraT (q := p) E.g1 H P0 rdTrace).run sTrace =
      some (rdFull, sFull) := by
    simpa only [rdFull, sFull, xstate, P0] using hAlgRunH
  have hAlgH' : (algebraT (q := p) E.g1 H' P0 rdTrace).run sTrace =
      some (rdFull, sFull) := by
    have hHx' : H' xstate = H xstate := hHx.symm
    simpa only [rdFull, sFull, xstate, P0, hHx'] using hAlgRunH'
  -- limb reads and their followed typed walk under H.
  let limbPts : List G₁ := msgPoints limb
  let sL : Sponge (Fr p) G₁ := ⟨xstate, evalMsgs ++ openMsgs⟩
  have hlimbMap : limbPts.map Msg.g1 = limb := map_g1_msgPoints limb hLimbG1
  have hlimbLenPts : limbPts.length = P0.limbs := by
    calc limbPts.length = (limbPts.map Msg.g1).length := (List.length_map _).symm
      _ = limb.length := by rw [hlimbMap]
      _ = P0.limbs := hLimbLen
  have hTypedLimbH : (timesT (pointT (q := p) (G := G₁) E.g1) P0.limbs).run sTrace =
      some (limbPts, sL) := by
    have h0 := timesT_pointT_pts (p := p) (G := G₁) E.g1 limbPts sTrace.state
      (evalMsgs ++ openMsgs)
    simp only [hlimbMap] at h0
    rw [← hlimbLenPts]
    rw [← hStart]
    simpa only [limbPts, sL, xstate] using h0
  have hFollLimb := Follows.timesLen (q := p) (E := E) (H := H) (G₁ := G₁)
    (Follows.point (q := p) (E := E) (H := H) hc) P0.limbs
  obtain ⟨limbsArr, tLH, hReadH, hRelLimb, hSameLH⟩ :=
    hFollLimb tP sTrace limbPts sL hSameH hTypedLimbH
  -- the same limb read under H' (hash-free) gives the related transcript.
  obtain ⟨tLH', hReadH', hSameTL⟩ :=
    (hashFree_readN (hashableG1 E.g1) P0.limbs).ok tP tP' limbsArr tLH hSameTP hReadH
  -- squeeze `x` on both sides.
  have hHashTL : tLH.hash = H := hSameLH.hash
  have hHashTL' : tLH'.hash = H' :=
    (tmReadN_hash (hashableG1 E.g1) P0.limbs hReadH').trans hSameH'.hash
  have hTLH'state : tLH'.state = sL.state := hSameTL.state.symm.trans hSameLH.state
  have hHstate : H tLH.state = H' tLH'.state := by
    rw [hSameLH.state, hTLH'state]
    simpa only [sL] using hHx
  obtain ⟨xRef, tXH, tXH', hSqH, hSqH', hSameTX⟩ :=
    tmSqueeze_same (p := p) hSameTL hHashTL hHashTL' hHstate
  -- the quotient-limb count agrees with `P0.limbs`.
  have hlimbsEq : (if F.outerSingleHCommitment then 1 else vk.domain.getQuotientPolyDegree) =
      P0.limbs := rfl
  let tailAction : TranscriptM (Verifier.AlgebraRead (Fr p) G₁) := readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans 1 1 (solInstances inst) limbsArr xRef
  have hFullH : algAction.run tP = tailAction.run tXH := by
    dsimp only [algAction, tailAction]
    rw [readAlgebra_eq_prefix_tail (p := p) E.g1 F vk tr.permutations tr.lookups
      tr.trashcans 1 1 (solInstances inst)]
    simp only [hlimbsEq]
    change ((tmReadN (hashableG1 E.g1) P0.limbs) >>= fun q =>
      (tmSqueezeChallenge (p := p)) >>= fun x =>
        readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
          1 1 (solInstances inst) q x).run tP =
      (readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
        1 1 (solInstances inst) limbsArr xRef).run tXH
    rw [StateT.run_bind, hReadH]
    change ((tmSqueezeChallenge (p := p)) >>= fun x =>
      readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
        1 1 (solInstances inst) limbsArr x).run tLH =
      (readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
        1 1 (solInstances inst) limbsArr xRef).run tXH
    rw [StateT.run_bind, hSqH]
    rfl
  have hFullH' : algAction.run tP' = tailAction.run tXH' := by
    dsimp only [algAction, tailAction]
    rw [readAlgebra_eq_prefix_tail (p := p) E.g1 F vk tr.permutations tr.lookups
      tr.trashcans 1 1 (solInstances inst)]
    simp only [hlimbsEq]
    change ((tmReadN (hashableG1 E.g1) P0.limbs) >>= fun q =>
      (tmSqueezeChallenge (p := p)) >>= fun x =>
        readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
          1 1 (solInstances inst) q x).run tP' =
      (readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
        1 1 (solInstances inst) limbsArr xRef).run tXH'
    rw [StateT.run_bind, hReadH']
    change ((tmSqueezeChallenge (p := p)) >>= fun x =>
      readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
        1 1 (solInstances inst) limbsArr x).run tLH' =
      (readAlgebraTail (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
        1 1 (solInstances inst) limbsArr xRef).run tXH'
    rw [StateT.run_bind, hSqH']
    rfl
  have hTailOut : OutcomeSame (tailAction.run tXH) (tailAction.run tXH') :=
    hashFree_outcomeSame (hashFree_readAlgebraTail (p := p) E.g1 F vk
      tr.permutations tr.lookups tr.trashcans 1 1 (solInstances inst) limbsArr xRef)
      hSameTX
  have hOut : OutcomeSame (algAction.run tP) (algAction.run tP') := by
    rw [hFullH, hFullH']
    exact hTailOut
  exact ⟨rdFull, sFull, hAlgH, hAlgH', hOut⟩

/-- `wrapI32` always returns a value below `2^31`. -/
theorem wrapI32_lt (x : Int) : Permutation.wrapI32 x < 2147483648 := by
  unfold Permutation.wrapI32
  dsimp only
  split
  · assumption
  · have h : x % 4294967296 < 4294967296 := Int.emod_lt_of_pos x (by norm_num)
    omega

/-- Without the `i32` bound, the instance-evaluation window still has fewer than `2^31`
    rotations (`wrapI32` keeps the low 31 bits). -/
theorem window_rotations_len_lt (n : Nat) :
    ((if Permutation.wrapI32 (Permutation.asI32 n + 0) > Permutation.negI32 0 then
      (List.range ((Permutation.wrapI32 (Permutation.asI32 n + 0) -
        Permutation.negI32 0).toNat)).map (fun i => Permutation.negI32 0 + (i : Int))
      else [])).length < 2 ^ 31 := by
  have h0 : Permutation.negI32 (0 : Int) = 0 := by decide
  have hlt : Permutation.wrapI32 (Permutation.asI32 n + 0) < 2147483648 :=
    wrapI32_lt _
  by_cases hcond : Permutation.wrapI32 (Permutation.asI32 n + 0) > Permutation.negI32 0
  · rw [ite_eq_left hcond]
    simp only [List.pure_def, List.bind_eq_flatMap, List.length_map, List.length_flatMap,
      List.length_cons, List.length_nil, zero_add, List.map_const', List.length_range,
      List.sum_replicate, smul_eq_mul, mul_one, h0]
    omega
  · rw [ite_eq_right hcond]
    simp

/-- A successful map in the transcript monad has a successful run for every element of its
    list (at some intermediate transcript). -/
theorem tm_mapM_ok_mem {A B : Type} {f : A → TranscriptM B} :
    ∀ {l : List A} {t t' : Transcript} {bs : List B},
      (l.mapM f).run t = .ok (bs, t') → ∀ a ∈ l, ∃ ta b tb, (f a).run ta = .ok (b, tb)
  | [], t, t', bs, h, a, ha => by simp at ha
  | x :: l, t, t', bs, h, a, ha => by
    rw [List.mapM_cons] at h
    rw [StateT.run_bind] at h
    cases hx : (f x).run t with
    | error e => rw [hx] at h; cases h
    | ok p =>
      obtain ⟨b, t1⟩ := p
      rw [hx] at h
      change ((l.mapM f >>= fun ys => pure (b :: ys)).run t1) = .ok (bs, t') at h
      rw [StateT.run_bind] at h
      cases hl : (l.mapM f).run t1 with
      | error e => rw [hl] at h; cases h
      | ok q =>
        obtain ⟨ys, t2⟩ := q
        rw [hl] at h
        simp only [StateT.run, StateT.pure, Pure.pure, Except.pure, Except.bind, bind,
          Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rcases List.mem_cons.mp ha with rfl | ha'
        · exact ⟨t, b, t1, hx⟩
        · exact tm_mapM_ok_mem hl a ha'

/-- **A successful `readAlgebra` with a public-column instance query implies
    `inst.size < 2^31`**: the slice check at `verifier.rs:370` requires the window to cover
    all public inputs, and the window has fewer than `2^31` rotations. -/
theorem readAlgebraTail_success_hni (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (perms : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trash : Array (Array (Trash.Committed G₁)))
    (limbs : Array G₁) (x : Fr p) (t t' : Transcript) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (hrot : ∀ e ∈ vk.cs.instanceQueries.toList, e.2.int = 0)
    (hinst : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 2)
    (e : Column × Rotation) (he : e ∈ vk.cs.instanceQueries.toList)
    (hpub : ¬ e.1.index < 1)
    (hrun : (readAlgebraTail (p := p) E.g1 F vk perms lookups trash 1 1
      (solInstances inst) limbs x).run t = .ok (alg, t')) :
    inst.size < 2 ^ 31 := by
  unfold readAlgebraTail at hrun
  simp only [rotBounds_zero _ hrot, solInstances_eq] at hrun
  have hmax : List.foldl max 0 (List.flatMap (fun row : Array (Array (Fr p)) =>
      List.map (fun col => col.size) row.toList) [#[inst]]) = inst.size := by simp
  rw [hmax] at hrun
  have habs : Verifier.i32Abs (0 : Int) "proofs/src/plonk/verifier.rs:348" = .ok 0 := by
    unfold Verifier.i32Abs; norm_num
  rw [habs] at hrun
  simp only [StateT.run, StateT.bind, StateT.lift, StateT.pure, Bind.bind, Pure.pure,
    Except.bind, Except.pure] at hrun
  split at hrun
  case h_1 err heq => cases hrun
  case h_2 v heq =>
    obtain ⟨t1, b1, t2, hrow⟩ := tm_mapM_ok_mem heq #[inst] (by simp)
    obtain ⟨tq, bq, t3, hq⟩ := tm_mapM_ok_mem hrow e he
    have hidx : e.1.index = 1 := by have := hinst e he; omega
    have hrot0 : e.2.int = 0 := hrot e he
    rw [hidx, hrot0] at hq
    simp only [Nat.lt_irrefl, if_false, Nat.sub_self, Int.sub_zero, Int.toNat_zero,
      List.drop_zero, Array.getElem?_eq_getElem (by simp : (0 : Nat) < #[inst].size),
      Array.getElem_singleton] at hq
    generalize hlis : (vk.domain.lIRange x (powVartime x (vk.n - 1) * x) _) = lIS at hq
    have hlislen : lIS.size < 2 ^ 31 := by
      rw [← hlis, lIRange_size]
      exact window_rotations_len_lt inst.size
    by_cases hcond : ((List.take inst.size lIS.toList).length == inst.size) = true
    · have heq := beq_iff_eq.mp hcond
      have htake : (List.take inst.size lIS.toList).length = min inst.size lIS.size := by
        rw [List.length_take, Array.length_toList]
      rw [htake] at heq
      have hle : inst.size ≤ lIS.size := by
        by_contra hnot
        have hle' : lIS.size ≤ inst.size := by omega
        rw [Nat.min_eq_right hle'] at heq
        omega
      omega
    · rw [ite_eq_right hcond] at hq
      simp only [StateT.run, StateT.bind, StateT.lift, StateT.pure, Bind.bind, Pure.pure,
        Except.bind, Except.pure, MonadExcept.throw, throw] at hq
      cases hq

/-- **A successful `readAlgebra` with a public-column instance query implies
    `inst.size < 2^31`** (the full action, whatever the transcript and the other arguments). -/
theorem readAlgebra_success_hni_of_public (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (perms : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trash : Array (Array (Trash.Committed G₁)))
    (t t' : Transcript) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (hrot : ∀ e ∈ vk.cs.instanceQueries.toList, e.2.int = 0)
    (hinst : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 2)
    (e : Column × Rotation) (he : e ∈ vk.cs.instanceQueries.toList)
    (hpub : ¬ e.1.index < 1)
    (hrun : (Verifier.readAlgebra (p := p) E.g1 F vk perms lookups trash 1 1
      (solInstances inst)).run t = .ok (alg, t')) :
    inst.size < 2 ^ 31 := by
  rw [readAlgebra_eq_prefix_tail] at hrun
  rw [StateT.run_bind] at hrun
  obtain ⟨⟨limbs, t1⟩, hlimbs, hrest⟩ := Midfall.Proofs.bind_ok hrun
  rw [StateT.run_bind] at hrest
  obtain ⟨⟨x, t2⟩, hx, htail⟩ := Midfall.Proofs.bind_ok hrest
  exact readAlgebraTail_success_hni E F vk inst perms lookups trash limbs x t2 t' alg
    hrot hinst e he hpub htail

/-- **A successful `readAlgebra` either has no public-column instance query or has
    `inst.size < 2^31`.** -/
theorem readAlgebra_success_noPublic_or_hni (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (perms : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trash : Array (Array (Trash.Committed G₁)))
    (t t' : Transcript) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (hrot : ∀ e ∈ vk.cs.instanceQueries.toList, e.2.int = 0)
    (hinst : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 2)
    (hrun : (Verifier.readAlgebra (p := p) E.g1 F vk perms lookups trash 1 1
      (solInstances inst)).run t = .ok (alg, t')) :
    (∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 1) ∨ inst.size < 2 ^ 31 := by
  by_cases hpub : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 1
  · exact Or.inl hpub
  · right
    have hex : ∃ e, e ∈ vk.cs.instanceQueries.toList ∧ ¬ e.1.index < 1 := by
      by_contra h
      apply hpub
      intro e he
      by_contra he'
      exact h ⟨e, he, he'⟩
    obtain ⟨e, he, hnot⟩ := hex
    exact readAlgebra_success_hni_of_public E F vk inst perms lookups trash t t' alg
      hrot hinst e he hnot hrun

/-- The typed action of the algebra walk: limbs, squeeze `x`, evaluations. -/
private def tupleAction (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (P : Midfall.Gen.ProtocolPlan) :
    SpongeM (Fr p) G₁ (List G₁ × Fr p × List (Fr p)) := do
  let limbs ← timesT (pointT E.g1) P.limbs
  let x ← squeezeT H
  let evals ← timesT scalarT P.evals.length
  return (limbs, x, evals)

/-- `algebraT` is the typed tuple action followed by returning the record. -/
theorem algebraT_eq_tuple_bind (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (P : Midfall.Gen.ProtocolPlan) (rdTrace : FirstReads (Fr p) G₁) :
    algebraT (q := p) E.g1 H P rdTrace =
      tupleAction E H P >>= fun r =>
        pure { rdTrace with pts := rdTrace.pts ++ r.1, x := r.2.1, evals := r.2.2 } := by
  simp [algebraT, tupleAction]

/-- A successful `algebraT` run is also a successful run of the typed tuple action, ending in
    the same sponge. -/
theorem algebraT_run_tuple (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (P : Midfall.Gen.ProtocolPlan)
    (rdTrace rdFull : FirstReads (Fr p) G₁) (s sFull : Sponge (Fr p) G₁)
    (h : (algebraT (q := p) E.g1 H P rdTrace).run s = some (rdFull, sFull)) :
    ∃ tup, (tupleAction E H P).run s = some (tup, sFull) := by
  rw [show algebraT (q := p) E.g1 H P rdTrace = tupleAction E H P >>= fun r =>
      pure { rdTrace with pts := rdTrace.pts ++ r.1, x := r.2.1, evals := r.2.2 } from
    algebraT_eq_tuple_bind E H P rdTrace] at h
  rw [StateT.run_bind] at h
  cases ht : (tupleAction E H P).run s with
  | none => rw [ht] at h; cases h
  | some q =>
    obtain ⟨tup, s1⟩ := q
    rw [ht] at h
    simp only [StateT.run, StateT.pure, Pure.pure] at h
    have hpair := Option.some.inj h
    have hs : s1 = sFull := (Prod.mk.inj hpair).2
    exact ⟨tup, congrArg (fun x => some (tup, x)) hs⟩

/-- **A successful hash-free-reading `readAlgebra` without public-column instance queries
    leaves the Reference transcript in the same typed sponge as the typed algebra walk.** -/
theorem readAlgebra_sponge_noPublic (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hq : p ≤ 2 ^ 256)
    (hk : KeyShape vk F)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (tP tAlg : Transcript) (rdTrace : FirstReads (Fr p) G₁) (sTrace : Sponge (Fr p) G₁)
    (rdExt : Reads (Fr p) G₁) (rdFull : FirstReads (Fr p) G₁) (sFull : Sponge (Fr p) G₁)
    (hRun : (Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
      1 1 (solInstances inst)).run tP = .ok (alg, tAlg))
    (hSameP : SameSponge E H tP sTrace)
    (hTr : tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rdExt)
    (hpub : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 1)
    (hAlgT : (algebraT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F) rdTrace).run
      sTrace = some (rdFull, sFull)) :
    SameSponge E H tAlg sFull := by
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  let pc : Permutation.Committed G₁ := permComsOf P0 rdExt
  let ls : List (Logup.Committed G₁) := P0.helpers.mapIdx (lookupComsOf P0 rdExt)
  let ts : List (Trash.Committed G₁) := (List.range P0.trash).map fun i =>
    ⟨rdExt.ptNamed P0 (.com (.trash 0 i))⟩
  have hpc : pc.permutationProductCommitments.size = P0.permSets := by
    simp [pc, permComsOf]
  have hls : P0.helpers = ls.map (fun c => c.helperPolys.size) := by
    refine List.ext_getElem (by simp [ls]) fun i h1 h2 => ?_
    simp [ls, lookupComsOf]
  have hts : ts.length = P0.trash := by simp [ts]
  subst hTr
  have hRun' : (Verifier.readAlgebra (p := p) E.g1 F vk #[pc] #[ls.toArray] #[ts.toArray]
      1 1 (solInstances inst)).run tP = .ok (alg, tAlg) := by
    simpa [traceOf, P0, pc, ls, ts] using hRun
  have hFoll := readAlgebra_follows_noPublic (p := p) E H hc hq F vk P0 hk.trace inst hpub
    pc ls ts hpc hls hts
  obtain ⟨tup, hTuple⟩ := algebraT_run_tuple E H P0 rdTrace rdFull sTrace sFull hAlgT
  obtain ⟨a, t', hAct, -, hSame⟩ := hFoll tP sTrace tup sFull hSameP hTuple
  have ht' : t' = tAlg :=
    (Prod.mk.inj (Except.ok.inj (hAct.symm.trans hRun'))).2
  rw [ht'] at hSame
  exact hSame

/-- **A successful `readAlgebra` with `inst.size < 2^31` leaves the Reference transcript in the
    same typed sponge as the typed algebra walk.** -/
theorem readAlgebra_sponge_hni (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hq : p ≤ 2 ^ 256)
    (hk : KeyShape vk F) (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (tP tAlg : Transcript) (rdTrace rdFull : FirstReads (Fr p) G₁)
    (sTrace sFull : Sponge (Fr p) G₁)
    (hRun : (Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
      1 1 (solInstances inst)).run tP = .ok (alg, tAlg))
    (hSameP : SameSponge E H tP sTrace)
    (ha : rdTrace.pts.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length)
    (htr : ∀ rd : Reads (Fr p) G₁, Extends (Midfall.Gen.ProtocolPlan.ofKey vk F) rdTrace rd →
      tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
    (hAlgT : (algebraT (q := p) E.g1 H (Midfall.Gen.ProtocolPlan.ofKey vk F) rdTrace).run
      sTrace = some (rdFull, sFull)) :
    SameSponge E H tAlg sFull := by
  have hFoll := readAlgebra_follows' (q := p) (E := E) (H := H) hq hc hk.trace inst hni tr rdTrace
    ha htr
  obtain ⟨a, t', hAct, -, hSame⟩ := hFoll tP sTrace rdFull sFull hSameP hAlgT
  have ht' : t' = tAlg :=
    (Prod.mk.inj (Except.ok.inj (hAct.symm.trans hRun))).2
  rw [ht'] at hSame
  exact hSame

/-- The Reference opening's transcript steps, with the typed values `rd` they read. Like
    `OpenWalk.Steps`, but for a protocol plan directly (no generator `Plan` needed) and without
    the cut field (the cut is checked from `x3raw` by `phaseB` itself). -/
structure OpenSteps (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (P : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t₁ : Transcript) where
  /-- After `x1`. -/
  a1 : Transcript
  /-- After `x2`. -/
  a2 : Transcript
  /-- After `fCom`. -/
  a3 : Transcript
  /-- After `x3`. -/
  a4 : Transcript
  /-- After the `x3` evaluations. -/
  a5 : Transcript
  /-- After `x4`. -/
  a6 : Transcript
  /-- At the end. -/
  a7 : Transcript
  /-- `x3` before the cut. -/
  x3raw : Fr p
  /-- `x1`. -/
  x1 : (tmSqueezeChallenge (p := p)).run t₁ = .ok (rd.x1, a1)
  /-- `x2`. -/
  x2 : (tmSqueezeChallenge (p := p)).run a1 = .ok (rd.x2, a2)
  /-- `f_com`. -/
  fCom : (tmRead (hashableG1 E.g1)).run a2 = .ok (rd.ptNamed P .fCom, a3)
  /-- The squeeze of `x3` before its cut. -/
  x3 : (tmSqueezeChallenge (p := p)).run a3 = .ok (x3raw, a4)
  /-- The raw `x3` is the value stored in the opening record (the typed run used no cut). -/
  x3raw_eq : x3raw = rd.x3
  /-- The evaluations at `x3`. -/
  qEvals : ((List.range (pointSetCount vk F)).mapM fun _ => tmRead (hashableFr (p := p))).run
    a4 = .ok (rd.qEvals, a5)
  /-- `x4`. -/
  x4 : (tmSqueezeChallenge (p := p)).run a5 = .ok (rd.x4, a6)
  /-- `π`. -/
  pi : (tmRead (hashableG1 E.g1)).run a6 = .ok (rd.ptNamed P .pi, a7)
  /-- No byte is left. -/
  empty : a7.assertEmpty = .ok ()

/-- A successful step of the typed walk, taken apart. -/
theorem open_steps_bind_some {A B S : Type} {m : StateT S Option A}
    {f : A → StateT S Option B} {s s' : S} {b : B}
    (h : (m >>= f).run s = some (b, s')) :
    ∃ a s₁, m.run s = some (a, s₁) ∧ (f a).run s₁ = some (b, s') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, s₁⟩, h1, h2⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨a, s₁, h1, h2⟩

/-- Reading `n` scalars one by one follows the typed repeated scalar read. -/
theorem Follows_mapM_scalar {E : VerifierEnv p G₁ G₂ Gₜ} {H : Hash}
    (hq : p ≤ 2 ^ 256) : ∀ (l : List Nat),
    Follows E H (· = ·) (l.mapM fun _ => tmRead (hashableFr (p := p)))
      (timesT (scalarT (q := p) (G := G₁)) l.length)
  | [] => .pure rfl
  | b :: l => by
    rw [List.mapM_cons]
    exact .bind (Follows.scalar (q := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) hq)
      fun a _ e => .bind (Follows_mapM_scalar hq l) fun c _ e' => .pure (e ▸ e' ▸ rfl)

set_option maxHeartbeats 800000 in
/-- **The Reference makes the opening steps** from a first-half transcript in the same typed
    sponge as the typed opening walk. -/
theorem openSteps_of_openT (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (P : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t₁ : Transcript) (s s' : Sponge (Fr p) G₁)
    (b : OpenReads (Fr p) G₁) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hq : p ≤ 2 ^ 256)
    (h0 : SameSponge E H t₁ s)
    (hrun : (openT (q := p) E.g1 H false (pointSetCount vk F)).run s = some (b, s'))
    (hrest : s'.rest = [])
    (hopen : rd.opening P = b) (hpts : rd.pts.length = P.points.length) :
    Nonempty (OpenSteps E F vk P rd t₁) := by
  -- Strategy: split the typed opening run into its seven steps and transport each with
  -- `Follows.squeeze`, `Follows.point` and `follows_mapM`, as in `OpenWalk.steps`.
  unfold openT at hrun
  obtain ⟨x1, s1, r1, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨x2, s2, r2, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨fc, s3, r3, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨x3, s4, r4, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨qe, s5, r5, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨x4, s6, r6, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨pi, s7, r7, hrun⟩ := open_steps_bind_some hrun
  obtain ⟨e, rfl⟩ := Prod.mk.inj (Option.some.inj hrun)
  have he : b = { x1 := x1, x2 := x2, fCom := fc, x3 := cutX3 false x3, qEvals := qe, x4 := x4, pi := pi } := e.symm
  have hopen' : rd.opening P = b := hopen
  rw [he] at hopen'
  unfold Reads.opening at hopen'
  obtain ⟨rfl, rfl, rfl, e3, rfl, rfl, rfl⟩ := OpenReads.mk.inj hopen'
  obtain ⟨_, a0, k0, rfl, h0⟩ := Follows.squeeze (q := p) (E := E) (H := H) _ _ _ _ h0 r1
  obtain ⟨_, a1, k1, rfl, h0⟩ := Follows.squeeze (q := p) (E := E) (H := H) _ _ _ _ h0 r2
  obtain ⟨_, a2, k2, rfl, h0⟩ := Follows.point (q := p) (E := E) (H := H) hc _ _ _ _ h0 r3
  obtain ⟨_, a3, k3, rfl, h0⟩ := Follows.squeeze (q := p) (E := E) (H := H) _ _ _ _ h0 r4
  rw [← List.length_range (n := pointSetCount vk F)] at r5
  obtain ⟨_, a4, k4, rfl, h0⟩ :=
    Follows_mapM_scalar (p := p) (E := E) (H := H) hq (List.range (pointSetCount vk F))
      _ _ _ _ h0 r5
  obtain ⟨_, a5, k5, rfl, h0⟩ := Follows.squeeze (q := p) (E := E) (H := H) _ _ _ _ h0 r6
  obtain ⟨_, a6, k6, rfl, h0⟩ := Follows.point (q := p) (E := E) (H := H) hc _ _ _ _ h0 r7
  refine ⟨⟨a0, a1, a2, a3, a4, a5, a6, _, k0, k1, k2, k3, ?_, k4, k5, k6, ?_⟩⟩
  · have h := e3.symm
    unfold cutX3 at h
    simpa using h
  · obtain ⟨d, hd, hpos⟩ := h0.unread
    refine (assertEmpty_ok_iff _).mpr ?_
    rw [hd, hpos, hrest, ByteArray.size_append]
    rfl

/-- Running a lifted computation followed by a continuation. -/
theorem lift_bind_run {A B : Type} (e : Except Fault A) (f : A → TranscriptM B)
    (t : Transcript) :
    ((StateT.lift e >>= f).run t) =
      (match e with
       | .error err => .error err
       | .ok a => (f a).run t) := by
  cases e with
  | error err => rfl
  | ok a => rfl

/-- Two successful squeezes with outputs from related transcripts and agreeing hashes leave related
    next transcripts. -/
theorem squeeze_next_rel {t t' a a' : Transcript} {x x' : Fr p} {H H' : Hash}
    (h1 : (tmSqueezeChallenge (p := p)).run t = .ok (x, a))
    (h2 : (tmSqueezeChallenge (p := p)).run t' = .ok (x', a'))
    (ht : SameExceptHash t t') (hth : t.hash = H) (ht'h : t'.hash = H')
    (hH : H t.state = H' t'.state) : SameExceptHash a a' := by
  obtain ⟨x0, t2, t2', hr1, hr2, hrel⟩ := tmSqueeze_same (p := p) ht hth ht'h hH
  have e1 : Except.ok (x, a) = Except.ok (x0, t2) := h1.symm.trans hr1
  have e2 : Except.ok (x', a') = Except.ok (x0, t2') := h2.symm.trans hr2
  cases e1
  cases e2
  exact hrel

/-- Two successful reads of the same value from related transcripts leave related next
    transcripts. -/
theorem read_next_rel {T : Type} (hsh : Midfall.Halo2.Hashable T) {t t' a a' : Transcript} {v : T}
    (h1 : (tmRead hsh).run t = .ok (v, a))
    (h2 : (tmRead hsh).run t' = .ok (v, a'))
    (ht : SameExceptHash t t') : SameExceptHash a a' := by
  obtain ⟨t2', hr2, hrel⟩ := (hashFree_read hsh).ok t t' v a ht h1
  have e : Except.ok (v, a') = Except.ok (v, t2') := h2.symm.trans hr2
  cases e
  exact hrel

/-- Running a transcript action followed by a continuation. -/
theorem tm_run_ok {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B}
    {t t' : Transcript} {a : A} (h : m.run t = .ok (a, t')) :
    (m >>= f).run t = (f a).run t' := by
  rw [StateT.run_bind, h]
  rfl

/-- Running a lifted computation followed by a continuation. -/
theorem tm_lift_ok {A B : Type} {e : Except Fault A} {f : A → TranscriptM B}
    {t : Transcript} {a : A} (h : e = .ok a) :
    (StateT.lift e >>= f).run t = (f a).run t := by
  rw [h]
  rfl

/-- One pure lift-and-return step has related outcomes from related transcripts. -/
theorem outcomeSame_liftPure {A B : Type} (e : Except Fault A) (g : A → B)
    {t t' : Transcript} (ht : SameExceptHash t t') :
    OutcomeSame ((StateT.lift e >>= fun a => pure (g a) : TranscriptM B).run t)
      ((StateT.lift e >>= fun a => pure (g a) : TranscriptM B).run t') := by
  rw [lift_bind_run e (fun a => pure (g a)) t,
    lift_bind_run e (fun a => pure (g a)) t']
  cases e with
  | error e => exact outcomeSame_error
  | ok a =>
    change OutcomeSame ((pure (g a) : TranscriptM B).run t)
      ((pure (g a) : TranscriptM B).run t')
    rw [stateT_pure_run (g a) t, stateT_pure_run (g a) t']
    exact outcomeSame_ok ht

/-- Two pure lift-and-return steps have related outcomes from related transcripts. -/
theorem outcomeSame_lift2 {A B C : Type} (e1 : Except Fault A) (f : A → Except Fault B)
    (g : B → C) {t t' : Transcript} (ht : SameExceptHash t t') :
    OutcomeSame
      ((StateT.lift e1 >>= fun a => StateT.lift (f a) >>= fun b =>
        pure (g b) : TranscriptM C).run t)
      ((StateT.lift e1 >>= fun a => StateT.lift (f a) >>= fun b =>
        pure (g b) : TranscriptM C).run t') := by
  -- Strategy: case on the two lifted `Except` computations; errors agree and success leaves the
  -- starting transcripts related.
  rw [lift_bind_run e1 (fun a => StateT.lift (f a) >>= fun b => pure (g b)) t,
    lift_bind_run e1 (fun a => StateT.lift (f a) >>= fun b => pure (g b)) t']
  cases e1 with
  | error e => exact outcomeSame_error
  | ok a =>
    change OutcomeSame ((StateT.lift (f a) >>= fun b => pure (g b)).run t)
      ((StateT.lift (f a) >>= fun b => pure (g b)).run t')
    rw [lift_bind_run (f a) (fun b => pure (g b)) t,
      lift_bind_run (f a) (fun b => pure (g b)) t']
    cases hfa : f a with
    | error e => exact outcomeSame_error
    | ok b =>
      change OutcomeSame ((pure (g b) : TranscriptM C).run t)
        ((pure (g b) : TranscriptM C).run t')
      rw [stateT_pure_run (g b) t, stateT_pure_run (g b) t']
      exact outcomeSame_ok ht

set_option maxHeartbeats 800000 in
/-- The states reached by the opening steps, in closed form, from a first-half transcript in the
    typed sponge `s0`. -/
theorem openSteps_state_formulas (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (P : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t : Transcript) (s0 : Sponge (Fr p) G₁)
    (S : OpenSteps E F vk P rd t) (ht : SameSponge E H t s0) :
    let q1 := s0.state
    let q2 := wordToBytesBE (H q1)
    let q3 := wordToBytesBE (H q2) ++ E.g1.toEip (rd.ptNamed P .fCom)
    let q4 := wordToBytesBE (H q3) ++ encodeContractProof (p := p) E.g1 (rd.qEvals.map Msg.fr)
    S.a1.state = q2 ∧
    S.a2.state = wordToBytesBE (H q2) ∧
    S.a3.state = q3 ∧
    S.a4.state = wordToBytesBE (H q3) ∧
    S.a5.state = q4 ∧
    S.a6.state = wordToBytesBE (H q4) ∧
    S.a7.state = wordToBytesBE (H q4) ++ E.g1.toEip (rd.ptNamed P .pi) := by
  -- Strategy: each step's `run_props` lemma gives the state update; the hash is unchanged along
  -- the walk, and the scalar block uses `tmReadScalars_props`.
  dsimp only
  have hHash0 : t.hash = H := ht.hash
  have hSt0 : t.state = s0.state := ht.state
  obtain ⟨hst1, hbuf1, hpos1, hhash1⟩ := tmSqueeze_run_props (p := p) S.x1
  obtain ⟨hst2, hbuf2, hpos2, hhash2⟩ := tmSqueeze_run_props (p := p) S.x2
  obtain ⟨hst3, hbuf3, hpos3, hhash3⟩ := tmRead_run_props (hashableG1 E.g1) S.fCom
  obtain ⟨hst4, hbuf4, hpos4, hhash4⟩ := tmSqueeze_run_props (p := p) S.x3
  obtain ⟨hlen5, hst5, hbuf5', hhash5, hpos5⟩ :=
    tmReadScalars_props (p := p) (G₁ := G₁) E.g1 (List.range (pointSetCount vk F))
      S.a4 S.a5 rd.qEvals S.qEvals
  obtain ⟨hst6, hbuf6, hpos6, hhash6⟩ := tmSqueeze_run_props (p := p) S.x4
  obtain ⟨hst7, hbuf7, hpos7, hhash7⟩ := tmRead_run_props (hashableG1 E.g1) S.pi
  have hh1 : S.a1.hash = H := hhash1.trans hHash0
  have hh2 : S.a2.hash = H := hhash2.trans hh1
  have hh3 : S.a3.hash = H := hhash3.trans hh2
  have hh4 : S.a4.hash = H := hhash4.trans hh3
  have hh5 : S.a5.hash = H := hhash5.trans hh4
  have hh6 : S.a6.hash = H := hhash6.trans hh5
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hst1, hHash0, hSt0]
  · rw [hst2, hh1, hst1, hHash0, hSt0]
  · rw [hst3, hst2, hh1, hst1, hHash0, hSt0]
    rfl
  · rw [hst4, hh3, hst3, hst2, hh1, hst1, hHash0, hSt0]
    rfl
  · rw [hst5, hst4, hh3, hst3, hst2, hh1, hst1, hHash0, hSt0]
    rfl
  · rw [hst6, hh5, hst5, hst4, hh3, hst3, hst2, hh1, hst1, hHash0, hSt0]
    rfl
  · rw [hst7, hst6, hh5, hst5, hst4, hh3, hst3, hst2, hh1, hst1, hHash0, hSt0]
    rfl

set_option maxHeartbeats 1200000 in
/-- If the two hashes agree at the four opening squeeze inputs, the two openings built from
    related first-half transcripts leave related transcripts at every step. -/
theorem openSteps_related (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (P : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t t' : Transcript) (s0 : Sponge (Fr p) G₁)
    (S : OpenSteps E F vk P rd t) (S' : OpenSteps E F vk P rd t')
    (ht : SameSponge E H t s0) (ht' : SameSponge E H' t' s0)
    (hSameT : SameExceptHash t t')
    (q1 q2 q3 q4 : Bytes)
    (hq1 : s0.state = q1)
    (hq2 : q2 = wordToBytesBE (H q1))
    (hq3 : q3 = wordToBytesBE (H q2) ++ E.g1.toEip (rd.ptNamed P .fCom))
    (hq4 : q4 = wordToBytesBE (H q3) ++ encodeContractProof (p := p) E.g1 (rd.qEvals.map Msg.fr))
    (hHq1 : H q1 = H' q1) (hHq2 : H q2 = H' q2)
    (hHq3 : H q3 = H' q3) (hHq4 : H q4 = H' q4) :
    SameExceptHash S.a1 S'.a1 ∧ SameExceptHash S.a2 S'.a2 ∧
    SameExceptHash S.a3 S'.a3 ∧ SameExceptHash S.a4 S'.a4 ∧
    SameExceptHash S.a5 S'.a5 ∧ SameExceptHash S.a6 S'.a6 ∧
    SameExceptHash S.a7 S'.a7 := by
  -- Strategy: compute the state at each step from `openSteps_state_formulas`, show the two
  -- hash evaluations agree at q1..q4, and apply `squeeze_next_rel` / `read_next_rel` and
  -- hash-freeness of the scalar block.
  have hSF := openSteps_state_formulas (p := p) E H F vk P rd t s0 S ht
  have hSF' := openSteps_state_formulas (p := p) E H' F vk P rd t' s0 S' ht'
  dsimp only at hSF hSF'
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6, hS7⟩ := hSF
  obtain ⟨hS1', hS2', hS3', hS4', hS5', hS6', hS7'⟩ := hSF'
  -- rewrite the states into q1..q4.
  have hS1q : S.a1.state = q2 := hS1.trans (by rw [hq1, ← hq2])
  have hS2q : S.a2.state = wordToBytesBE (H q2) := by
    rw [hS2, hq1, ← hq2]
  have hS3q : S.a3.state = q3 := hS3.trans (by rw [hq1, ← hq2, ← hq3])
  have hS4q : S.a4.state = wordToBytesBE (H q3) := by
    rw [hS4, hq1, ← hq2, ← hq3]
  have hS5q : S.a5.state = q4 := hS5.trans (by rw [hq1, ← hq2, ← hq3, ← hq4])
  have hS6q : S.a6.state = wordToBytesBE (H q4) := by
    rw [hS6, hq1, ← hq2, ← hq3, ← hq4]
  have hS7q : S.a7.state = wordToBytesBE (H q4) ++ E.g1.toEip (rd.ptNamed P .pi) := by
    rw [hS7, hq1, ← hq2, ← hq3, ← hq4]
  have hHq1s : H' q1 = H q1 := hHq1.symm
  have hHq2s : H' q2 = H q2 := hHq2.symm
  have hHq3s : H' q3 = H q3 := hHq3.symm
  have hHq4s : H' q4 = H q4 := hHq4.symm
  have hS1q' : S'.a1.state = q2 := by
    rw [hS1', hq1, hHq1s, ← hq2]
  have hS2q' : S'.a2.state = wordToBytesBE (H q2) := by
    rw [hS2', hq1, hHq1s, ← hq2, hHq2s]
  have hS3q' : S'.a3.state = q3 := by
    rw [hS3', hq1, hHq1s, ← hq2, hHq2s]
    exact hq3.symm
  have hS4q' : S'.a4.state = wordToBytesBE (H q3) := by
    rw [hS4', hq1, hHq1s, ← hq2, hHq2s, ← hq3, hHq3s]
  have hS5q' : S'.a5.state = q4 := by
    rw [hS5', hq1, hHq1s, ← hq2, hHq2s, ← hq3, hHq3s]
    exact hq4.symm
  have hS6q' : S'.a6.state = wordToBytesBE (H q4) := by
    rw [hS6', hq1, hHq1s, ← hq2, hHq2s, ← hq3, hHq3s, ← hq4, hHq4s]
  have hS7q' : S'.a7.state = wordToBytesBE (H q4) ++ E.g1.toEip (rd.ptNamed P .pi) := by
    rw [hS7', hq1, hHq1s, ← hq2, hHq2s, ← hq3, hHq3s, ← hq4, hHq4s]
  -- hash fields along each side.
  have hhT : t.hash = H := ht.hash
  have hhT' : t'.hash = H' := ht'.hash
  have hstT : H t.state = H' t'.state := by
    rw [ht.state, ht'.state, hq1]
    exact hHq1
  have hSame1 : SameExceptHash S.a1 S'.a1 :=
    squeeze_next_rel (p := p) S.x1 S'.x1 hSameT hhT hhT' hstT
  have hh1 : S.a1.hash = H := (tmSqueeze_run_props (p := p) S.x1).2.2.2.trans hhT
  have hh1' : S'.a1.hash = H' := (tmSqueeze_run_props (p := p) S'.x1).2.2.2.trans hhT'
  have hst1 : H S.a1.state = H' S'.a1.state := by
    rw [hS1q, hS1q']
    exact hHq2
  have hSame2 : SameExceptHash S.a2 S'.a2 :=
    squeeze_next_rel (p := p) S.x2 S'.x2 hSame1 hh1 hh1' hst1
  have hh2 : S.a2.hash = H := (tmSqueeze_run_props (p := p) S.x2).2.2.2.trans hh1
  have hh2' : S'.a2.hash = H' := (tmSqueeze_run_props (p := p) S'.x2).2.2.2.trans hh1'
  have hSame3 : SameExceptHash S.a3 S'.a3 :=
    read_next_rel (hashableG1 E.g1) S.fCom S'.fCom hSame2
  have hh3 : S.a3.hash = H := (tmRead_run_props (hashableG1 E.g1) S.fCom).2.2.2.trans hh2
  have hh3' : S'.a3.hash = H' :=
    (tmRead_run_props (hashableG1 E.g1) S'.fCom).2.2.2.trans hh2'
  have hst3 : H S.a3.state = H' S'.a3.state := by
    rw [hS3q, hS3q']
    exact hHq3
  have hSame4 : SameExceptHash S.a4 S'.a4 :=
    squeeze_next_rel (p := p) S.x3 S'.x3 hSame3 hh3 hh3' hst3
  have hh4 : S.a4.hash = H := (tmSqueeze_run_props (p := p) S.x3).2.2.2.trans hh3
  have hh5a : S.a5.hash = H := by
    obtain ⟨-, hs, -, hh, -⟩ := tmReadScalars_props (p := p) (G₁ := G₁) E.g1
      (List.range (pointSetCount vk F)) S.a4 S.a5 rd.qEvals S.qEvals
    exact hh.trans hh4
  -- scalar reads are hash-free.
  have hSame5 : SameExceptHash S.a5 S'.a5 := by
    have hhf := hashFree_listMapM (List.range (pointSetCount vk F))
      (fun _ => hashFree_read (hashableFr (p := p)))
    obtain ⟨t2', hrun', hrel⟩ := hhf.ok S.a4 S'.a4 rd.qEvals S.a5 hSame4 S.qEvals
    have e : Except.ok (rd.qEvals, S'.a5) = Except.ok (rd.qEvals, t2') :=
      S'.qEvals.symm.trans hrun'
    cases e
    exact hrel
  have hh5 : S.a5.hash = H := hh5a
  have hst5 : H S.a5.state = H' S'.a5.state := by
    rw [hS5q, hS5q']
    exact hHq4
  have hh5b : S'.a5.hash = H' := by
    obtain ⟨-, hs, -, hh, -⟩ := tmReadScalars_props (p := p) (G₁ := G₁) E.g1
      (List.range (pointSetCount vk F)) S'.a4 S'.a5 rd.qEvals S'.qEvals
    have hh4' : S'.a4.hash = H' :=
      ((tmSqueeze_run_props (p := p) S'.x3).2.2.2).trans hh3'
    exact hh.trans hh4'
  have hSame6 : SameExceptHash S.a6 S'.a6 :=
    squeeze_next_rel (p := p) S.x4 S'.x4 hSame5 hh5 hh5b hst5
  have hSame7 : SameExceptHash S.a7 S'.a7 :=
    read_next_rel (hashableG1 E.g1) S.pi S'.pi hSame6
  exact ⟨hSame1, hSame2, hSame3, hSame4, hSame5, hSame6, hSame7⟩

/-- The run of `phaseA` with no dummy queries reduces to its two response squeezes and its two
    pure lifts. -/
theorem phaseA_run_steps (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (P : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t₁ : Transcript) (S : OpenSteps E F vk P rd t₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) :
    (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      ((StateT.lift (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs) >>=
        fun r => StateT.lift (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field rd.x1 r.1 r.2) >>=
        fun r2 => pure ({ x1 := rd.x1, x2 := rd.x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁) : TranscriptM _)).run S.a2 := by
  -- Strategy: unfold `phaseA`, drop the false dummy branch, run the two squeezes with `S.x1`,
  -- `S.x2`, and observe the lifts leave the transcript at `S.a2`.
  unfold phaseA
  simp only [Bool.false_eq_true, ite_false, pure_bind]
  have h1 : (tmSqueezeChallenge (p := p)).run t₁ = .ok (rd.x1, S.a1) := S.x1
  have h2 : (tmSqueezeChallenge (p := p)).run S.a1 = .ok (rd.x2, S.a2) := S.x2
  rw [StateT.run_bind, h1]
  change ((tmSqueezeChallenge (p := p)) >>= fun x2 =>
    StateT.lift (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs) >>= fun r =>
    StateT.lift (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field rd.x1 r.1 r.2) >>= fun r2 =>
    pure ({ x1 := rd.x1, x2 := x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁)).run S.a1 =
    ((StateT.lift (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs) >>=
      fun r => StateT.lift (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field rd.x1 r.1 r.2) >>=
      fun r2 => pure ({ x1 := rd.x1, x2 := rd.x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁) : TranscriptM _)).run S.a2
  rw [StateT.run_bind, h2]
  rfl

/-- Extracting the first step of a `TranscriptM` bind. -/
private theorem c_tm_bind_ok {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B}
    {t t' : Transcript} {b : B} (h : (m >>= f).run t = .ok (b, t')) :
    ∃ a t₁, m.run t = .ok (a, t₁) ∧ (f a).run t₁ = .ok (b, t') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, t₁⟩, h1, h2⟩ := Midfall.Proofs.bind_ok h
  exact ⟨a, t₁, h1, h2⟩

/-- Extracting a lifted computation followed by a continuation. -/
private theorem c_tm_lift_bind_ok {A B : Type} {m : Except Fault A} {f : A → TranscriptM B}
    {t t' : Transcript} {b : B} (h : (StateT.lift m >>= f).run t = .ok (b, t')) :
    ∃ a, m = .ok a ∧ (f a).run t = .ok (b, t') := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

/-- A `pure` run returns its value. -/
private theorem c_tm_pure_ok {A : Type} {x a : A} {t t' : Transcript}
    (h : (pure x : TranscriptM A).run t = .ok (a, t')) : x = a := by
  cases h
  rfl

/-- **The number of point-set evaluations of `phaseA` is the key's `pointSetCount`** whenever the
    first half (with shapes) and `linearizeAt` succeeded. -/
theorem phaseA_qEvalSets_size_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (H : Hash)
    (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyShape vk F)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁))
    (qs : Array (VerifierQuery (Fr p) G₁)) (cp : ChunkPartials p)
    (hlin : Midfall.Proofs.ZeroSafe.linearizeAtVia cp E F vk inst tr alg = .ok qs)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (t₂ : Transcript)
    (hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      .ok (a, t₂)) :
    a.qEvalSets.size = pointSetCount vk F := by
  -- Strategy: `reads_firstHalf` gives the trace and algebra shapes; `linearizeVia_queries` gives
  -- the key's query shapes; `pointSetsAt_of_ok` and `pointSetsAt_eq_count` identify the grouping
  -- size with `pointSetCount`; `buildQ_size` carries it to `a.qEvalSets`.
  have hfirst : (prepareUpToAlgebra (p := p) E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) = .ok ((tr, alg), t₁) := by
    simpa only [runUpToAlgebra] using hrun
  obtain ⟨-, -, -, -, hshape, -⟩ :=
    (reads_firstHalf (p := p) (G₁ := G₁) E.g1 F vk inst)
      (Transcript.initWithHash H (msgsWire E ms)) t₁ (tr, alg) hfirst
  obtain ⟨htrShape, halgShape⟩ := hshape
  have hlinVia : linearizeVia cp E.delta vk tr.adviceCommitments
      solCommitted tr.y tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges alg =
        .ok qs := by
    have h := hlin
    unfold Midfall.Proofs.ZeroSafe.linearizeAtVia at h
    rw [hE.committed] at h
    simpa only [ite_true] using h
  obtain ⟨hs, front, lin, hfl, hfront⟩ :=
    linearizeVia_queries (chunkPartials := cp) (p := p)
      htrShape halgShape (committed := solCommitted) rfl hlinVia
  -- extract the grouping and buildQ from phaseA's success
  unfold phaseA at hA
  simp only [Bool.false_eq_true, ite_false, pure_bind] at hA
  obtain ⟨x1, tA1, -, hA⟩ := c_tm_bind_ok hA
  obtain ⟨x2, tA2, -, hA⟩ := c_tm_bind_ok hA
  obtain ⟨⟨cm, ps⟩, hgroup, hA⟩ := c_tm_lift_bind_ok hA
  obtain ⟨⟨qc, qe, pts⟩, hbuild, hA⟩ := c_tm_lift_bind_ok hA
  cases c_tm_pure_ok hA
  have hpt := pointSetsAt_of_ok (vk := vk) (F := F) (x := alg.x) (qs := qs)
    hs ⟨front, lin, hfl, hfront⟩ (r := (cm, ps)) hgroup
  have hcount := pointSetsAt_eq_count (vk := vk) (F := F) (x := alg.x)
    (Or.inr hk.pointSets) hpt
  have hqe := buildQ_size (G₂ := G₂) (Gₜ := Gₜ) (F := F) (fc := E.field)
    (x1 := x1) (cm := cm) (pointSets := ps) (r := (qc, qe, pts)) hbuild
  simpa [hqe, hcount]

theorem phaseA_qEvalSets_size (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (H : Hash)
    (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyShape vk F)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁))
    (qs : Array (VerifierQuery (Fr p) G₁))
    (hlin : linearizeAt E F vk inst tr alg = .ok qs)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (t₂ : Transcript)
    (hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      .ok (a, t₂)) :
    a.qEvalSets.size = pointSetCount vk F := by
  exact phaseA_qEvalSets_size_via E F vk inst H ms hE hk tr alg t₁ hrun qs
    (rustPartials (p := p)) (by
      unfold Midfall.Proofs.ZeroSafe.linearizeAtVia
      rw [hE.committed]
      simp only [ite_true]
      rw [Midfall.Proofs.ZeroSafe.linearizeVia_rust]
      have h := hlin
      unfold linearizeAt at h
      rw [hE.committed] at h
      simpa only [ite_true] using h) a t₂ hA


/-- Running `prepareUpToAlgebra` on a successful `parseTrace` reduces to the `readAlgebra`
    outcome (the committed-instance check passes in the deployed shape). -/
theorem prepareUpToAlgebra_run_of_parse (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hcomm : F.committedInstances = true)
    (tr : VerifierTrace (Fr p) G₁) (tP : Transcript)
    (hParse : (parseTrace E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) = .ok (tr, tP)) :
    (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) =
      match (Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups
        tr.trashcans 1 1 (solInstances inst)).run tP with
      | .error e => .error e
      | .ok (alg, tAlg) => .ok ((tr, alg), tAlg) := by
  unfold prepareUpToAlgebra
  rw [tm_run_ok hParse]
  simp only [hcomm, ite_true]
  have hempty : (solCommitted : Array (Array G₁)).isEmpty = false := by simp [solCommitted]
  have hnb : ((solCommitted : Array (Array G₁))[0]?.map fun r => r.size).getD 0 = 1 := by
    simp [solCommitted]
  have hsz : (solInstances inst).size = 1 := by simp [solInstances]
  rw [hempty, hnb, hsz]
  simp only [Bool.false_eq_true, ite_false]
  rw [StateT.run_bind]
  cases hr : (Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups
      tr.trashcans 1 1 (solInstances inst)).run tP with
  | error e => simp
  | ok v =>
    obtain ⟨alg, tAlg⟩ := v
    simp

/-- A successful first half built from `parseTrace` and `readAlgebra` is a successful
    `runUpToAlgebra`. -/
theorem runUpToAlgebra_ok_of_read (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hcomm : F.committedInstances = true)
    (tr : VerifierTrace (Fr p) G₁) (tP : Transcript)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (tAlg : Transcript)
    (hParse : (parseTrace E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) = .ok (tr, tP))
    (hRead : (Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups
      tr.trashcans 1 1 (solInstances inst)).run tP = .ok (alg, tAlg)) :
    runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), tAlg) := by
  unfold runUpToAlgebra
  rw [prepareUpToAlgebra_run_of_parse E H F vk inst ms hcomm tr tP hParse, hRead]

/-- `Verifier.prepare` splits after a successful first half. -/
theorem prepare_run_of_firstHalf (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (tAlg : Transcript)
    (hFirst : (prepareUpToAlgebra (p := p) E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H (msgsWire E ms)) = .ok ((tr, alg), tAlg)) :
    (Verifier.prepare (p := p) E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms)) =
      (prepareFromAlgebra (p := p) E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst) tr alg).run tAlg := by
  rw [prepare_split]
  rw [tm_run_ok hFirst]

/-- `prepareFromAlgebra` on a successful `linearizeAt` reduces to the `multiPrepare` outcome
    with the `Error::Opening` collapse of the non-panic faults. -/
theorem prepareFromAlgebra_run_of_linearize (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (hcomm : F.committedInstances = true)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (t : Transcript)
    (hlin : linearizeAt E F vk inst tr alg = .ok qs) :
    (prepareFromAlgebra (p := p) E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst) tr alg).run t =
      match (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
        E.dummyQueries qs).run t with
      | .ok (g, t2) => .ok (g, t2)
      | .error (Fault.panic site) => .error (Fault.panic site)
      | .error (Fault.error _) => .error (Fault.error Error.opening) := by
  have hlin' := hlin
  unfold linearizeAt at hlin'
  rw [hcomm] at hlin'
  simp only [ite_true] at hlin'
  unfold prepareFromAlgebra
  rw [hcomm]
  simp only [ite_true]
  dsimp only [Pcs.kzg]
  simp only [StateT.run_bind, StateT.run_lift, hlin']
  cases hm : (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
      E.dummyQueries qs).run t with
  | ok p =>
    obtain ⟨g, t2⟩ := p
    have hm' : (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
        E.dummyQueries qs) t = Except.ok (g, t2) := hm
    simp [hm', StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
      StateT.run_lift, StateT.run_throw, StateT.run, StateT.bind, StateT.lift,
      StateT.pure, StateT.get, StateT.set, Bind.bind, Pure.pure, Except.bind, Except.pure]
  | error e =>
    cases e with
    | panic site =>
      have hm' : (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
          E.dummyQueries qs) t = Except.error (Fault.panic site) := hm
      simp [hm', StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        StateT.run_lift, StateT.run_throw, StateT.run, StateT.bind, StateT.lift,
        StateT.pure, StateT.get, StateT.set, Bind.bind, Pure.pure, Except.bind, Except.pure]
      rfl
    | error err =>
      have hm' : (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
          E.dummyQueries qs) t = Except.error (Fault.error err) := hm
      simp [hm', StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_pure,
        StateT.run_lift, StateT.run_throw, StateT.run, StateT.bind, StateT.lift,
        StateT.pure, StateT.get, StateT.set, Bind.bind, Pure.pure, Except.bind, Except.pure]
      rfl

/-- A lift-then-pure action leaves the transcript unchanged. -/
theorem tm_liftPure_ok_transcript {A B : Type} (e : Except Fault A) (g : A → B)
    {t t' : Transcript} {b : B}
    (h : (StateT.lift e >>= fun a => pure (g a) : TranscriptM B).run t = .ok (b, t')) :
    t' = t := by
  rw [lift_bind_run e (fun a => pure (g a)) t] at h
  cases e with
  | error err => cases h
  | ok a =>
    cases h
    rfl

/-- A two-lift-then-pure action leaves the transcript unchanged. -/
theorem tm_lift2Pure_ok_transcript {A B C : Type} (e1 : Except Fault A)
    (f : A → Except Fault B) (g : B → C)
    {t t' : Transcript} {c : C}
    (h : (StateT.lift e1 >>= fun a => StateT.lift (f a) >>= fun b =>
      pure (g b) : TranscriptM C).run t = .ok (c, t')) :
    t' = t := by
  rw [lift_bind_run e1 (fun a => StateT.lift (f a) >>= fun b => pure (g b)) t] at h
  cases e1 with
  | error err => cases h
  | ok a =>
    have h2 : (StateT.lift (f a) >>= fun b => pure (g b) : TranscriptM C).run t =
        .ok (c, t') := h
    exact tm_liftPure_ok_transcript (f a) g h2

/-- **Phase A outcome on related typed steps**: the phase-A run on `t₁` (with steps `S`) and on
    `t₁'` (with steps `S'`) have the same outcome whenever `S.a2` and `S'.a2` differ only in the
    hash. On success the phase-A record is the same. -/
theorem phaseA_steps_outcome_same (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (Pplan : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t₁ t₁' : Transcript)
    (S : OpenSteps E F vk Pplan rd t₁) (S' : OpenSteps E F vk Pplan rd t₁')
    (qs : Array (VerifierQuery (Fr p) G₁))
    (hSame2 : SameExceptHash S.a2 S'.a2) :
    OutcomeSame
      ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁)
      ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁') := by
  rw [phaseA_run_steps (p := p) E F vk Pplan rd t₁ S qs,
    phaseA_run_steps (p := p) E F vk Pplan rd t₁' S' qs]
  exact outcomeSame_lift2 (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs)
    (fun r => MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field rd.x1 r.1 r.2)
    (fun r2 => ({ x1 := rd.x1, x2 := rd.x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁)) hSame2

/-- A successful phase-A run on `t₁` (with steps `S`) ends at `S.a2`: the phase-A lifts do not
    change the transcript. -/
theorem phaseA_run_ok_transcript (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (Pplan : Midfall.Gen.ProtocolPlan)
    (rd : Reads (Fr p) G₁) (t₁ : Transcript)
    (S : OpenSteps E F vk Pplan rd t₁)
    (qs : Array (VerifierQuery (Fr p) G₁))
    {a : MultiPrepare.PhaseA (Fr p) G₁} {t₂ : Transcript}
    (hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      .ok (a, t₂)) :
    t₂ = S.a2 := by
  rw [phaseA_run_steps (p := p) E F vk Pplan rd t₁ S qs] at hA
  refine tm_lift2Pure_ok_transcript
    (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs)
    (fun r => MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field rd.x1 r.1 r.2)
    (fun r2 => ({ x1 := rd.x1, x2 := rd.x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁)) hA

/-- **Phase A depends on the hash only through its two response squeezes.** -/
theorem phaseA_outcome_same (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (t t' : Transcript)
    (hSame : SameExceptHash t t')
    (hth : t.hash = H) (ht'h : t'.hash = H')
    (h1 : H t.state = H' t'.state)
    (h2 : H (wordToBytesBE (H t.state)) = H' (wordToBytesBE (H' t'.state)))
    (hd : E.dummyQueries = false) :
    OutcomeSame
      ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t)
      ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t') := by
  obtain ⟨x1, t1, t1', hr1, hr1', hrel1⟩ :=
    tmSqueeze_same (p := p) hSame hth ht'h h1
  have hst1 : t1.state = wordToBytesBE (H t.state) := by
    simpa [hth] using (tmSqueeze_run_props (p := p) hr1).1
  have hst1' : t1'.state = wordToBytesBE (H' t'.state) := by
    simpa [ht'h] using (tmSqueeze_run_props (p := p) hr1').1
  have hh1 : t1.hash = H := (tmSqueeze_run_props (p := p) hr1).2.2.2.trans hth
  have hh1' : t1'.hash = H' := (tmSqueeze_run_props (p := p) hr1').2.2.2.trans ht'h
  have h1' : H t1.state = H' t1'.state := by
    rw [hst1, hst1']
    exact h2
  obtain ⟨x2, t2, t2', hr2, hr2', hrel2⟩ :=
    tmSqueeze_same (p := p) hrel1 hh1 hh1' h1'
  have hleft : ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t) =
      ((StateT.lift (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs) >>=
        fun r => StateT.lift (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field x1 r.1 r.2) >>=
        fun r2 => pure ({ x1 := x1, x2 := x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁) : TranscriptM _)).run t2 := by
    unfold phaseA
    rw [hd]
    simp only [Bool.false_eq_true, ite_false, pure_bind]
    rw [tm_run_ok hr1, tm_run_ok hr2]
  have hright : ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t') =
      ((StateT.lift (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs) >>=
        fun r => StateT.lift (MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field x1 r.1 r.2) >>=
        fun r2 => pure ({ x1 := x1, x2 := x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁) : TranscriptM _)).run t2' := by
    unfold phaseA
    rw [hd]
    simp only [Bool.false_eq_true, ite_false, pure_bind]
    rw [tm_run_ok hr1', tm_run_ok hr2']
  rw [hleft, hright]
  exact outcomeSame_lift2 (constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs)
    (fun r => MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F E.field x1 r.1 r.2)
    (fun r2 => ({ x1 := x1, x2 := x2, qComs := r2.1, qEvalSets := r2.2.1, pointSets := r2.2.2 } : MultiPrepare.PhaseA (Fr p) G₁)) hrel2

/-- The phase-B run on the step `S.a2`: after `fCom`, the squeeze of `x3` and the evaluation
    reads (steps of `S`), only the pure `fEval` lift remains. -/
theorem phaseB_run_eq_lift (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (Pplan : Midfall.Gen.ProtocolPlan) (rd : Reads (Fr p) G₁)
    (t : Transcript) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (S : OpenSteps E F vk Pplan rd t)
    (hSize : a.qEvalSets.size = pointSetCount vk F) :
    (phaseB E.g1 E.field F a).run S.a2 =
      (StateT.lift (MultiPrepare.fEval a.pointSets a.qEvalSets rd.qEvals a.x2
          (if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3)) >>=
        fun fEval => pure ({ fCom := rd.ptNamed Pplan .fCom, x3raw := rd.x3, x3 := if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3, qEvalsOnX3 := rd.qEvals, fEval := fEval } : MultiPrepare.PhaseB (Fr p) G₁)).run S.a5 := by
  have hQ : ((List.range a.qEvalSets.size).mapM fun _ => tmRead (hashableFr (p := p))).run
      S.a4 = .ok (rd.qEvals, S.a5) := by
    simpa [hSize] using S.qEvals
  unfold phaseB
  rw [tm_run_ok S.fCom, tm_run_ok S.x3, S.x3raw_eq, tm_run_ok hQ]

/-- A successful phase-B run on `S.a2` ends at `S.a5`: the `fEval` lift does not change the
    transcript. -/
theorem phaseB_run_ok_transcript (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (Pplan : Midfall.Gen.ProtocolPlan) (rd : Reads (Fr p) G₁)
    (t : Transcript) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (S : OpenSteps E F vk Pplan rd t)
    (hSize : a.qEvalSets.size = pointSetCount vk F)
    {b : MultiPrepare.PhaseB (Fr p) G₁} {t₂ : Transcript}
    (hB : (phaseB E.g1 E.field F a).run S.a2 = .ok (b, t₂)) :
    t₂ = S.a5 := by
  rw [phaseB_run_eq_lift (p := p) E F vk Pplan rd t a S hSize] at hB
  exact tm_liftPure_ok_transcript _ _ hB

/-- **Phase B is the same under two hashes in related transcripts**, for the same phase-A record
    and the same first-half opening reads. -/
theorem phaseB_outcome_same (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (Pplan : Midfall.Gen.ProtocolPlan) (rd : Reads (Fr p) G₁)
    (t t' : Transcript) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (S : OpenSteps E F vk Pplan rd t) (S' : OpenSteps E F vk Pplan rd t')
    (hSize : a.qEvalSets.size = pointSetCount vk F)
    (hSame5 : SameExceptHash S.a5 S'.a5) :
    OutcomeSame ((phaseB E.g1 E.field F a).run S.a2)
      ((phaseB E.g1 E.field F a).run S'.a2) := by
  let x3 : Fr p := if F.truncatedChallenges then truncate E.field.numBits rd.x3 else rd.x3
  let recT : Fr p → MultiPrepare.PhaseB (Fr p) G₁ := fun fEval =>
    { fCom := rd.ptNamed Pplan .fCom, x3raw := rd.x3, x3 := x3,
      qEvalsOnX3 := rd.qEvals, fEval := fEval }
  have hQ : ((List.range a.qEvalSets.size).mapM fun _ => tmRead (hashableFr (p := p))).run
      S.a4 = .ok (rd.qEvals, S.a5) := by
    simpa [hSize] using S.qEvals
  have hQ' : ((List.range a.qEvalSets.size).mapM fun _ => tmRead (hashableFr (p := p))).run
      S'.a4 = .ok (rd.qEvals, S'.a5) := by
    simpa [hSize] using S'.qEvals
  have hleft : (phaseB E.g1 E.field F a).run S.a2 =
      (StateT.lift (MultiPrepare.fEval a.pointSets a.qEvalSets rd.qEvals a.x2 x3) >>=
        fun fEval => pure (recT fEval)).run S.a5 := by
    unfold phaseB
    rw [tm_run_ok S.fCom, tm_run_ok S.x3, S.x3raw_eq, tm_run_ok hQ]
  have hright : (phaseB E.g1 E.field F a).run S'.a2 =
      (StateT.lift (MultiPrepare.fEval a.pointSets a.qEvalSets rd.qEvals a.x2 x3) >>=
        fun fEval => pure (recT fEval)).run S'.a5 := by
    unfold phaseB
    rw [tm_run_ok S'.fCom, tm_run_ok S'.x3, S'.x3raw_eq, tm_run_ok hQ']
  rw [hleft, hright]
  exact outcomeSame_liftPure
    (MultiPrepare.fEval a.pointSets a.qEvalSets rd.qEvals a.x2 x3) recT hSame5

/-- **Phase C is the same under two hashes in related transcripts**, for the same phase-A and
    phase-B records and the same first-half opening reads. -/
theorem phaseC_outcome_same (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (Pplan : Midfall.Gen.ProtocolPlan) (rd : Reads (Fr p) G₁)
    (t t' : Transcript) (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (S : OpenSteps E F vk Pplan rd t) (S' : OpenSteps E F vk Pplan rd t')
    (hSame7 : SameExceptHash S.a7 S'.a7) :
    OutcomeSame ((phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S.a5)
      ((phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S'.a5) := by
  let eC : Except Fault (MSMKZG (Fr p) G₁) :=
    MultiPrepare.finalCom F E.field a.qComs b.fCom rd.x4
  let eV : Except Fault (Fr p) := MultiPrepare.vCalc F E.field b.qEvalsOnX3 b.fEval rd.x4
  let recC : MSMKZG (Fr p) G₁ → Fr p → G₁ → MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ :=
    fun finalCom v pi =>
      let piMsm := MSMKZG.appendTerm MSMKZG.init 1 pi (.custom "π")
      let scaledPi : MSMKZG (Fr p) G₁ :=
        { scalars := #[b.x3, v], bases := #[pi, P.g₁⁻¹],
          labels := #[.custom "π", .custom "-G"] }
      let acc : DualMSM (Fr p) G₁ G₂ Gₜ := { left := piMsm, right := finalCom }
      { x4 := rd.x4, finalCom := finalCom, v := v, pi := pi,
        dual := { acc with right := acc.right.addMsm scaledPi } }
  have hleft : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S.a5 =
      ((StateT.lift eC >>= fun finalCom =>
        StateT.lift eV >>= fun v =>
          tmRead (hashableG1 E.g1) >>= fun pi =>
            pure (recC finalCom v pi))).run S.a6 := by
    unfold phaseC
    rw [tm_run_ok S.x4]
  have hright : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S'.a5 =
      ((StateT.lift eC >>= fun finalCom =>
        StateT.lift eV >>= fun v =>
          tmRead (hashableG1 E.g1) >>= fun pi =>
            pure (recC finalCom v pi))).run S'.a6 := by
    unfold phaseC
    rw [tm_run_ok S'.x4]
  rw [hleft, hright]
  rw [lift_bind_run eC (fun finalCom => StateT.lift eV >>= fun v =>
    tmRead (hashableG1 E.g1) >>= fun pi => pure (recC finalCom v pi)) S.a6,
    lift_bind_run eC (fun finalCom => StateT.lift eV >>= fun v =>
      tmRead (hashableG1 E.g1) >>= fun pi => pure (recC finalCom v pi)) S'.a6]
  cases eC with
  | error e => exact outcomeSame_error
  | ok finalCom =>
    dsimp only
    rw [lift_bind_run eV (fun v => tmRead (hashableG1 E.g1) >>= fun pi =>
        pure (recC finalCom v pi)) S.a6,
      lift_bind_run eV (fun v => tmRead (hashableG1 E.g1) >>= fun pi =>
        pure (recC finalCom v pi)) S'.a6]
    cases eV with
    | error e => exact outcomeSame_error
    | ok v =>
      dsimp only
      have hP : (tmRead (hashableG1 E.g1)).run S.a6 = .ok (rd.ptNamed Pplan .pi, S.a7) := S.pi
      have hP' : (tmRead (hashableG1 E.g1)).run S'.a6 = .ok (rd.ptNamed Pplan .pi, S'.a7) :=
        S'.pi
      rw [tm_run_ok hP, tm_run_ok hP']
      rw [stateT_pure_run (recC finalCom v (rd.ptNamed Pplan .pi)),
        stateT_pure_run (recC finalCom v (rd.ptNamed Pplan .pi))]
      exact outcomeSame_ok hSame7

theorem multiPrepare_outcome_same_of_steps (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (H H' : Hash)
    (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (tAlgH tAlgH' : Transcript)
    (rd : Reads (Fr p) G₁)
    (S : OpenSteps E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd tAlgH)
    (S' : OpenSteps E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd tAlgH')
    (hE : EnvOk E F) (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F)
    (hRunUpH : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), tAlgH))
    (qs : Array (VerifierQuery (Fr p) G₁))
    (hlin : linearizeAt E F vk inst tr alg = .ok qs)
    (hRel : SameExceptHash S.a1 S'.a1 ∧ SameExceptHash S.a2 S'.a2 ∧
      SameExceptHash S.a3 S'.a3 ∧ SameExceptHash S.a4 S'.a4 ∧
      SameExceptHash S.a5 S'.a5 ∧ SameExceptHash S.a6 S'.a6 ∧
      SameExceptHash S.a7 S'.a7) :
    OutcomeSame
      ((Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
        E.dummyQueries qs).run tAlgH)
      ((Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
        E.dummyQueries qs).run tAlgH') := by
  obtain ⟨-, hSame2, -, -, hSame5, -, hSame7⟩ := hRel
  have hd := hE.dummy
  have hAOut : OutcomeSame
      ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run tAlgH)
      ((phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run tAlgH') :=
    phaseA_steps_outcome_same E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd tAlgH tAlgH' S S' qs hSame2
  have hMP_eq : ∀ (H0 : Hash) (t0 : Transcript),
      (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t0 =
      (do
        let a ← (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t0
        let b ← (phaseB E.g1 E.field F a.1).run a.2
        let c ← (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a.1 b.1).run b.2
        pure (c.1.dual, c.2)) := by
    intro H0 t0
    unfold Midfall.Halo2.multiPrepare
    rw [hd]
    simp only [StateT.run_bind, StateT.run_pure, Bind.bind, Pure.pure, Except.bind, Except.pure]
    rfl
  rw [hMP_eq H tAlgH, hMP_eq H' tAlgH']
  cases hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run tAlgH with
  | error e =>
    have hA' := hAOut.1 e hA
    simp only [hA, hA', bind, Except.bind, Pure.pure]
    exact outcomeSame_error
  | ok pa =>
    obtain ⟨a, t2⟩ := pa
    obtain ⟨t2', hA', hSameT2⟩ := hAOut.2 a t2 hA
    have ht2 : t2 = S.a2 := phaseA_run_ok_transcript E F vk _ rd tAlgH S qs hA
    have ht2' : t2' = S'.a2 :=
      phaseA_run_ok_transcript E F vk _ rd tAlgH' S' qs hA'
    have hSize : a.qEvalSets.size = pointSetCount vk F :=
      phaseA_qEvalSets_size E F vk inst H ms hE hk tr alg tAlgH hRunUpH qs hlin a t2 hA
    have hBOut : OutcomeSame
        ((phaseB E.g1 E.field F a).run S.a2)
        ((phaseB E.g1 E.field F a).run S'.a2) :=
      phaseB_outcome_same E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd tAlgH tAlgH' a S S'
        hSize hSame5
    simp only [hA, hA', bind, Except.bind, Pure.pure]
    rw [ht2, ht2']
    cases hB : (phaseB E.g1 E.field F a).run S.a2 with
    | error e =>
      have hB' := hBOut.1 e hB
      simp only [hB, hB', bind, Except.bind, Pure.pure]
      exact outcomeSame_error
    | ok pb =>
      obtain ⟨b, t3⟩ := pb
      obtain ⟨t3', hB', hSameT3⟩ := hBOut.2 b t3 hB
      have ht3 : t3 = S.a5 := phaseB_run_ok_transcript E F vk _ rd tAlgH a S hSize hB
      have ht3' : t3' = S'.a5 := phaseB_run_ok_transcript E F vk _ rd tAlgH' a S' hSize hB'
      have hCOut : OutcomeSame
          ((phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S.a5)
          ((phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S'.a5) :=
        phaseC_outcome_same E F vk (Midfall.Gen.ProtocolPlan.ofKey vk F) rd tAlgH tAlgH' a b S S'
          hSame7
      simp only [hB, hB', bind, Except.bind, Pure.pure]
      rw [ht3, ht3']
      cases hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run S.a5 with
      | error e =>
        have hC' := hCOut.1 e hC
        simp only [hC, hC', bind, Except.bind, Pure.pure]
        exact outcomeSame_error
      | ok pc =>
        obtain ⟨c, t4⟩ := pc
        obtain ⟨t4', hC', hSameT4⟩ := hCOut.2 c t4 hC
        simp only [hC, hC', bind, Except.bind, Pure.pure, Functor.map, Except.map]
        exact outcomeSame_ok hSameT4


private theorem opening_ofParts_p {G : Type} [One G] (P : Midfall.Gen.ProtocolPlan)
    (a : FirstReads (Fr p) G) (b : OpenReads (Fr p) G)
    (h : a.pts.length + 2 = P.points.length) :
    (Reads.ofParts a b).opening P = b := by
  have hl : P.points = (P.commitments.map .com ++ (List.range P.limbs).map .limb) ++
      [.fCom, .pi] := rfl
  have hn : a.pts.length =
      (P.commitments.map Midfall.Gen.ProofPoint.com ++
        (List.range P.limbs).map Midfall.Gen.ProofPoint.limb).length := by
    rw [hl, List.length_append] at h
    exact Nat.add_right_cancel h
  have hf : P.points.idxOf .fCom = a.pts.length := by
    rw [hl, List.idxOf_append_of_notMem (by simp), hn]
    rfl
  have hp : P.points.idxOf .pi = a.pts.length + 1 := by
    rw [hl, List.idxOf_append_of_notMem (by simp), hn]
    rfl
  simp [Reads.opening, Reads.ptNamed, Reads.ofParts, hf, hp, List.getD_eq_getElem?_getD]

theorem prepareFromAlgebra_run_of_linearize_error (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (hcomm : F.committedInstances = true)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (e : Fault) (t : Transcript)
    (hlin : linearizeAt E F vk inst tr alg = .error e) :
    (prepareFromAlgebra (p := p) E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst) tr alg).run t = .error e := by
  have hlin' := hlin
  unfold linearizeAt at hlin'
  rw [hcomm] at hlin'
  simp only [ite_true] at hlin'
  unfold prepareFromAlgebra
  rw [hcomm]
  simp only [ite_true]
  dsimp only [Pcs.kzg]
  simp only [StateT.run_bind, StateT.run_lift, hlin']
  simp only [bind, Except.bind]

theorem prepareMsgs_eq_of_prepare_outcome (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁))
    (hOut : OutcomeSame
      ((Verifier.prepare (p := p) E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms)))
      ((Verifier.prepare (p := p) E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst)).run (Transcript.initWithHash H' (msgsWire E ms)))) :
    prepareMsgs (Gₜ := Gₜ) E H F vk inst ms =
      prepareMsgs (Gₜ := Gₜ) E H' F vk inst ms := by
  rw [prepareMsgs_eq_run (Gₜ := Gₜ) E H F vk inst ms,
    prepareMsgs_eq_run (Gₜ := Gₜ) E H' F vk inst ms]
  cases hPH : (Verifier.prepare (p := p) E.g1 E.delta F
      (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
      solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms)) with
  | error e =>
    have hPH' := hOut.1 e hPH
    simp only [hPH, hPH', bind, Except.bind]
  | ok p =>
    obtain ⟨g, t⟩ := p
    obtain ⟨t', hPH', hSame⟩ := hOut.2 g t hPH
    have hAE : t.assertEmpty = t'.assertEmpty := by
      unfold Transcript.assertEmpty
      rw [hSame.buffer, hSame.pos]
    cases hae : t.assertEmpty with
    | error e =>
      have hae' : t'.assertEmpty = .error e := by rw [← hAE]; exact hae
      simp only [hPH, hPH', hae, hae', bind, Except.bind]
    | ok u =>
      have hae' : t'.assertEmpty = .ok u := by rw [← hAE]; exact hae
      simp only [hPH, hPH', hae, hae', bind, Except.bind, Pure.pure]


set_option maxHeartbeats 1600000 in
theorem prepareMsgs_congr_of_queries (E : VerifierEnv p G₁ G₂ Gₜ) (H H' : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F)
    (h : ∀ q ∈ queriesOf H E vk F inst ms, H q = H' q) :
    prepareMsgs (Gₜ := Gₜ) E H F vk inst ms =
      prepareMsgs (Gₜ := Gₜ) E H' F vk inst ms := by
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  have hpre : ∀ q ∈ chainQueries H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms), H q = H' q := by
    intro q hq
    apply h
    rw [queriesOf, chainQueries_blocks_split]
    exact List.mem_append_left _ hq
  have hop : ∀ q ∈ chainQueries H
      (chainEnd H (head E vk inst)
        (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms))
      (blocks.go E (openingRounds vk F)
        (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum)), H q = H' q := by
    intro q hq
    apply h
    rw [queriesOf, chainQueries_blocks_split]
    exact List.mem_append_right _ hq
  obtain ⟨rdTrace, sTrace, tr, tH, tH', pc, mult, perm, trash, limb, evalMsgs, openMsgs,
      hExecT, hExecT', hParseH, hParseH', hSameH, hSameH', hSameTP, hPtsLen, hTraceVal,
      hmsEq, hTraceRest, hTraceState, hDropTrace, hLimbLen, hEvalLen, hOpenSlots,
      hLimbG1, hEvalFr⟩ :=
    parseTrace_eq_of_queries E H H' F vk inst ms hE.codec hk hms hpre
  let limbPts : List G₁ := msgPoints limb
  let evalVals : List (Fr p) := msgFrs evalMsgs
  let xstate : Bytes := sTrace.state ++ encodeContractProof (p := p) E.g1 limb
  let rdFull : FirstReads (Fr p) G₁ :=
    { rdTrace with pts := rdTrace.pts ++ limbPts, x := frOfDigest (H xstate), evals := evalVals }
  let sFull : Sponge (Fr p) G₁ :=
    ⟨wordToBytesBE (H xstate) ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩
  have hlimbPtsLen : limbPts.length = P0.limbs := by
    have hmap := map_g1_msgPoints limb hLimbG1
    have hlen : limbPts.length = limb.length := by
      calc limbPts.length = (limbPts.map Msg.g1).length := (List.length_map _).symm
        _ = limb.length := by rw [hmap]
    exact hlen.trans hLimbLen
  have hlimbQL : limb.length = quotientLimbs vk F := by
    simpa only [P0, Midfall.Gen.ProtocolPlan.ofKey] using hLimbLen
  have hMemX0 := algebra_x_query_mem E H F vk inst ms hk limb evalMsgs openMsgs
    hDropTrace hlimbQL
  have hMemX : xstate ∈ chainQueries H (head E vk inst)
      (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms) := by
    dsimp only [xstate]
    rw [hTraceState]
    exact hMemX0
  have hHx : H xstate = H' xstate := hpre xstate hMemX
  have hStart : sTrace = ⟨sTrace.state, limb ++ (evalMsgs ++ openMsgs)⟩ := by
    cases sTrace with | mk st rst =>
      simp only at hTraceRest ⊢
      rw [hTraceRest]
  have hAlgT_H : (algebraT (q := p) E.g1 H P0 rdTrace).run sTrace =
      some (rdFull, sFull) := by
    have h := algebraT_run_of_chunks (E := E) (H := H) P0 rdTrace sTrace.state
      limb evalMsgs openMsgs hLimbLen hEvalLen hLimbG1 hEvalFr
    dsimp only at h
    rw [hStart]
    simpa [xstate, rdFull, sFull, limbPts, evalVals] using h
  have hAlgT_H' : (algebraT (q := p) E.g1 H' P0 rdTrace).run sTrace =
      some (rdFull, sFull) := by
    have h := algebraT_run_of_chunks (E := E) (H := H') P0 rdTrace sTrace.state
      limb evalMsgs openMsgs hLimbLen hEvalLen hLimbG1 hEvalFr
    dsimp only at h
    rw [hStart]
    have hHx' : H' (sTrace.state ++ encodeContractProof (p := p) E.g1 limb) =
        H (sTrace.state ++ encodeContractProof (p := p) E.g1 limb) := hHx.symm
    rw [hHx'] at h
    simpa [xstate, rdFull, sFull, limbPts, evalVals] using h
  obtain ⟨_, _, hAlgStageH, hAlgStageH', hOutRA⟩ :=
    readAlgebra_stage E H H' F vk inst ms tr tH tH' rdTrace sTrace pc mult perm trash limb
      evalMsgs openMsgs hE.codec hk hParseH hParseH' hSameH hSameH' hSameTP hTraceState
      hTraceRest hDropTrace hLimbLen hEvalLen hLimbG1 hEvalFr hpre
  let algAct : TranscriptM (Verifier.AlgebraRead (Fr p) G₁) :=
    Verifier.readAlgebra (p := p) E.g1 F vk tr.permutations tr.lookups tr.trashcans
      1 1 (solInstances inst)
  have hPrepOut : OutcomeSame
      ((Verifier.prepare (p := p) E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms)))
      ((Verifier.prepare (p := p) E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
        solCommitted (solInstances inst)).run (Transcript.initWithHash H' (msgsWire E ms))) := by
    have hOutRA' : OutcomeSame (algAct.run tH) (algAct.run tH') := by
      simpa only [algAct] using hOutRA
    cases hRA : algAct.run tH with
    | error e =>
      have hRA' := hOutRA'.1 e hRA
      have hUpH : (prepareUpToAlgebra (p := p) E.g1 F vk solCommitted (solInstances inst)).run
          (Transcript.initWithHash H (msgsWire E ms)) = .error e := by
        have hh := prepareUpToAlgebra_run_of_parse E H F vk inst ms hE.committed tr tH hParseH
        rw [hh]
        change (match algAct.run tH with
          | Except.error e => Except.error e
          | Except.ok (alg, tAlg) => Except.ok ((tr, alg), tAlg)) = .error e
        rw [hRA]
      have hUpH' : (prepareUpToAlgebra (p := p) E.g1 F vk solCommitted (solInstances inst)).run
          (Transcript.initWithHash H' (msgsWire E ms)) = .error e := by
        have hh := prepareUpToAlgebra_run_of_parse E H' F vk inst ms hE.committed tr tH' hParseH'
        rw [hh]
        change (match algAct.run tH' with
          | Except.error e => Except.error e
          | Except.ok (alg, tAlg) => Except.ok ((tr, alg), tAlg)) = .error e
        rw [hRA']
      have hpH : (Verifier.prepare (p := p) E.g1 E.delta F
          (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
          solCommitted (solInstances inst)).run (Transcript.initWithHash H (msgsWire E ms)) =
          .error e := by
        rw [prepare_split]
        rw [StateT.run_bind, hUpH]
        rfl
      have hpH' : (Verifier.prepare (p := p) E.g1 E.delta F
          (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk
          solCommitted (solInstances inst)).run (Transcript.initWithHash H' (msgsWire E ms)) =
          .error e := by
        rw [prepare_split]
        rw [StateT.run_bind, hUpH']
        rfl
      rw [hpH, hpH']
      exact outcomeSame_error
    | ok p =>
      obtain ⟨alg, tAlgH⟩ := p
      obtain ⟨tAlgH', hRA', hSameTA⟩ := hOutRA'.2 alg tAlgH hRA
      have hUpH : (prepareUpToAlgebra (p := p) E.g1 F vk solCommitted (solInstances inst)).run
          (Transcript.initWithHash H (msgsWire E ms)) = .ok ((tr, alg), tAlgH) := by
        have hh := prepareUpToAlgebra_run_of_parse E H F vk inst ms hE.committed tr tH hParseH
        rw [hh]
        change (match algAct.run tH with
          | Except.error e => Except.error e
          | Except.ok (alg, tAlg) => Except.ok ((tr, alg), tAlg)) = .ok ((tr, alg), tAlgH)
        rw [hRA]
      have hUpH' : (prepareUpToAlgebra (p := p) E.g1 F vk solCommitted (solInstances inst)).run
          (Transcript.initWithHash H' (msgsWire E ms)) = .ok ((tr, alg), tAlgH') := by
        have hh := prepareUpToAlgebra_run_of_parse E H' F vk inst ms hE.committed tr tH' hParseH'
        rw [hh]
        change (match algAct.run tH' with
          | Except.error e => Except.error e
          | Except.ok (alg, tAlg) => Except.ok ((tr, alg), tAlg)) = .ok ((tr, alg), tAlgH')
        rw [hRA']
      have hpH := prepare_run_of_firstHalf E H F vk inst ms tr alg tAlgH hUpH
      have hpH' := prepare_run_of_firstHalf E H' F vk inst ms tr alg tAlgH' hUpH'
      cases hlin : linearizeAt E F vk inst tr alg with
      | error e =>
        have hpfH := prepareFromAlgebra_run_of_linearize_error E F vk inst hE.committed tr alg e tAlgH hlin
        have hpfH' := prepareFromAlgebra_run_of_linearize_error E F vk inst hE.committed tr alg e tAlgH' hlin
        rw [hpH, hpH', hpfH, hpfH']
        exact outcomeSame_error
      | ok qs =>
        -- construct same sponge and opening steps
        let o0 : OpenReads (Fr p) G₁ := ⟨0, 0, 1, 0, [], 0, 1⟩
        let rdExt : Reads (Fr p) G₁ :=
          { (Reads.ofParts rdTrace o0) with pts := rdTrace.pts ++ List.replicate (P0.limbs + 2) 1 }
        have hExt : Extends P0 rdTrace rdExt := by
          refine ⟨List.prefix_append _ _, ?_, rfl, rfl⟩
          dsimp only [rdExt, Reads.ofParts]
          have hpoints : P0.points = (P0.commitments.map .com ++
              (List.range P0.limbs).map .limb) ++ [.fCom, .pi] := rfl
          have hpointsLen : P0.points.length = P0.commitments.length + P0.limbs + 2 := by
            rw [hpoints]; simp [Nat.add_assoc]
          rw [List.length_append, List.length_replicate, hPtsLen, hpointsLen]
          dsimp only [P0]
          omega
        have hTrEq : tr = traceOf P0 vk rdExt := hTraceVal rdExt hExt
        have hSpongeH : SameSponge E H tAlgH sFull := by
          by_cases hni : inst.size < 2 ^ 31
          · exact readAlgebra_sponge_hni E H F vk inst hE.codec hE.small hk hni tr alg
              tH tAlgH rdTrace rdFull sTrace sFull hRA hSameH hPtsLen hTraceVal hAlgT_H
          · have hor := readAlgebra_success_noPublic_or_hni E F vk inst tr.permutations
              tr.lookups tr.trashcans tH tAlgH alg hk.trace.rotations hk.trace.instances hRA
            have hpub : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 1 := hor.resolve_right hni
            exact readAlgebra_sponge_noPublic E H F vk inst hE.codec hE.small hk tr alg
              tH tAlgH rdTrace sTrace rdExt rdFull sFull hRA hSameH hTrEq hpub hAlgT_H
        have hSpongeH' : SameSponge E H' tAlgH' sFull := by
          by_cases hni : inst.size < 2 ^ 31
          · exact readAlgebra_sponge_hni E H' F vk inst hE.codec hE.small hk hni tr alg
              tH' tAlgH' rdTrace rdFull sTrace sFull hRA' hSameH' hPtsLen hTraceVal hAlgT_H'
          · have hor := readAlgebra_success_noPublic_or_hni E F vk inst tr.permutations
              tr.lookups tr.trashcans tH' tAlgH' alg hk.trace.rotations hk.trace.instances hRA'
            have hpub : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 1 := hor.resolve_right hni
            exact readAlgebra_sponge_noPublic E H' F vk inst hE.codec hE.small hk tr alg
              tH' tAlgH' rdTrace sTrace rdExt rdFull sFull hRA' hSameH' hTrEq hpub hAlgT_H'
        obtain ⟨fCom, qEvals, pi, hopenMsg, hqLen⟩ :=
          split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) openMsgs hOpenSlots
        have hevalLen' : evalMsgs.length = (evalReads vk F).length := by
          rw [hEvalLen, evals_length_ofKey vk F hk.trace.counts]
        let stH : Bytes := chainEnd H (head E vk inst)
          (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
        have hstH : stH = wordToBytesBE (H xstate) := by
          dsimp only [stH, xstate]
          rw [blocks_go_append, chainEnd_append, ← hTraceState, hDropTrace]
          have halg : blocks.go E (algebraRounds vk F) (limb ++ (evalMsgs ++ openMsgs)) =
              [(encodeContractProof (p := p) E.g1 limb, 1)] := by
            have hh := blocks_go_alg_eq (E := E) (vk := vk) (F := F) (limbMsgs := limb)
              (evalMsgs := evalMsgs) (openMsgs := openMsgs)
              (by simpa only [P0, Midfall.Gen.ProtocolPlan.ofKey] using hLimbLen)
            simpa [blocksOfChunks] using hh
          rw [halg]
          simp [chainEnd, squeezes]
        have hsFullState : sFull.state = stH ++ encodeContractProof (p := p) E.g1 evalMsgs := by
          dsimp only [sFull]
          rw [hstH]
        have hsFullRest : sFull.rest = openMsgs := rfl
        have hDropOpen : ms.drop
            ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum =
            evalMsgs ++ openMsgs := by
          rw [List.map_append, List.sum_append]
          calc ms.drop (((traceRounds vk F).map Prod.fst).sum +
                ((algebraRounds vk F).map Prod.fst).sum)
              = List.drop ((algebraRounds vk F).map Prod.fst).sum
                  (List.drop ((traceRounds vk F).map Prod.fst).sum ms) := by
                    rw [List.drop_drop]
            _ = List.drop (quotientLimbs vk F) (limb ++ (evalMsgs ++ openMsgs)) := by
                  rw [hDropTrace]; simp [algebraRounds]
            _ = evalMsgs ++ openMsgs := by
                  have hlimbQ : limb.length = quotientLimbs vk F := hlimbQL
                  rw [← hlimbQ, List.drop_left]
        let blocksOpen : List (Bytes × Nat) :=
          blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)
        have hopenAgree : ∀ q ∈ chainQueries H stH blocksOpen, H q = H' q := by
          intro q hq
          apply hop
          rw [hDropOpen]
          exact hq
        have hfieldsOpen : chainFields (p := p) H stH blocksOpen =
            chainFields (p := p) H' stH blocksOpen :=
          chainFields_congr H H' stH blocksOpen hopenAgree
        have hendOpen : chainEnd H stH blocksOpen = chainEnd H' stH blocksOpen :=
          chainEnd_congr H H' stH blocksOpen hopenAgree
        let fieldsH : List (Fr p) := chainFields (p := p) H stH blocksOpen
        let bExplicit : OpenReads (Fr p) G₁ :=
          { x1 := fieldsH.getD 0 0, x2 := fieldsH.getD 1 0, fCom := fCom,
            x3 := cutX3 false (fieldsH.getD 2 0), qEvals := qEvals,
            x4 := fieldsH.getD 3 0, pi := pi }
        let sFinal : Sponge (Fr p) G₁ := ⟨chainEnd H stH blocksOpen, []⟩
        have hOpenH : (openT (q := p) E.g1 H false (pointSetCount vk F)).run sFull =
            some (bExplicit, sFinal) := by
          have hh := openT_run_of_slots E H false vk F stH evalMsgs fCom qEvals pi
            hevalLen' hqLen
          dsimp only at hh
          have hsb : sFull = ⟨stH ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ := by
            dsimp only [sFull]
            rw [← hstH]
          rw [hsb]
          simpa [bExplicit, sFinal, blocksOpen, fieldsH, hopenMsg] using hh
        have hOpenH' : (openT (q := p) E.g1 H' false (pointSetCount vk F)).run sFull =
            some (bExplicit, sFinal) := by
          have hh := openT_run_of_slots E H' false vk F stH evalMsgs fCom qEvals pi
            hevalLen' hqLen
          dsimp only at hh
          rw [← hopenMsg] at hh
          rw [← hfieldsOpen, ← hendOpen] at hh
          have hsb : sFull = ⟨stH ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ := by
            dsimp only [sFull]
            rw [← hstH]
          rw [hsb]
          simpa [bExplicit, sFinal, blocksOpen, fieldsH, hopenMsg] using hh
        let rd : Reads (Fr p) G₁ := Reads.ofParts rdFull bExplicit
        have hptsFull : rdFull.pts.length + 2 = P0.points.length := by
          have hpts0 : rdFull.pts.length = P0.commitments.length + P0.limbs := by
            dsimp only [rdFull]
            rw [List.length_append, hPtsLen, hlimbPtsLen]
          have hpoints : P0.points = (P0.commitments.map .com ++
              (List.range P0.limbs).map .limb) ++ [.fCom, .pi] := rfl
          have hpointsLen : P0.points.length = P0.commitments.length + P0.limbs + 2 := by
            rw [hpoints]; simp [Nat.add_assoc]
          omega
        have hopen : rd.opening P0 = bExplicit := opening_ofParts_p P0 rdFull bExplicit hptsFull
        have hptsRd : rd.pts.length = P0.points.length := by
          simpa [rd, Reads.ofParts] using hptsFull
        obtain ⟨S⟩ := openSteps_of_openT E H F vk P0 rd tAlgH sFull sFinal bExplicit
          hE.codec hE.small hSpongeH hOpenH rfl hopen hptsRd
        obtain ⟨S'⟩ := openSteps_of_openT E H' F vk P0 rd tAlgH' sFull sFinal bExplicit
          hE.codec hE.small hSpongeH' hOpenH' rfl hopen hptsRd
        have hrdF : rd.ptNamed P0 .fCom = fCom := by
          have hc := congrArg (fun o : OpenReads (Fr p) G₁ => o.fCom) hopen
          simpa [Reads.opening, bExplicit] using hc
        have hrdQ : rd.qEvals = qEvals := rfl
        let q1 : Bytes := stH ++ encodeContractProof (p := p) E.g1 evalMsgs
        let q2 : Bytes := wordToBytesBE (H q1)
        let q3 : Bytes := wordToBytesBE (H q2) ++ E.g1.toEip fCom
        let q4 : Bytes := wordToBytesBE (H q3) ++
          encodeContractProof (p := p) E.g1 (qEvals.map Msg.fr)
        have hq1 : sFull.state = q1 := hsFullState
        have hq3 : q3 = wordToBytesBE (H q2) ++ E.g1.toEip (rd.ptNamed P0 .fCom) := by
          rw [hrdF]
        have hq4 : q4 = wordToBytesBE (H q3) ++
            encodeContractProof (p := p) E.g1 (rd.qEvals.map Msg.fr) := by
          rw [hrdQ]
        have hqlist := chainQueries_opening E H F vk stH evalMsgs fCom qEvals pi
          hevalLen' hqLen
        dsimp only at hqlist
        rw [← hopenMsg] at hqlist
        have hmemList : chainQueries H stH blocksOpen = [q1, q2, q3, q4] := by
          simpa only [q1, q2, q3, q4, blocksOpen] using hqlist
        have hH1 : H q1 = H' q1 := hopenAgree q1 (by rw [hmemList]; simp)
        have hH2 : H q2 = H' q2 := hopenAgree q2 (by rw [hmemList]; simp)
        have hH3 : H q3 = H' q3 := hopenAgree q3 (by rw [hmemList]; simp)
        have hH4 : H q4 = H' q4 := hopenAgree q4 (by rw [hmemList]; simp)
        have hRel := openSteps_related E H H' F vk P0 rd tAlgH tAlgH' sFull S S'
          hSpongeH hSpongeH' hSameTA q1 q2 q3 q4 hq1 rfl hq3 hq4 hH1 hH2 hH3 hH4
        have hMP := multiPrepare_outcome_same_of_steps E F vk inst H H' ms tr alg tAlgH tAlgH'
          rd S S' hE hk hms
          (runUpToAlgebra_ok_of_read E H F vk inst ms hE.committed tr tH alg tAlgH hParseH hRA)
          qs hlin hRel
        have hpfH := prepareFromAlgebra_run_of_linearize E F vk inst hE.committed tr alg qs
          tAlgH hlin
        have hpfH' := prepareFromAlgebra_run_of_linearize E F vk inst hE.committed tr alg qs
          tAlgH' hlin
        rw [hpH, hpH', hpfH, hpfH']
        cases hMPrun : (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F
            E.dummyQueries qs).run tAlgH with
        | error e =>
          have hMPrun' := hMP.1 e hMPrun
          rw [hMPrun']
          cases e with
          | panic site => exact outcomeSame_error
          | error err => exact outcomeSame_error
        | ok pm =>
          obtain ⟨g, tg⟩ := pm
          obtain ⟨tg', hMPrun', hSameTG⟩ := hMP.2 g tg hMPrun
          rw [hMPrun']
          exact outcomeSame_ok hSameTG
  exact prepareMsgs_eq_of_prepare_outcome E H H' F vk inst ms hPrepOut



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
  have hprep := prepareMsgs_congr_of_queries E H H' F vk inst ms hE hk hms h
  unfold verifyMsgs
  rw [hprep]

/-! ### Injectivity of the blocks -/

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
