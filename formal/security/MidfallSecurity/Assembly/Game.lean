import MidfallSecurity.Game.Protocol
import MidfallSecurity.Game.Experiment
import MidfallSecurity.Core.Sampler
import MidfallSecurity.Statements
import Midfall.Spec.Assumptions.Eip2537

/-!
# Layer F, W7.G2a: the Reference `ChainProtocol` and the chain laws

## What this file is
The Reference instance `refProtocol` of `Game.ChainProtocol` (chapter F §2.5, G1), the three
chain laws of `ChainProtocol.Laws` that depend only on layer A, Core and Code (`block_inj`,
`init_size`, `init_prefix`; G2-G3), and the digest fibre bound `hf` of `Core/Sampler.lean`
(G7). The soundness laws (`core`, `pairing`, `errDeg`, `diff_root`, `bad_count`) and the full
record `refLaws` are W7.G2b and are left as named fields for that task.

## What it is for
Filling the six game fields of `Layers` (§2.5) and proving T4 (`ks_bound`) at the Reference
instance. The hash-chain part is independent of the still-pending bad sets and error polynomial:
this file proves what A's closed-form chain and the codec already give.

## Where it sits
Imports `Game/Protocol.lean` (`ChainProtocol`), `Game/Experiment.lean` (`Laws` consumers),
`Core/Sampler.lean` (`digestMult`, `card_frOfDigest_fibre_le`), `Statements.lean` (`Layers`
for the pending `badSet` and `errPoly` fields; it also brings layer A's `Abstract/Chain.lean`),
and `Spec/Assumptions/Eip2537.lean` (for the zero-byte counterexample). The head-injectivity
facts of `Code/InputsBound.lean` are reproduced locally as `ref_head_inj` to keep this file
independent of the still-moving `Code/`/`Abstract/Refinement` imports. Imported by the assembly
game/T4 files (W7.G2b, W7.G3).

## Main definitions
* `RefBundle`, `RefCoeffs`: the round message bundle (`List (Msg (Fr p) G₁)`) and its
  coefficient polynomials (`List (Fr p)[X]`).
* `squeezeCount`: the number of squeezes of `Abstract.rounds` (the `ChainProtocol.k`).
* `challengesOfList`: a `Challenges` record from a list in squeeze order (inverse of
  `Abstract.Abs.challenges`'s list order).
* `refExtract`: `Core.extract` read off flattened coefficient bundles.
* `ValidCoeffs`, `coeffDiff`: representation under `τ` and the difference of two explanations.
* `refBlock`: the bytes absorbed by a protocol round (`head` at round 0, else the bundle's
  contract encoding).
* `refProtocol`: the Reference `ChainProtocol` record, parameterized by `E`, `F`, `vk`, `C`,
  `N`, the layer record `L` (for `badSet`/`errPoly`), and the acceptance predicate `accepts`.
* `refToF`: the field reduction `frOfDigest` used by the experiment.

## Main laws
* `init_size`: `(refProtocol …).init.size = 32`.
* `init_prefix`: every round-0 block starts with the key digest `init`.
* `block_inj`: block equality determines the round bundle and (at round 0) the statement,
  **under the same slot shape**. Without the shape hypothesis the statement is false:
  `not_block_inj_off_schedule` gives a concrete counterexample (`toEip 1` is 128 zero bytes,
  the same as four zero scalars). `OnSchedule` is the proposed shape predicate for
  `ChainProtocol`; `Protocol.lean` is not changed here.
* `digest_fibre_bound`: every fibre of `refToF` has at most `digestMult p` digests.

## What it does not do
It does not define `accepts` beyond a parameter: the abstract verifier `Abs.Accepts` takes `τ`
and the fixed key family `vkOf`, while `ChainProtocol` has neither in its record fields. It
also leaves the soundness fields (`core`, `pairing`, `errDeg`, `diff_root`, `bad_count`) to
W7.G2b; `refLaws` cannot be built until W7.S1/W7.S6 provide those laws.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Polynomial Classical

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## The data of a Reference round -/

/-- The messages absorbed in one protocol round (a bundle, flattened by `List.flatten` to the
    scheduled message list). -/
abbrev RefBundle (p : ℕ) [Fact (Nat.Prime p)] (G₁ : Type) : Type := List (Msg (Fr p) G₁)

/-- The coefficient polynomials of one round bundle: one polynomial per message, `0` at a scalar
    position (matching `Reps.poly`). -/
abbrev RefCoeffs (p : ℕ) [Fact (Nat.Prime p)] : Type := List (Polynomial (Fr p))

/-- **The number of squeezes of the Reference chain** (the `ChainProtocol.k`): the sum of the
    squeeze counts of `Abstract.rounds`, `nU + 10` (the user challenges and the ten named
    challenges). -/
def squeezeCount (vk : VerifyingKey (Fr p) G₁) (F : Features) : ℕ :=
  ((Abstract.rounds vk F).map Prod.snd).sum

/-- A `Challenges` record read from a list in the squeeze order of `Abs.challenges`: the first
    `nU` entries are scattered to the user-challenge indices of the phases; the ten following
    entries are `θ, β, γ, trash, y, x, x1, x2, x3, x4`, with `x3` cut when `F` truncates. -/
def challengesOfList (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ch : List (Fr p)) : Challenges (Fr p) :=
  let cs : List (Fr p) := ch
  let nU := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let userIdx : List ℕ := vk.cs.phases.flatMap fun ph =>
    (List.range vk.cs.numChallenges).filter fun i =>
      (vk.cs.challengePhase[i]?.map (·.val)) == some ph.val
  let user := scatterIndexed vk.cs.numChallenges (0 : Fr p) (userIdx.zip (cs.take nU))
  let r := cs.drop nU
  let x3raw := r.getD 8 0
  { user, θ := r.getD 0 0, β := r.getD 1 0, γ := r.getD 2 0, trash := r.getD 3 0,
    y := r.getD 4 0, x := r.getD 5 0, x1 := r.getD 6 0, x2 := r.getD 7 0,
    x3 := if F.truncatedChallenges then truncate E.field.numBits x3raw else x3raw,
    x4 := r.getD 9 0 }

/-- The scheduled messages of a list of round bundles. -/
def flatBundles (mss : List (RefBundle p G₁)) : List (Msg (Fr p) G₁) := List.flatten mss

/-- The coefficient polynomials of a list of round bundles, as a function of the flat message
    index (out of range: `0`, as `Reps.poly`). -/
def polyEnv (ess : List (RefCoeffs p)) : ℕ → Polynomial (Fr p) :=
  fun i => (List.flatten ess).getD i 0

/-- The polynomial of flat message `j` in the list of coefficient bundles, inside the range of
    the message list (outside: `0`). -/
def flatPolyAt (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p)) (j : ℕ) :
    Polynomial (Fr p) :=
  if j < (flatBundles mss).length then (List.flatten ess).getD j 0 else 0

/-- **The straight-line extractor on protocol bundles.** Advice column `c` at row `i` is the
    polynomial at `advicePos C.cs c` in the flattened coefficient list, evaluated at `ω ^ i`
    (or `0` when the column has no commitment). This is `Core.extract` with `ρ.poly` read from
    the flattened bundles; it needs no `τ` or `N` because it reads the coefficients directly. -/
def refExtract (C : Circuit (Fr p)) (_s : Array (Fr p))
    (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p)) : Assignment (Fr p) where
  advice c i :=
    match advicePos C.cs c with
    | some j => (flatPolyAt mss ess j).eval (C.ω ^ i)
    | none => 0

/-- **A bundle is explained under `τ`**: the coefficient list has one polynomial per message;
    at a point message the polynomial has degree `< N` and commits to the point under `τ`; at a
    scalar message the polynomial is `0` (matching `Reps.poly`, which is `0` for scalars). -/
def ValidCoeffs (N : ℕ) (τ : Fr p) :
    RefBundle p G₁ → RefCoeffs p → Prop
  | [], [] => True
  | Msg.g1 Q :: ms, e :: es =>
      e.natDegree < N ∧ Q = commit (P := P) τ e ∧ ValidCoeffs N τ ms es
  | Msg.fr _ :: ms, e :: es => e = 0 ∧ ValidCoeffs N τ ms es
  | _, _ => False

/-- **The difference of two explanations**: the difference of the first coefficient polynomial in
    which they differ (out of range read as `0`), or `0` when they agree. -/
def coeffDiff (e e' : RefCoeffs p) : Polynomial (Fr p) :=
  if h : ∃ i, i < max e.length e'.length ∧ e.getD i 0 ≠ e'.getD i 0 then
    e.getD h.choose 0 - e'.getD h.choose 0
  else 0

/-- **The bytes absorbed by a protocol round**: round 0 absorbs the head (key digest, identity
    commitment, input length and public inputs) followed by the bundle's contract encoding;
    every later round absorbs only the bundle's contract encoding (empty for an extra squeeze of
    the same Reference round). -/
def refBlock (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁) :
    ℕ → Array (Fr p) → RefBundle p G₁ → Bytes
  | 0, s, m => Abstract.head E vk s ++ encodeContractProof E.g1 m
  | _ + 1, _, m => encodeContractProof E.g1 m

/-! ## The Reference `ChainProtocol` instance -/

/-- **The Reference instance of `ChainProtocol`** (chapter F §2.5, G1).
    * `S` is the public inputs; `M` is a round bundle (`List (Msg (Fr p) G₁)`); `X` is its
      coefficient list (`List (Fr p)[X]`); `W` is the extracted assignment.
    * `k` is `squeezeCount vk F` (the number of squeezes); `block` is `refBlock`; `init` is the
      32-byte key digest `frToInputBE vk.transcriptRepr`.
    * `accepts` is a setup-parametrized parameter `τ → S → List M → List F → Prop` (proposal
      C34): `Abs.Accepts` needs the secret `τ` and the key of `C` (`vk`, or a family `vkOf`), so
      acceptance and pairing read `τ`. W7.G2b fills it with the abstract game acceptance (e.g.
      `Abs.AcceptsZS` at the chain challenges) together with `core`.
    * `extract` is `refExtract` (`Core.extract` on the flattened bundles); `rel` is
      `Circuit.Satisfied` at the user challenges of `ch`; `bad` and `errPoly` read `L.badSet`
      and `L.errPoly` on the flattened prefix (`L` is the layer record, `Layers.ofLayers pend`
      after W7.G3); `valid` is `ValidCoeffs N τ` and `diff` is `coeffDiff`.
    * `block`/`init` are independent of `accepts`, `L`, `C`, `N`; the chain laws below hold for
      every choice of those parameters. -/
def refProtocol (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => []) :
    Game.ChainProtocol (Fr p) where
  S := Array (Fr p)
  M := RefBundle p G₁
  Shape := List WireSlot
  slots := fun m => m.map Msg.slot
  shape := shape
  X := RefCoeffs p
  W := Assignment (Fr p)
  k := squeezeCount vk F
  block := refBlock E vk
  init := frToInputBE vk.transcriptRepr
  accepts := accepts
  extract := refExtract C
  rel := fun s ch w => C.Satisfied (challengesOfList E F vk ch).user s w
  bad := fun j s mss ess ch =>
    L.badSet E C F vk N s j (flatBundles mss) (polyEnv ess) ch
  errPoly := fun s mss ess ch =>
    L.errPoly E C F vk s N (flatBundles mss) (polyEnv ess)
      (challengesOfList E F vk ch)
  valid := fun τ m e => ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e
  diff := fun _ e e' => coeffDiff e e'

@[simp] theorem refProtocol_block (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => [])
    (j : ℕ) (s : Array (Fr p)) (m : RefBundle p G₁) :
    (refProtocol E F vk C N L accepts shape).block j s m = refBlock E vk j s m := rfl

@[simp] theorem refProtocol_init (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => []) :
    (refProtocol E F vk C N L accepts shape).init = frToInputBE vk.transcriptRepr := rfl

/-! ## Two local byte facts (head injectivity without importing the code layer) -/

/-- Two concatenations split at equal-length prefixes (local copy of `bytes_append_inj`, to keep
    this file independent of the still-moving `Code/`/`Abstract/Refinement` imports). -/
theorem ref_bytes_append_inj {a b a' b' : Bytes} (h : a ++ b = a' ++ b')
    (hs : a.size = a'.size) : a = a' ∧ b = b' := by
  have hl := congrArg Generator.bytesToNats h
  rw [bytesToNats_append, bytesToNats_append] at hl
  obtain ⟨h1, h2⟩ := List.append_inj hl
    (by rw [bytesToNats_length, bytesToNats_length, hs])
  exact ⟨bytesToNats_inj h1, bytesToNats_inj h2⟩

/-- Two concatenations split at equal-length suffixes (local copy of
    `bytes_append_inj_right`). -/
theorem ref_bytes_append_inj_right {a b a' b' : Bytes} (h : a ++ b = a' ++ b')
    (hs : b.size = b'.size) : a = a' ∧ b = b' := by
  have hl := congrArg Generator.bytesToNats h
  rw [bytesToNats_append, bytesToNats_append] at hl
  obtain ⟨h1, h2⟩ := List.append_inj' hl
    (by rw [bytesToNats_length, bytesToNats_length, hs])
  exact ⟨bytesToNats_inj h1, bytesToNats_inj h2⟩

/-- The encoding of `n` scalars has `32 n` bytes. -/
theorem ref_encode_fr_size (E : VerifierEnv p G₁ G₂ Gₜ) (l : List (Fr p)) :
    (encodeContractProof E.g1 (l.map Msg.fr)).size = 32 * l.length := by
  rw [encodeContractProof_size']
  simp [msgContractBytes, frToInputBE, natToBytesBE_size, Function.comp_def, List.map_const',
    List.sum_replicate, Nat.mul_comm]

/-- Scalar encodings of equal size determine the public inputs. -/
theorem ref_encode_fr_inj (E : VerifierEnv p G₁ G₂ Gₜ)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256)
    (inst inst' : Array (Fr p))
    (h : inst.toList.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty =
      inst'.toList.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty) :
    inst = inst' := by
  rw [foldl_frToInputBE E, foldl_frToInputBE E] at h
  have hn : inst.toList.length = inst'.toList.length := by
    have := congrArg ByteArray.size h
    rw [ref_encode_fr_size, ref_encode_fr_size] at this
    omega
  have hl := encodeContractProof_inj E.g1 hc hp _ _
    (by simp [List.map_map, Function.comp_def, Msg.slot, List.map_const', hn])
    (congrArg Generator.bytesToNats h)
  exact Array.toList_inj.1 (List.map_injective_iff.2 (fun a b h => Msg.fr.inj h) hl)

/-- The head determines the public inputs, whatever their numbers. -/
theorem ref_head_inj (E : VerifierEnv p G₁ G₂ Gₜ)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256)
    (vk : VerifyingKey (Fr p) G₁) (inst inst' : Array (Fr p))
    (h : Abstract.head E vk inst = Abstract.head E vk inst') : inst = inst' := by
  simp only [Abstract.head, ByteArray.append_assoc] at h
  have h' := bytes_cancel_left (bytes_cancel_left h)
  obtain ⟨-, h2⟩ := ref_bytes_append_inj h' (by simp [frToInputBE, natToBytesBE_size])
  exact ref_encode_fr_inj E hc hp inst inst' h2

/-! ## The chain laws proved here (G2, G3) -/

/-- **`init_size`** (G3, first half): the initial string is the 32-byte key digest
    `frToInputBE vk.transcriptRepr`. -/
theorem init_size (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => []) :
    (refProtocol E F vk C N L accepts shape).init.size = 32 := by
  -- `frToInputBE x = natToBytesBE x.val 32`, whose size is 32.
  show (frToInputBE vk.transcriptRepr).size = 32
  rw [frToInputBE, natToBytesBE_size]

/-- **`init_prefix`** (G3, second half): every round-0 block is the key digest `init` followed
    by the rest of the head and the bundle's encoding. -/
theorem init_prefix (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot := fun _ => [])
    (s : Array (Fr p)) (m : RefBundle p G₁) :
    ∃ rest, (refProtocol E F vk C N L accepts shape).block 0 s m =
      (refProtocol E F vk C N L accepts shape).init ++ rest := by
  refine ⟨E.g1.toEip (1 : G₁) ++ frToInputBE (s.size : Fr p) ++
    s.toList.foldl (fun acc v => acc ++ frToInputBE v) ByteArray.empty ++
    encodeContractProof E.g1 m, ?_⟩
  -- `head` starts with the key digest; reassociate the append.
  simp only [refProtocol_block, refProtocol_init, refBlock, Abstract.head,
    ByteArray.append_assoc]

/-- **The slot shape of a round bundle** (proposed missing hypothesis of
    `ChainProtocol.Laws.block_inj`): the bundle's slots equal a fixed round shape. Without it
    the encodings of a point (128 bytes) and four scalars (4 × 32 bytes) can agree. -/
def OnSchedule (shape : ℕ → List WireSlot) (j : ℕ) (m : RefBundle p G₁) : Prop :=
  m.map Msg.slot = shape j

/-- **`block_inj` on schedule** (G2): two blocks equal at round `j` determine the message bundle
    when the two bundles have the same slot shape; at round 0 they also determine the statement.
    * Proof: round 0 is `head ++ encode`, split at the equal encoding sizes
      (`encodeContractProof_size`), invert `head` (`head_inj`) and the bundle encoding
      (`encodeContractProof_inj`); later rounds are the bundle encoding alone.
    * Does not say: anything off the slot shape; `not_block_inj_off_schedule` refutes the
      unconditional form. -/
theorem block_inj (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (shape : ℕ → List WireSlot)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) (hp : p ≤ 2 ^ 256) :
    ∀ (j : ℕ) (s s' : Array (Fr p)) (m m' : RefBundle p G₁),
      (refProtocol E F vk C N L accepts shape).slots m =
        (refProtocol E F vk C N L accepts shape).slots m' →
      (refProtocol E F vk C N L accepts shape).block j s m =
        (refProtocol E F vk C N L accepts shape).block j s' m' →
      m = m' ∧ (j = 0 → s = s') := by
  intro j s s' m m' hs h
  change m.map Msg.slot = m'.map Msg.slot at hs
  have hsz : (encodeContractProof E.g1 m).size = (encodeContractProof E.g1 m').size := by
    rw [encodeContractProof_size E.g1 hc m, encodeContractProof_size E.g1 hc m', hs]
  cases j with
  | zero =>
      -- Split `head s ++ enc m = head s' ++ enc m'` at the equal encodings.
      have h0 : Abstract.head E vk s ++ encodeContractProof E.g1 m =
          Abstract.head E vk s' ++ encodeContractProof E.g1 m' := h
      obtain ⟨hhead, henc⟩ := ref_bytes_append_inj_right h0 hsz
      have hm : m = m' :=
        encodeContractProof_inj E.g1 hc hp m m' hs (congrArg Generator.bytesToNats henc)
      have hss : s = s' := ref_head_inj E hc hp vk s s' hhead
      exact ⟨hm, fun _ => hss⟩
  | succ j =>
      -- `enc m = enc m'`; the bundle encoding is injective on one slot shape.
      have h0 : encodeContractProof E.g1 m = encodeContractProof E.g1 m' := h
      have hm : m = m' :=
        encodeContractProof_inj E.g1 hc hp m m' hs (congrArg Generator.bytesToNats h0)
      exact ⟨hm, fun hcontra => absurd hcontra (Nat.succ_ne_zero j)⟩

/-! ## The shape hypothesis is necessary (counterexample off the schedule) -/

/-- **The identity point and four zero scalars have the same contract bytes**: `toEip 1` is the
    128-byte EIP-2537 encoding of infinity (`G1CodecLaws.toEip_one`) and a zero scalar is 32
    zero bytes (`frToInputBE 0`). -/
theorem encode_one_eq_four_zeros (E : VerifierEnv p G₁ G₂ Gₜ)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) :
    encodeContractProof E.g1 ([Msg.g1 (1 : G₁)] : List (Msg (Fr p) G₁)) =
      encodeContractProof E.g1
        ([Msg.fr (0 : Fr p), Msg.fr (0 : Fr p),
          Msg.fr (0 : Fr p), Msg.fr (0 : Fr p)] : List (Msg (Fr p) G₁)) := by
  -- Both sides are `natToBytesBE 0 128`; split the zero emission at 64 and 32 bytes and
  -- reassociate the byte append.
  have hzero : frToInputBE (0 : Fr p) = natToBytesBE 0 32 := by
    simp [frToInputBE]
  have h128 : natToBytesBE 0 128 =
      natToBytesBE 0 32 ++ (natToBytesBE 0 32 ++
        (natToBytesBE 0 32 ++ natToBytesBE 0 32)) := by
    rw [show (128 : ℕ) = 64 + 64 by decide, Assumptions.natToBytesBE_zero_add,
      show (64 : ℕ) = 32 + 32 by decide, Assumptions.natToBytesBE_zero_add]
    simp only [ByteArray.append_assoc]
  have hnil : encodeContractProof E.g1 ([] : List (Msg (Fr p) G₁)) = ByteArray.empty := rfl
  simp only [encodeContractProof_cons, hnil, msgContractBytes, hc.toEip_one, hzero,
    ByteArray.append_empty]
  rw [h128]

/-- **The unconditional `Laws.block_inj` is false for the natural Reference encoding**:
    without a slot-shape hypothesis, a single identity point and four zero scalars are distinct
    bundles with the same block encoding. `refProtocol` is not changed; `block_inj` above takes
    `m.map Msg.slot = m'.map Msg.slot`, and `OnSchedule` is the proposed shape predicate. -/
theorem not_block_inj_off_schedule (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (L : Layers p G₁ G₂ Gₜ)
    (accepts : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop)
    (hc : Midfall.Assumptions.G1CodecLaws E.g1) :
    ¬ (∀ (j : ℕ) (s s' : Array (Fr p)) (m m' : RefBundle p G₁),
      (refProtocol E F vk C N L accepts).block j s m =
        (refProtocol E F vk C N L accepts).block j s' m' →
      m = m' ∧ (j = 0 → s = s')) := by
  intro hall
  let m : RefBundle p G₁ := [Msg.g1 (1 : G₁)]
  let m' : RefBundle p G₁ :=
    [Msg.fr (0 : Fr p), Msg.fr (0 : Fr p), Msg.fr (0 : Fr p), Msg.fr (0 : Fr p)]
  -- The two bundles have different lengths (1 and 4).
  have hb : (refProtocol E F vk C N L accepts).block 1 #[] m =
      (refProtocol E F vk C N L accepts).block 1 #[] m' := by
    show encodeContractProof E.g1 m = encodeContractProof E.g1 m'
    exact encode_one_eq_four_zeros E hc
  have hne : m ≠ m' := by
    intro heq
    have hlen := congrArg List.length heq
    simp [m, m'] at hlen
  exact hne (hall 1 #[] #[] m m' hb).1

/-! ## The digest fibre bound (G7) -/

/-- The field reduction used by the experiment for the Reference chain (`frOfDigest`). -/
def refToF : H256 → Fr p := fun h => frOfDigest h

/-- **Digest fibre bound (G7)**: every field element has at most `digestMult p` digests, from
    `Core/Sampler.lean` (`card_frOfDigest_fibre_le`). This is the `hf` hypothesis of
    `card_badHit_le` and `ks_bound`. -/
theorem digest_fibre_bound (c : Fr p) :
    AtMost {h : H256 | refToF h = c} (digestMult p) :=
  card_frOfDigest_fibre_le c

/-! ## What remains (W7.G2b)

The full record `refLaws : (refProtocol …).Laws d D` still needs the five soundness fields of
`ChainProtocol.Laws`, none of which depends on the chain laws above:

* `core`: `abs_sound` (W7.S6) at the abstract verifier of `accepts`, for arbitrary challenges;
* `pairing`, `errDeg`: layer E's residual and degree lemmas through `L.errPoly`;
* `diff_root`: `commit_eq_iff` (E `Opening/Pairing.lean`) applied to `ValidCoeffs`/`coeffDiff`;
* `bad_count`: `Statements.BadSetsSmall` (W7.S1) instantiated at `L.badSet`;
* `refLaws`: assembly of the three chain laws above with these five fields, plus the chosen
  `d`/`D`/`accepts`/`L`.

The `accepts` parameter and the `Layers.rounds C`/`squeezeCount vk F` alignment are the two
choices W7.G2b/W7.G3 must make when they instantiate `refProtocol`; the chain laws here are
independent of both.
-/

end Midfall.Security.Assembly

end
