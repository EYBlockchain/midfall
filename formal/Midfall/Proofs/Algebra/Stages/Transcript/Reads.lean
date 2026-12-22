import Midfall.Proofs.Algebra.Stages.Transcript.Calls
import Midfall.Proofs.Algebra.Stages.Transcript.Encoding

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Reads: the messages taken, and the next cut

## Purpose
A step of the typed walk takes the next messages and absorbs their bytes; the code copies words
from the calldata to the buffer and moves its two cursors. This file says once why the second is the
first. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `Took g1 ms s s'`: **the typed walk went from `s` to `s'` by reading the messages `ms`**.
* `nextCptr g1 tp s`: the calldata position of the next message.
* `StaysBound V V'`: every variable is still bound.

## Main statements
* `pointT_took`, `scalarT_took`, `timesT_took`: what a typed read takes.
* `points_at`, `scalars_at`: point or scalar `k` of a stretch of bytes.
* `AtWalk.took`: the bytes at the cursor are those of the messages taken.
* `AtWalk.next`: **the next cut**, when the words of these messages were copied to the buffer.
* `AtWalk.cons`: a new variable does not change a cut.

## Proof strategy
`AtWalk.took` cuts the unread bytes behind the messages taken. `AtWalk.next`: the words copied are
these bytes (`wordsBytes_wordFrom`), and the typed walk absorbed the same bytes.

## Assumptions
None.

## Not covered
The code: `Transcript/Steps.lean`.

## References
`Midfall/Proofs/Algebra/Stages/TranscriptRel.lean` (`AtWalk`); docs/STAGES.md §3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-! ### What the typed walk takes -/

/-- **The typed walk went from `s` to `s'` by reading the messages `ms`**: they were the next ones,
    and exactly their bytes were absorbed. -/
structure Took (g1 : G1Codec G) (ms : List (Msg (Fr r) G)) (s s' : Sponge (Fr r) G) : Prop where
  /-- The messages taken were the next ones. -/
  rest : s.rest = ms ++ s'.rest
  /-- Their bytes were absorbed. -/
  state : s'.state = s.state ++ encodeContractProof g1 ms

omit [Group G] in
/-- Two reads in a row. Used by `timesT_took`. -/
theorem Took.append {ms ms' : List (Msg (Fr r) G)} {s s' s'' : Sponge (Fr r) G}
    (h : Took g1 ms s s') (h' : Took g1 ms' s' s'') : Took g1 (ms ++ ms') s s'' :=
  ⟨by rw [h.rest, h'.rest, List.append_assoc],
    by rw [h'.state, h.state, encodeContractProof_append, ByteArray.append_assoc]⟩

omit [Group G] in
/-- One message is encoded as its bytes. -/
theorem encode_one (m : Msg (Fr r) G) : encodeContractProof g1 [m] = msgContractBytes g1 m := by
  rw [encodeContractProof_cons]
  exact ByteArray.append_empty

omit [Group G] in
/-- `pointT` takes one point. -/
theorem pointT_took {s s' : Sponge (Fr r) G} {P : G} (h : (pointT g1).run s = some (P, s')) :
    Took g1 [.g1 P] s s' := by
  simp only [StateT.run, pointT] at h
  split at h
  · rename_i Q ms hs
    cases h
    exact ⟨hs, by rw [encode_one]; rfl⟩
  · cases h

omit [Group G] in
/-- `scalarT` takes one scalar. -/
theorem scalarT_took {s s' : Sponge (Fr r) G} {a : Fr r}
    (h : (scalarT : SpongeM (Fr r) G (Fr r)).run s = some (a, s')) : Took g1 [.fr a] s s' := by
  simp only [StateT.run, scalarT] at h
  split at h
  · rename_i Q ms hs
    cases h
    exact ⟨hs, by rw [encode_one]; rfl⟩
  · cases h

omit [Group G] in
/-- `n` equal steps that take one message each take `n` messages. -/
theorem timesT_took {A : Type} {m : SpongeM (Fr r) G A} {msg : A → Msg (Fr r) G}
    (hm : ∀ s s' a, m.run s = some (a, s') → Took g1 [msg a] s s') :
    ∀ (n : ℕ) {s s' : Sponge (Fr r) G} {l : List A}, (timesT m n).run s = some (l, s') →
      l.length = n ∧ Took g1 (l.map msg) s s'
  | 0, s, s', l, h => by
      cases h
      exact ⟨rfl, rfl, (ByteArray.append_empty).symm⟩
  | n + 1, s, s', l, h => by
      obtain ⟨⟨a, s₁⟩, h1, h⟩ := Option.bind_eq_some_iff.mp h
      dsimp only at h
      obtain ⟨⟨as, s₂⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      obtain ⟨hl, ht⟩ := timesT_took hm n h2
      exact ⟨congrArg (· + 1) hl, (hm _ _ _ h1).append ht⟩

/-! ### The bytes of the messages taken -/

/-- `n` points take `128 n` bytes. -/
theorem size_points (hc : G1CodecLaws g1) (l : List G) :
    (encodeContractProof g1 (l.map (Msg.g1 (Fr := Fr r)))).size = 32 * (4 * l.length) := by
  rw [encodeContractProof_size']
  induction l with
  | nil => rfl
  | cons P l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
      show (msgContractBytes g1 (Msg.g1 (Fr := Fr r) P)).size = 128 from hc.eipWidth P]
    omega

omit [Group G] in
/-- `n` scalars take `32 n` bytes. -/
theorem size_scalars (l : List (Fr r)) :
    (encodeContractProof g1 (l.map (Msg.fr (G₁ := G)))).size = 32 * l.length := by
  rw [encodeContractProof_size']
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, ih, List.length_cons,
      show (msgContractBytes g1 (Msg.fr (G₁ := G) a)).size = 32 from natToBytesBE_size _ _]
    omega

/-- **Point `k` of a stretch of points** has its 128 bytes at byte `128 k` of it. -/
theorem points_at (hc : G1CodecLaws g1) {cd : List UInt8} (l : List G) : ∀ (p : ℕ),
    (cd.drop p).take (32 * (4 * l.length)) =
      (encodeContractProof g1 (l.map (Msg.g1 (Fr := Fr r)))).data.toList →
    ∀ k < l.length, (cd.drop (p + 128 * k)).take 128 = (g1.toEip (l.getD k 1)).data.toList := by
  induction l with
  | nil => intro p _ k hk; simp at hk
  | cons P l ih =>
    intro p h k hk
    have hP : (g1.toEip P).data.toList.length = 128 := (toList_length _).trans (hc.eipWidth P)
    rw [List.length_cons, show 32 * (4 * (l.length + 1)) = 128 + 32 * (4 * l.length) by omega,
      List.take_add, List.map_cons, encodeContractProof_cons, append_toList,
      show msgContractBytes g1 (Msg.g1 (Fr := Fr r) P) = g1.toEip P from rfl] at h
    have hl : ((cd.drop p).take 128).length = (g1.toEip P).data.toList.length := by
      have := congrArg List.length h
      simp only [List.length_append, toList_length, size_points hc, List.length_take,
        List.length_drop] at this
      rw [toList_length] at hP
      simp only [List.length_take, List.length_drop, toList_length]
      omega
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    cases k with
    | zero => exact h1
    | succ k =>
      rw [List.drop_drop] at h2
      have := ih (p + 128) h2 k (by simpa using hk)
      rw [show p + 128 * (k + 1) = p + 128 + 128 * k by omega, this]
      rfl

omit [Group G] in
/-- **Scalar `k` of a stretch of scalars** is word `k` of it. -/
theorem scalars_at {cd : List UInt8} (l : List (Fr r)) : ∀ (p : ℕ),
    (cd.drop p).take (32 * l.length) =
      (encodeContractProof g1 (l.map (Msg.fr (G₁ := G)))).data.toList →
    ∀ k < l.length, wordFrom cd (p + 32 * k) = wd (l.getD k 0) := by
  induction l with
  | nil => intro p _ k hk; simp at hk
  | cons a l ih =>
    intro p h k hk
    have hP : (frToInputBE a).data.toList.length = 32 :=
      (toList_length _).trans (natToBytesBE_size _ _)
    rw [List.length_cons, show 32 * (l.length + 1) = 32 + 32 * l.length by omega,
      List.take_add, List.map_cons, encodeContractProof_cons, append_toList,
      show msgContractBytes g1 (Msg.fr (G₁ := G) a) = frToInputBE a from rfl] at h
    have hl : ((cd.drop p).take 32).length = (frToInputBE a).data.toList.length := by
      have := congrArg List.length h
      simp only [List.length_append, toList_length, size_scalars, List.length_take,
        List.length_drop] at this
      rw [toList_length] at hP
      simp only [List.length_take, List.length_drop, toList_length]
      omega
    obtain ⟨h1, h2⟩ := List.append_inj h hl
    cases k with
    | zero => exact wordFrom_of_take (h1.trans (wordBytes_wd a).symm)
    | succ k =>
      rw [List.drop_drop] at h2
      have := ih (p + 32) h2 k (by simpa using hk)
      rw [show p + 32 * (k + 1) = p + 32 + 32 * k by omega, this]
      rfl

/-! ### From cut to cut -/

/-- The calldata position of the next message. -/
def nextCptr (g1 : G1Codec G) (tp : TranscriptPlan) (s : Sponge (Fr r) G) : ℕ :=
  tp.numInstanceCptr - (encodeContractProof g1 s.rest).size

omit [Group G] in
/-- **What is at the cursor.** If the typed walk takes the messages `ms` at a cut, the bytes from
    the cursor on are theirs, the position behind them is that of the next message, it is not after
    the number of public inputs; and what is unread afterwards is there. -/
theorem AtWalk.took {s s' : Sponge (Fr r) G} {w : ℕ} {V : Vars} {σ : Store}
    {ms : List (Msg (Fr r) G)} (h : AtWalk g1 env tp s w V σ) (ht : Took g1 ms s s') :
    (env.calldata.drop (nextCptr g1 tp s)).take (encodeContractProof g1 ms).size =
        (encodeContractProof g1 ms).data.toList ∧
      nextCptr g1 tp s' = nextCptr g1 tp s + (encodeContractProof g1 ms).size ∧
      nextCptr g1 tp s' ≤ tp.numInstanceCptr ∧
      (encodeContractProof g1 s'.rest).size ≤ tp.numInstanceCptr ∧
      (env.calldata.drop (nextCptr g1 tp s')).take (encodeContractProof g1 s'.rest).size =
        (encodeContractProof g1 s'.rest).data.toList := by
  have hf := h.fits
  have hu := h.unread
  change (env.calldata.drop (nextCptr g1 tp s)).take _ = _ at hu
  have hsz : (encodeContractProof g1 s.rest).size =
      (encodeContractProof g1 ms).size + (encodeContractProof g1 s'.rest).size := by
    rw [ht.rest, encodeContractProof_append, ByteArray.size_append]
  have hlen := congrArg List.length hu
  rw [List.length_take, List.length_drop, toList_length] at hlen
  rw [hsz, List.take_add, ht.rest, encodeContractProof_append, append_toList] at hu
  have hp : nextCptr g1 tp s' = nextCptr g1 tp s + (encodeContractProof g1 ms).size := by
    unfold nextCptr; omega
  obtain ⟨h1, h2⟩ := List.append_inj hu (by
    rw [List.length_take, List.length_drop, toList_length]; omega)
  refine ⟨h1, hp, Nat.sub_le _ _, by omega, ?_⟩
  rw [hp, ← List.drop_drop]; exact h2

/-- **Every variable stays bound.** The steps set variables, and declare none. The walk variables
    need no more: their values are addresses, which the meaning does not use. -/
def StaysBound (V V' : Vars) : Prop := ∀ x, (look V x).isSome → (look V' x).isSome

/-- Setting a variable keeps every variable bound. -/
theorem StaysBound.vset (V : Vars) (x : String) (v : U256) : StaysBound V (vset V x v) := by
  intro y h
  obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
  by_cases hxy : x = y
  · subst hxy
    rw [look_vset_same V x v (mem_of_look hw)]; rfl
  · rw [look_vset_ne V x y v hxy]; exact h

/-- Two steps in a row keep the variables bound. -/
theorem StaysBound.trans {V V' V'' : Vars} (h : StaysBound V V') (h' : StaysBound V' V'') :
    StaysBound V V'' :=
  fun x hx => h' x (h x hx)

omit [Group G] in
/-- **The next cut.** At a cut with `w` words, let the typed walk take messages of `m` words. If the
    code has copied these words from the calldata behind the first `w` words of the buffer, which
    are kept, and has moved both cursors, it is at the cut behind the messages. -/
theorem AtWalk.next {s s' : Sponge (Fr r) G} {w m : ℕ} {V V' : Vars} {σ σ' : Store}
    {ms : List (Msg (Fr r) G)} (h : AtWalk g1 env tp s w V σ) (ht : Took g1 ms s s')
    (hm : (encodeContractProof g1 ms).size = 32 * m) (hV : Flags V')
    (hb : look V' "buf_len" = some (BitVec.ofNat 256 (tp.transcriptMptr + 32 * (w + m))))
    (hp : look V' "proof_cptr" = some (BitVec.ofNat 256 (nextCptr g1 tp s + 32 * m)))
    (h1 : ∀ j < w, σ' (.mem "tr" j) = σ (.mem "tr" j))
    (h2 : ∀ j < m, σ' (.mem "tr" (w + j)) =
      wordFrom env.calldata (nextCptr g1 tp s + 32 * j)) :
    AtWalk g1 env tp s' (w + m) V' σ' := by
  obtain ⟨t1, t2, -, t4, t5⟩ := h.took ht
  rw [hm] at t1 t2
  refine ⟨⟨hV, hb, ?_⟩, t4, by rw [hp, ← t2]; rfl, t5⟩
  rw [wordsBytes_add, wordsBytes_congr h1, h.state, wordsBytes_congr h2, ht.state, append_toList,
    ← t1]
  congr 1
  rcases Nat.eq_zero_or_pos m with rfl | h0
  · simp [wordsBytes]
  · refine wordsBytes_wordFrom _ _ _ ?_
    have := congrArg List.length t1
    rw [List.length_take, List.length_drop, toList_length, hm] at this
    omega

omit [Group G] in
/-- A new variable, no cursor and no flag, does not change a cut. -/
theorem AtWalk.cons {s : Sponge (Fr r) G} {w : ℕ} {V : Vars} {σ : Store} {x : String} (v : U256)
    (h : AtWalk g1 env tp s w V σ) (hx : x ∉ ["buf_len", "proof_cptr", "success", "r"]) :
    AtWalk g1 env tp s w ((x, v) :: V) σ := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  refine ⟨⟨⟨?_, ?_⟩, ?_, h.state⟩, h.fits, ?_, h.unread⟩
  · rw [look_cons, ite_eq_right hx.2.2.1]; exact h.flags.1
  · rw [look_cons, ite_eq_right hx.2.2.2]; exact h.flags.2
  · rw [look_cons, ite_eq_right hx.1]; exact h.buf
  · rw [look_cons, ite_eq_right hx.2.1]; exact h.cursor

end Midfall.Proofs.Algebra.Stages
