import Midfall.Proofs.Algebra.Stages.Garbage.Success
import Midfall.Proofs.Algebra.Stages.Transcript.Steps

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.Parse: what a part of the transcript has read, if it goes on

## Purpose
The transcript of an arbitrary calldata may stop anywhere. If it goes on, each part has read its
bytes: it copied the points to their place in memory, and its scalars are below `r`. This file
states that for one part and proves it for each kind of part. Layer: algebra (SPEC §10), part 1,
group W0 of docs/STAGES.md.

## Main definitions
* `Cut X V o`: between two parts, `proof_cptr` is `o`, and `r`, `buf_len` and the walks `X` are
  bound.
* `Parses X cs n P K`: **every run of `cs` that goes on has read `n` bytes, left `P`, and kept the
  words `K` of `data`.**
* `CdCopied env i o m`: `m` words of `data` from `i` on are the words of the calldata from `o` on.

## Main statements
* `Parses.append`, `.nil`, `.mono`, `.declare`, `.block`, `.map`: parts in sequence, in a scope,
  behind the declaration of a walk.
* `parses_g1Loop`, `parses_g1Read`, `parses_frLoop`, `parses_squeeze`, `parses_store`: each kind of
  part.

## Proof strategy
The loops have an exact meaning on words (`g1Loop_sem`, `frLoop_sem`, `squeezeAt_sem`): the normal
end with a known result if every check passes, else a rejection. A run that goes on is in the first
case. The kept words of the later part give that what the earlier part copied is still there.

## Assumptions
The helper functions of the main block (`TranscriptHelpers`).

## Not covered
The recursive parts: `ParseParts.lean`. The whole section: `TranscriptWords.lean`.

## References
`Transcript/Calls.lean`; template `templates/partials/verifier/TranscriptProofParser.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Ir Midfall.Proofs.Algebra

/-! ### The cut and the statement -/

/-- **Between two parts of the transcript**: `r` has its value, `buf_len` and the walks `X` are
    bound, and `proof_cptr` is the byte `o`. Nothing is said about the bytes read. -/
structure Cut (X : List String) (V : Vars) (o : ℕ) : Prop where
  /-- The modulus. -/
  r : look V "r" = some rW
  /-- The end of the buffer. -/
  buf : (look V "buf_len").isSome
  /-- The position in the proof. -/
  cursor : look V "proof_cptr" = some (BitVec.ofNat 256 o)
  /-- The walks. -/
  walks : ∀ x ∈ X, (look V x).isSome

/-- A cut depends on the values of its names only. -/
theorem Cut.of_look {X : List String} {V W : Vars} {o : ℕ} (h : Cut X V o)
    (e : ∀ x, x ∈ ["r", "buf_len", "proof_cptr"] ∨ x ∈ X → look W x = look V x) : Cut X W o :=
  ⟨(e _ (by simp)).trans h.r, by rw [e _ (by simp)]; exact h.buf,
    (e _ (by simp)).trans h.cursor, fun x hx => by rw [e _ (.inr hx)]; exact h.walks x hx⟩

/-- **What a part of the transcript did, if it goes on.**

    In words: from every cut whose next `n` bytes have addresses below `2^256`, if the code `cs`
    ends normally, then it ends at a cut `n` bytes further, with `P o` true of the store, where `o`
    is the byte where it started; and the words `K` of `data` have not changed. Nothing is said when
    the code rejects. -/
def Parses (C : Ctx) (env : ExecEnv) (ω : Oracle) (X : List String) (cs : List ACode) (n : ℕ)
    (P : ℕ → Store → Prop) (K : ℕ → Prop) : Prop :=
  ∀ V σ V' σ' o, Cut X V o → o + n < 2 ^ 256 → semL C env ω cs V σ = .next V' σ' →
    Cut X V' (o + n) ∧ P o σ' ∧ ∀ q, K q → σ' (.mem "data" q) = σ (.mem "data" q)

/-- **Words copied from the calldata**: `m` words of `data` from word `i` on are those of the
    calldata from byte `o` on. -/
def CdCopied (env : ExecEnv) (i o m : ℕ) (σ : Store) : Prop :=
  ∀ j < m, σ (.mem "data" (i + j)) = wordFrom env.calldata (o + 32 * j)

/-- CdCopied words stay when their slots stay. -/
theorem CdCopied.keep {env : ExecEnv} {i o m : ℕ} {σ σ' : Store} (h : CdCopied env i o m σ)
    (hk : ∀ j < m, σ' (.mem "data" (i + j)) = σ (.mem "data" (i + j))) : CdCopied env i o m σ' :=
  fun j hj => (hk j hj).trans (h j hj)

/-- Two stretches in a row are one. -/
theorem CdCopied.append {env : ExecEnv} {i o m m' : ℕ} {σ : Store} (h : CdCopied env i o m σ)
    (h' : CdCopied env (i + m) (o + 32 * m) m' σ) : CdCopied env i o (m + m') σ := by
  intro j hj
  by_cases hm : j < m
  · exact h j hm
  · have := h' (j - m) (by omega)
    rwa [show i + m + (j - m) = i + j by omega,
      show o + 32 * m + 32 * (j - m) = o + 32 * j by omega] at this

/-! ### Parts in sequence -/

section Compose
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {X : List String} {a b : List ACode} {n m : ℕ}
  {P Q : ℕ → Store → Prop} {K L : ℕ → Prop}

/-- No code. -/
theorem Parses.nil : Parses C env ω X [] 0 (fun _ _ => True) fun _ => True := by
  intro V σ V' σ' o hc _ h
  simp only [semL, Res.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hc, trivial, fun _ _ => rfl⟩

/-- A weaker statement. -/
theorem Parses.mono (h : Parses C env ω X a n P K) (hn : n = m) (hP : ∀ o σ, P o σ → Q o σ)
    (hK : ∀ q, L q → K q) : Parses C env ω X a m Q L := by
  subst hn
  intro V σ V' σ' o hc hb hr
  obtain ⟨h1, h2, h3⟩ := h V σ V' σ' o hc hb hr
  exact ⟨h1, hP _ _ h2, fun q hq => h3 q (hK q hq)⟩

/-- **Two parts in a row**, when the second keeps what the first left. -/
theorem Parses.append (h : Parses C env ω X a n P K) (h' : Parses C env ω X b m Q L)
    (hs : ∀ o σ σ', (∀ q, L q → σ' (.mem "data" q) = σ (.mem "data" q)) → P o σ → P o σ') :
    Parses C env ω X (a ++ b) (n + m) (fun o σ => P o σ ∧ Q (o + n) σ) fun q => K q ∧ L q := by
  intro V σ V' σ' o hc hb hr
  obtain ⟨V₁, σ₁, h₁, h₂⟩ := next_split hr
  obtain ⟨c1, p1, k1⟩ := h _ _ _ _ o hc (by omega) h₁
  obtain ⟨c2, p2, k2⟩ := h' _ _ _ _ (o + n) c1 (by omega) h₂
  rw [Nat.add_assoc] at c2
  exact ⟨c2, ⟨hs _ _ _ k2 p1, p2⟩, fun q hq => (k2 q hq.2).trans (k1 q hq.1)⟩

/-- The walks of a cut may be listed in another order. -/
theorem Parses.walks {Y : List String} (h : Parses C env ω X a n P K) (hX : ∀ x, x ∈ X ↔ x ∈ Y) :
    Parses C env ω Y a n P K := by
  have e : ∀ V o, Cut X V o ↔ Cut Y V o := fun V o =>
    ⟨fun c => ⟨c.r, c.buf, c.cursor, fun x hx => c.walks x ((hX x).2 hx)⟩,
      fun c => ⟨c.r, c.buf, c.cursor, fun x hx => c.walks x ((hX x).1 hx)⟩⟩
  intro V σ V' σ' o hc hb hr
  rw [← e] at hc ⊢
  exact h V σ V' σ' o hc hb hr

/-- **A walk is declared** in front of the part that uses it. -/
theorem Parses.declare {x : String} {e : AExpr} (h : Parses C env ω (x :: X) a n P K)
    (hx : x ∉ ["r", "buf_len", "proof_cptr"]) : Parses C env ω X (.letE x e :: a) n P K := by
  intro V σ V' σ' o hc hb hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  have hl : ∀ y, y ≠ x → look ((x, e.eval env V σ) :: V) y = look V y := fun y hy => by
    rw [look_cons, ite_eq_right (Ne.symm hy)]
  obtain ⟨h1, h2, h3⟩ := h ((x, e.eval env V σ) :: V) σ V' σ' o
    ⟨(hl _ (Ne.symm hx.1)).trans hc.r, by rw [hl _ (Ne.symm hx.2.1)]; exact hc.buf,
      (hl _ (Ne.symm hx.2.2)).trans hc.cursor, fun y hy => by
        by_cases hxy : y = x
        · rw [hxy, look_cons, ite_eq_left rfl]; rfl
        · rw [hl y hxy]
          exact hc.walks y ((List.mem_cons.1 hy).resolve_left hxy)⟩ hb hr
  exact ⟨⟨h1.r, h1.buf, h1.cursor, fun y hy => h1.walks y (List.mem_cons_of_mem _ hy)⟩, h2, h3⟩

/-- **A part in a scope of its own**, when no name of the cut is declared in it. -/
theorem Parses.block (h : Parses C env ω X a n P K)
    (hd : ∀ x, x ∈ ["r", "buf_len", "proof_cptr"] ∨ x ∈ X → x ∉ declsL a) :
    Parses C env ω X [.block a] n P K := by
  intro V σ V' σ' o hc hb hr
  obtain ⟨W, h1, h2⟩ := block_next hr
  obtain ⟨c, p, k⟩ := h V σ W σ' o hc hb h1
  exact ⟨c.of_look fun x hx => h2 x (hd x hx), p, k⟩

/-- **Statements that read nothing**, one for each element of a list. -/
theorem Parses.map {α : Type} {f : α → PCode} : ∀ (l : List α),
    (∀ x ∈ l, Parses C env ω X [(f x).toACode] 0 (fun _ _ => True) K) →
    Parses C env ω X (toACodeL (l.map f)) 0 (fun _ _ => True) K
  | [], _ => Parses.nil.mono rfl (fun _ _ h => h) fun _ _ => trivial
  | x :: l, h => by
      have := (h x (by simp)).append (Parses.map l fun y hy => h y (List.mem_cons_of_mem _ hy))
        fun _ _ _ _ h => h
      exact this.mono rfl (fun _ _ _ => trivial) fun q hq => ⟨hq, hq⟩

end Compose

/-! ### Each kind of part -/

section Leaves
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {X : List String} {tm : ℕ}

/-- A cut after `buf_len`, a walk and the cursor have moved. -/
theorem Cut.vset {V : Vars} {o : ℕ} (h : Cut X V o) {x : String} (v : U256) (hx : x ≠ "r")
    (hc : x ≠ "proof_cptr") : Cut X (vset V x v) o :=
  ⟨(look_vset_ne _ _ _ _ hx).trans h.r, StaysBound.vset _ _ _ _ h.buf,
    (look_vset_ne _ _ _ _ hc).trans h.cursor, fun y hy => StaysBound.vset _ _ _ _ (h.walks y hy)⟩

/-- A cut after the cursor has moved. -/
theorem Cut.move {V : Vars} {o : ℕ} (h : Cut X V o) (o' : ℕ) :
    Cut X (Midfall.Ir.vset V "proof_cptr" (BitVec.ofNat 256 o')) o' :=
  ⟨(look_vset_ne _ _ _ _ (by decide)).trans h.r, StaysBound.vset _ _ _ _ h.buf,
    look_vset_same _ _ _ (mem_of_look h.cursor), fun y hy => StaysBound.vset _ _ _ _ (h.walks y hy)⟩

/-- **The loop over `n` points**: it copied `4 n` words to the slots from `a0` on. -/
theorem parses_g1Loop (hF : TranscriptHelpers C tm) {wk : String} (hX : wk ∈ X)
    (hwk : wk ∉ ["buf_len", "proof_cptr", "end", "r"]) (n t0 a0 : ℕ) :
    Parses C env ω X [g1LoopP wk "data" n t0 a0] (128 * n)
      (fun o σ => CdCopied env a0 o (4 * n) σ) fun q => q < a0 ∨ a0 + 4 * n ≤ q := by
  intro V σ V' σ' o hc hb h
  obtain ⟨b, hbuf⟩ := Option.isSome_iff_exists.1 hc.buf
  obtain ⟨aw, haw⟩ := Option.isSome_iff_exists.1 (hc.walks wk hX)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hwk
  rw [semL_single, g1Loop_sem C env ω V σ b aw wk "data" n o t0 a0 hF.g1
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨hwk.1, hwk.2.1, hwk.2.2.1⟩) hbuf hc.cursor haw hb,
    loopStore_eq _ _ (by decide)] at h
  split at h
  · simp only [Res.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, c2, c3⟩ := cdStore_at env.calldata σ (rg := "data") (by decide) o t0 a0 (4 * n)
    refine ⟨((hc.vset _ (by decide) (by decide)).vset _ hwk.2.2.2 hwk.2.1).move _, c2,
      fun q hq => c3 _ (by rintro ⟨j, -, e⟩; simp at e) ?_⟩
    rintro ⟨j, hj, e⟩
    simp only [Slot.mem.injEq, true_and] at e
    omega
  · cases h

/-- **The read of one point**: it copied four words to the slots from `a0` on. -/
theorem parses_g1Read (hF : TranscriptHelpers C tm) (pre note : List Trivia) (dst : PExpr)
    (wk : Option String) (hwk : ∀ x ∈ wk, x ∉ ["buf_len", "proof_cptr", "r"]) (t0 a0 : ℕ) :
    Parses C env ω X (toACodeL (g1ReadPC pre note dst wk "data" t0 a0)) 128
      (fun o σ => CdCopied env a0 o 4 σ) fun q => q < a0 ∨ a0 + 4 ≤ q := by
  intro V σ V' σ' o hc hb h
  obtain ⟨b, hbuf⟩ := Option.isSome_iff_exists.1 hc.buf
  have hwk' : ∀ x ∈ wk, (x ≠ "buf_len" ∧ x ≠ "proof_cptr") ∧ x ≠ "r" := fun x hx => by
    have := hwk x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨⟨this.1, this.2.1⟩, this.2.2⟩
  -- the call of the helper went on, so the point passes the range checks
  have hok : g1Ok env.calldata o := by
    by_contra hn
    have hg := g1_sem C env ω V σ b o t0 hF.g1 hbuf hc.cursor (by omega)
    rw [ite_eq_right hn] at hg
    obtain ⟨V₁, σ₁, h₁, -⟩ := next_split (a := [_]) (b := _) (show semL C env ω
      ([ACode.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len", av "proof_cptr"]
        (g1I t0)] ++ _) V σ = _ from h)
    rw [semL_single, hg] at h₁
    cases h₁
  obtain ⟨W, hs, h1, h2, -, h3, h4⟩ := g1Read_sem C env ω V σ b pre note dst wk "data" o t0 a0
    hF.g1 hbuf hc.cursor (fun x hx => (hwk' x hx).1) (by omega) hok
  rw [hs] at h
  simp only [Res.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨-, c2, c3⟩ := cdStore_at env.calldata σ (rg := "data") (by decide) o t0 a0 4
  refine ⟨⟨(h3 _ (by decide) (by decide) fun hx => (hwk' _ hx).2 rfl).trans hc.r, by rw [h1]; rfl,
    h2, fun x hx => h4 x (hc.walks x hx)⟩, c2,
    fun q hq => c3 _ (by rintro ⟨j, -, e⟩; simp at e) ?_⟩
  rintro ⟨j, hj, e⟩
  simp only [Slot.mem.injEq, true_and] at e
  omega

/-- **The loop over `n` scalars**: each word read is below `r`. With copies it writes the `n` slots
    from `e0` on, without copies none. -/
theorem parses_frLoop (hF : TranscriptHelpers C tm) (chk : List Trivia) (spill : Bool)
    (hX : spill = true → "eval_buf" ∈ X) {rg : RegionName} (hrg : rg ≠ "tr") (n t0 e0 : ℕ) :
    Parses C env ω X [(frLoopPC chk spill n t0 e0 rg).toACode] (32 * n)
      (fun o _ => ∀ j < n, (wordFrom env.calldata (o + 32 * j)).toNat < r)
      fun q => spill = true → q < e0 ∨ e0 + n ≤ q := by
  intro V σ V' σ' o hc hb h
  obtain ⟨b, hbuf⟩ := Option.isSome_iff_exists.1 hc.buf
  obtain ⟨ew, he⟩ : ∃ ew, spill = true → look V "eval_buf" = some ew := by
    cases spill
    · exact ⟨0, fun h => absurd h (by decide)⟩
    · obtain ⟨ew, h⟩ := Option.isSome_iff_exists.mp (hc.walks _ (hX rfl))
      exact ⟨ew, fun _ => h⟩
  rw [semL_single, frLoop_sem C env ω V σ b ew chk spill rg n o t0 e0 hF.word hc.r hbuf hc.cursor
    he hb] at h
  split at h
  · rename_i hok
    simp only [Res.next.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨-, -, c3⟩ := frStore_at spill env.calldata σ hrg o t0 e0 n
    have hc' : Cut X (if spill then Midfall.Ir.vset V "eval_buf" (ew + BitVec.ofNat 256 (32 * n))
        else V) o := by
      cases spill
      · exact hc
      · exact hc.vset _ (by decide) (by decide)
    refine ⟨(hc'.vset _ (by decide) (by decide)).move _, fun j hj => ?_,
      fun q hq => c3 _ (by rintro ⟨j, -, e⟩; simp at e) fun hs => ?_⟩
    · have := hok j hj
      rwa [BitVec.ult, show rW.toNat = r by decide, decide_eq_true_eq] at this
    · rintro ⟨j, hj, e⟩
      simp only [Slot.mem.injEq] at e
      have := hq hs
      omega
  · cases h

/-- **A squeeze** reads nothing and writes the slot of its challenge. -/
theorem parses_squeeze (hF : TranscriptHelpers C tm) (a : PExpr) (w ic : ℕ) :
    Parses C env ω X [(sqCallPC a tm w ic "data").toACode] 0 (fun _ _ => True) fun q => q ≠ ic := by
  intro V σ V' σ' o hc _ h
  rw [semL_single, squeezeAt_sem C env ω V σ a tm w ic "data" hF.squeeze] at h
  simp only [Res.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hc.vset _ (by decide) (by decide), trivial, fun q hq => by simp [Store.set, hq]⟩

/-- **A store to a word of `data`** reads nothing. For the mask of `x3` and for the position of the
    evaluations at `x3`. -/
theorem parses_store (a : AExpr) (i : ℕ) (e : AExpr) :
    Parses C env ω X [.store a "data" i e] 0 (fun _ _ => True) fun q => q ≠ i := by
  intro V σ V' σ' o hc _ h
  simp only [semL, ACode.sem, Res.next.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨hc, trivial, fun q hq => by simp [Store.set, hq]⟩

end Leaves

end Midfall.Proofs.Algebra.Stages
