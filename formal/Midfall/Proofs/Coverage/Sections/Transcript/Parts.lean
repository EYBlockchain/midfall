import Midfall.Proofs.Coverage.Sections.Transcript.Loops

/-!
# Midfall.Proofs.Coverage.Sections.Transcript.Parts: the parts of the transcript are accepted

## Purpose
Triples of the parts that the transcript section repeats or builds by recursion: a squeeze, a walk
with its loop, the user phases, the lookups. Also the arithmetic of the longest run between two
challenges. Layer: coverage (SPEC §3, §11).

## Main definitions
* `InData m a n`: `n` words from the address `a` on are words of `data`.
* `firstRun w us`: **the words in the buffer at the first challenge.**
* `advSum us`: the advice commitments of the phases `us`.

## Main statements
* `phasesEnd_le`: the run before `theta` is the first run or one bounded by all commitments.
* `sq_ok`, `walk_ok`, `walk_opt`: a squeeze; a walk and its loop; the same, if there is a point.
* `phases_ok`: **the user phases**, for every list. `lookups_ok`: **the lookups**, for every list.

## Proof strategy
Induction on the list of phases and on the list of lookups; every step is `g1_loop` or `g1_read`
from `Loops.lean` and the squeeze rule from `State.lean`. After a part the values of its walks are
dropped from the bound, so that the bound between two parts is always `trS … rK`.

## Assumptions
As in `Loops.lean`; the runs fit the buffer.

## Not covered
The meaning of the parts (`Midfall.Proofs.Algebra`).

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean` (`phasesPC`, `phasesEnd`, `lookupsPC`);
`docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- The only value known besides the cursors between two parts of the section: `r`. -/
abbrev rK : List (String × U256) := [("r", BitVec.ofNat 256 frMod)]

/-- **The `n` words from the address `a` on are words of `data`**, below the selector sums. -/
def InData (m : MainMap) (a n : Nat) : Prop :=
  m.dataBase ≤ a ∧ (a - m.dataBase) % 32 = 0 ∧ a + 32 * n ≤ m.sel

/-- **The first run**: the number of words in the buffer at the first challenge, if there are `w`
    before the phases `us`. The phases without a challenge add up: only a challenge empties the
    buffer. With no user challenge at all it is the run before `theta`. -/
def firstRun : Nat → List UserPhase → Nat
  | w, [] => w
  | w, u :: us =>
      if u.numChallenges = 0 then firstRun (w + 4 * u.adviceCount) us else w + 4 * u.adviceCount

/-- The number of advice commitments of the phases `us`. -/
def advSum (us : List UserPhase) : Nat := (us.map UserPhase.adviceCount).sum

/-- The first run has at least what was there before. -/
theorem le_firstRun : ∀ (us : List UserPhase) (w : Nat), w ≤ firstRun w us
  | [], _ => Nat.le_refl _
  | u :: us, w => by
      have := le_firstRun us (w + 4 * u.adviceCount)
      simp only [firstRun]; split <;> omega

/-- The first run has at most all advice commitments. -/
theorem firstRun_le : ∀ (us : List UserPhase) (w : Nat), firstRun w us ≤ w + 4 * advSum us
  | [], _ => by simp [firstRun]
  | u :: us, w => by
      have := firstRun_le us (w + 4 * u.adviceCount)
      simp only [firstRun, advSum, List.map_cons, List.sum_cons] at this ⊢
      split <;> omega

/-- What is absorbed when `theta` is squeezed: the first run, or a run after a user challenge. -/
theorem phasesEnd_le : ∀ (us : List UserPhase) (w : Nat),
    phasesEnd w us ≤ max (firstRun w us) (1 + 4 * advSum us)
  | [], w => by simp [phasesEnd, firstRun]
  | u :: us, w => by
      simp only [phasesEnd, firstRun, advSum, List.map_cons, List.sum_cons]
      split
      · have := phasesEnd_le us (w + 4 * u.adviceCount)
        simp only [advSum] at this; omega
      · have := phasesEnd_le us 1
        have := firstRun_le us 1
        simp only [advSum] at *; omega

variable {C : Ctx} {m : MainMap} {fs : Option (List String)}

/-- The address of a word of `data` is that of the index the annotations use. -/
theorem in_data (h : IsMain C.L m) {a n : Nat} (ha : InData m a n) :
    a = C.L.addr "data" (dataIx m.dataBase a) ∧
      dataIx m.dataBase a + n ≤ (C.L.region "data").words := by
  obtain ⟨h1, h2, h3⟩ := ha
  simp only [Layout.addr, h.dat, dataIx]
  constructor <;> omega

/-- One more outer name in scope. -/
theorem TrScope.cons {ns : List String} (hs : TrScope ns) {x : String} (hx : x ∈ allNames) :
    TrScope (x :: ns) :=
  ⟨List.mem_cons_of_mem _ hs.bl, List.mem_cons_of_mem _ hs.pc, List.mem_cons_of_mem _ hs.r,
    List.mem_cons_of_mem _ hs.su,
    fun y hy => by rcases List.mem_cons.mp hy with rfl | hy; exacts [hx, hs.all y hy]⟩

/-- The names of an optional part in scope. -/
theorem TrScope.opt {ns : List String} (hs : TrScope ns) {n : Nat} {xs : List String}
    (hx : ∀ x ∈ xs, x ∈ allNames) : TrScope ((if n = 0 then [] else xs) ++ ns) :=
  ⟨List.mem_append_right _ hs.bl, List.mem_append_right _ hs.pc, List.mem_append_right _ hs.r,
    List.mem_append_right _ hs.su,
    fun y hy => by
      rcases List.mem_append.mp hy with hy | hy
      · split at hy
        · cases hy
        · exact hx y hy
      · exact hs.all y hy⟩

/-- **A squeeze** into the word `data[ic]`. -/
theorem sq_ok (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "squeeze_to" = some (squeezePF m.low 0 "data" 0).sig.2)
    {ns : List String} (hs : TrScope ns) {E : List (String × U256)} {w p ic tm : Nat} {a : AExpr}
    (htm : tm = m.low) (ha : ∀ S : SState, a.ok C.L S = true)
    (hst : ∀ K, a.stat K = some (BitVec.ofNat 256 (C.L.addr "data" ic)))
    (hw : w ≤ (C.L.region "tr").words) (hic : ic < (C.L.region "data").words) :
    Acc1 C fs (trS C.L ns w p E)
      (.call false ["buf_len"] "squeeze_to" [av "buf_len", a] (squeezeI tm w "data" ic))
      (trS C.L ns 1 p E) := by
  subst htm
  exact sq_low h hm hF hs.bl (by simp [look_cons]) (ha _) (hst _) hw hic (by kle)

/-- **A walk and its loop**: `let wk := base`, then the `n` points. -/
theorem walk_ok (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} (hs : TrScope ns) {wk : String} (hwk : wk ∈ allNames) (hfr : wk ∉ ns)
    (hv : wk ≠ "vk") (n : Nat) {w p A : Nat} (hA : InData m A (4 * n))
    (hw : w + 4 * n ≤ (C.L.region "tr").words) (hp : p + 128 * n < 2 ^ 256) :
    Acc C fs (trS C.L ns w p rK)
      [.letE wk (al A), g1LoopP wk "data" n w (dataIx m.dataBase A)]
      (trS C.L (wk :: ns) (w + 4 * n) (p + 128 * n) rK) := by
  obtain ⟨ha1, ha2⟩ := in_data h hA
  have n1 : wk ≠ "buf_len" := fun hh => hfr (hh ▸ hs.bl)
  have n2 : wk ≠ "proof_cptr" := fun hh => hfr (hh ▸ hs.pc)
  have n3 : wk ≠ "r" := fun hh => hfr (hh ▸ hs.r)
  refine Acc.cons (Acc1.letE_low (K' := ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" w)) ::
    ("proof_cptr", BitVec.ofNat 256 p) ::
    (wk, BitVec.ofNat 256 (C.L.addr "data" (dataIx m.dataBase A))) :: rK) rfl hfr
    (h.varFree hv) (by rw [← ha1]; simp only [rK]; kle)) (Acc.cons (T1 := trS C.L (wk :: ns)
      (w + 4 * n) (p + 128 * n) rK) (Acc1.weaken (g1_loop h hm hF
      (hs.cons hwk) n List.mem_cons_self ⟨n1, n2, hv⟩ (by simp [hs.r]) hw ha2 hp)
      ⟨rfl, ?_, DLe.refl _ _, FLe.refl _⟩) (Acc.nil (SLe.refl _ _)))
  simp only [rK]; kle

/-- The same, when the part is printed only if there is a point. The bounds after it are arguments
    with an equation, so that the caller chooses their form. -/
theorem walk_opt (h : IsMain C.L m) (hm : m.ok = true)
    (hF : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} (hs : TrScope ns) {wk : String} (hwk : wk ∈ allNames) (hfr : wk ∉ ns)
    (hv : wk ≠ "vk") (n : Nat) {w p A : Nat} (hA : InData m A (4 * n))
    (hw : w + 4 * n ≤ (C.L.region "tr").words) (hp : p + 128 * n < 2 ^ 256)
    (t1 t2 : List Trivia) (cn : String) {w' p' i : Nat} (hw' : w' = w + 4 * n)
    (hp' : p' = p + 128 * n) (hi : i = dataIx m.dataBase A) :
    Acc C fs (trS C.L ns w p rK)
      (toACodeL (if n = 0 then [] else
        [.pre t1 (.letE wk (pn cn A)), g1LoopPC t2 wk "data" [] n w i]))
      (trS C.L ((if n = 0 then [] else [wk]) ++ ns) w' p' rK) := by
  subst hw' hp' hi
  by_cases hn : n = 0
  · subst hn; exact Acc.nil (SLe.refl _ _)
  · simp only [hn, ite_false]
    exact walk_ok h hm hF hs hwk hfr hv n hA hw hp

/-! ### The user phases -/

/-- **The user phases**, for every list of phases: each reads its commitments and squeezes its
    challenges. `hf`, the first run fits the buffer; `h1`, so does any run after a challenge. The
    walk's value is forgotten at the end. -/
theorem phases_ok (h : IsMain C.L m) (hm : m.ok = true) (T : TranscriptPlan)
    (htm : T.transcriptMptr = m.low) (hch : T.challengeMptr = m.dataBase)
    (hg : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    (hq : C.F.lookup "squeeze_to" = some (squeezePF m.low 0 "data" 0).sig.2)
    {ns : List String} (hs : TrScope ns) (hwk : "advice_walk" ∈ ns) :
    ∀ (us : List UserPhase) (k w a p : Nat),
      (∀ u ∈ us, u.challengeOffset + u.numChallenges ≤ (C.L.region "data").words) →
      firstRun w us ≤ (C.L.region "tr").words → 1 + 4 * advSum us ≤ (C.L.region "tr").words →
      a + 4 * advSum us ≤ (C.L.region "data").words → p + 128 * advSum us < 2 ^ 256 →
      Acc C fs (trS C.L ns w p (("advice_walk", BitVec.ofNat 256 (C.L.addr "data" a)) :: rK))
        (toACodeL (phasesPC T k w a us)) (trS C.L ns (phasesEnd w us) (p + 128 * advSum us) rK)
  | [], k, w, a, p, _, _, _, _, _ => Acc.nil ⟨rfl, by
      simp only [rK, phasesEnd, advSum, List.map_nil, List.sum_nil, Nat.mul_zero, Nat.add_zero]
      kle, DLe.refl _ _, FLe.refl _⟩
  | u :: us, k, w, a, p, hu, hf, h1, ha, hp => by
      have hsum : advSum (u :: us) = u.adviceCount + advSum us := by simp [advSum]
      rw [hsum] at h1 ha hp ⊢
      have hw : w + 4 * u.adviceCount ≤ (C.L.region "tr").words := by
        have := le_firstRun us (w + 4 * u.adviceCount)
        simp only [firstRun] at hf; split at hf <;> omega
      have huo := hu u List.mem_cons_self
      have hr : (C.L.region "data").base = T.challengeMptr := by rw [h.dat, hch]
      have h1w : 1 ≤ (C.L.region "tr").words := by omega
      rw [phasesPC, List.cons_append]
      refine Acc.cons (g1_loop h hm hg hs u.adviceCount hwk (by decide) (by simp [hs.r]) hw
        (by omega) (by omega)) ?_
      rw [toACodeL_append, toACodeL_map]
      refine Acc.append (T1 := trS C.L ns
        (if u.numChallenges = 0 then w + 4 * u.adviceCount else 1) (p + 128 * u.adviceCount)
        (("advice_walk", BitVec.ofNat 256 (C.L.addr "data" (a + 4 * u.adviceCount))) :: rK))
        ?_ ?_
      · exact Acc.rangeMap _ (fun j => trS C.L ns (if j = 0 then w + 4 * u.adviceCount else 1)
          (p + 128 * u.adviceCount)
          (("advice_walk", BitVec.ofNat 256 (C.L.addr "data" (a + 4 * u.adviceCount))) :: rK))
          u.numChallenges fun j hj => by
            refine sq_ok h hm hq hs htm (fun _ => rfl) (fun K => ?_) (by split <;> omega)
              (by omega)
            simp [AExpr.stat, PExpr.toAExpr, Op2.eval, Layout.addr, hr, BitVec.ofNat_add_ofNat]
      · refine Acc.weaken (phases_ok h hm T htm hch hg hq hs hwk us (k + 1) _
          (a + 4 * u.adviceCount) (p + 128 * u.adviceCount)
          (fun v hv => hu v (List.mem_cons_of_mem _ hv)) ?_ (by omega) (by omega) (by omega)) ?_
        · simp only [firstRun] at hf
          split
          · next e => simpa [e] using hf
          · have := firstRun_le us 1; omega
        · rw [show p + 128 * (u.adviceCount + advSum us) =
            p + 128 * u.adviceCount + 128 * advSum us by omega]
          exact SLe.refl _ _

/-! ### The lookups -/

/-- **The lookups**, for every list of helper counts: each reads its helpers and its running sum,
    through two walks. Their values are forgotten at the end. -/
theorem lookups_ok (h : IsMain C.L m) (hm : m.ok = true)
    (hg : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    {ns : List String} (hs : TrScope ns) (h1 : "lookup_helper_walk" ∈ ns)
    (h2 : "lookup_z_walk" ∈ ns) :
    ∀ (us : List Nat) (k w a z p : Nat),
      w + 4 * (us.sum + us.length) ≤ (C.L.region "tr").words →
      a + 4 * us.sum ≤ (C.L.region "data").words →
      z + 4 * us.length ≤ (C.L.region "data").words →
      p + 128 * (us.sum + us.length) < 2 ^ 256 →
      Acc C fs (trS C.L ns w p (("lookup_helper_walk", BitVec.ofNat 256 (C.L.addr "data" a)) ::
          ("lookup_z_walk", BitVec.ofNat 256 (C.L.addr "data" z)) :: rK))
        (toACodeL (lookupsPC k w a z us))
        (trS C.L ns (w + 4 * (us.sum + us.length)) (p + 128 * (us.sum + us.length)) rK)
  | [], k, w, a, z, p, _, _, _, _ =>
      Acc.nil ⟨rfl, by
        simp only [rK, List.sum_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
        kle, DLe.refl _ _, FLe.refl _⟩
  | n :: us, k, w, a, z, p, hw, ha, hz, hp => by
      simp only [List.sum_cons, List.length_cons] at hw ha hz hp ⊢
      rw [lookupsPC, List.cons_append]
      refine Acc.cons (g1_loop h hm hg hs n h1 (by decide) (by simp [hs.r, h2]) (by omega)
        (by omega) (by omega)) ?_
      rw [toACodeL_append]
      refine Acc.append (T1 := trS C.L ns (w + 4 * n + 4) (p + 128 * n + 128)
        (("lookup_helper_walk", BitVec.ofNat 256 (C.L.addr "data" (a + 4 * n))) ::
          ("lookup_z_walk", BitVec.ofNat 256 (C.L.addr "data" (z + 4))) :: rK)) ?_ ?_
      · refine Acc.weaken (Acc.strengthen (g1_read (E := ("lookup_helper_walk",
          BitVec.ofNat 256 (C.L.addr "data" (a + 4 * n))) :: rK) h hm hg hs.bl hs.pc h2
          (by decide) (w := w + 4 * n) (p := p + 128 * n) (a := z) (by omega) (by omega))
          ⟨rfl, ?_, DLe.refl _ _, FLe.refl _⟩) ⟨rfl, ?_, DLe.refl _ _, FLe.refl _⟩ <;>
          (simp only [rK]; kle)
      · refine Acc.weaken (lookups_ok h hm hg hs h1 h2 us (k + 1) (w + 4 * n + 4) (a + 4 * n)
          (z + 4) (p + 128 * n + 128) (by omega) (by omega) (by omega) (by omega)) ?_
        rw [show w + 4 * (n + us.sum + (us.length + 1)) =
            w + 4 * n + 4 + 4 * (us.sum + us.length) by omega,
          show p + 128 * (n + us.sum + (us.length + 1)) =
            p + 128 * n + 128 + 128 * (us.sum + us.length) by omega]
        exact SLe.refl _ _

end Midfall.Proofs.Coverage
