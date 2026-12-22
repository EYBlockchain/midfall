import Midfall.Proofs.Algebra.Meaning.Transcript
import Midfall.Proofs.Algebra.Stages.TranscriptCode

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Calls: the calls and the two loops of the transcript

## Purpose
The exact meaning (SPEC §5.6) of the pieces that the transcript section repeats: the squeeze call,
the loop that reads points, the read of one point, and the loop that reads scalars, for every
address form, walk variable and region. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `loopVars`, `loopStore`: the variables and the store after `j` iterations of a loop over points.
* `frVars`, `frStore`: the same for a loop over scalars.
* `cdStore`: the store after a copy of calldata words to the buffer and to a second region.

## Main statements
* `squeezeAt_sem`: the squeeze call.
* `g1Loop_sem`: the loop over points. `loopStore_eq`, `cdStore_at`: its store, slot by slot.
* `g1Read_sem`: one point, with or without a walk.
* `frLoop_sem`: the loop over scalars, with or without copies. `frStore_at`: its store, slot by
  slot.

## Proof strategy
The pattern of `Midfall.Proofs.Algebra.Meaning.Transcript`: one iteration at a symbolic index by
`simp` in the normal form of the variable lists (`vset_vset4`), then `forCursor_sem`.

## Assumptions
None. The hypotheses are the helper's entry in the table, the bound variables, and that no calldata
address overflows.

## Not covered
What the words mean: `Transcript/Encoding.lean`.

## References
`Midfall/Ir/Blocks/Transcript/Reads.lean` (the code); template `TranscriptProofParser.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom b2w)
open Midfall.Ir Midfall.Proofs.Algebra

/-! ### The squeeze -/

/-- **The squeeze call, for every address form and region.**

    In words: the call stores the hash of the first `w` words of the buffer, modulo `r`, at
    `rc[ic]`, puts the hash itself in `tr[0]`, and moves `buf_len` behind it.

    `sq_sem` is the case of a named constant and the region `ch`. Used by every squeeze. -/
theorem squeezeAt_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (a : PExpr)
    (tm w ic : ℕ) (rc : RegionName) (hF : C.F.lookup "squeeze_to" = some (sqSig tm).2) :
    (sqCallPC a tm w ic rc).toACode.sem C env ω V σ =
      .next (vset V "buf_len" (BitVec.ofNat 256 tm + 32#256))
        ((σ.set (.mem "tr" 0) (sqHash env σ w)).set (.mem rc ic) (sqHash env σ w % rW)) := by
  have hr : (BitVec.ofNat 256 frMod = 0#256) = False := by decide
  simp [sqCallPC, PCode.toACode, PExpr.toAExpr, ACode.sem, semL, hF, squeezeI, fnEnv,
    AExpr.eval, Op2.eval, blockRes, restoreV, look_cons, vsetMany, vset, sqHash, hr,
    PFn.sig, squeezePF]

/-! ### The loop over points -/

/-- The variables after `j` iterations of a loop over points with the walk `wk`: `advF` for every
    walk. -/
def loopVars (wk : String) (V : Vars) (b aw : U256) (p0 j : ℕ) : Vars :=
  vset (vset (vset V "buf_len" (b + BitVec.ofNat 256 (128 * j))) wk
    (aw + BitVec.ofNat 256 (128 * j))) "proof_cptr" (BitVec.ofNat 256 (p0 + 128 * j))

/-- The store after `j` iterations: `advStore` for every region. -/
def loopStore (cd : List UInt8) (σ : Store) (rg : RegionName) (p0 t0 a0 : ℕ) : ℕ → Store
  | 0 => σ
  | k + 1 => Store.setCd (Store.setCd (loopStore cd σ rg p0 t0 a0 k) "tr" (t0 + 4 * k) 4
      (p0 + 128 * k) cd) rg (a0 + 4 * k) 4 (p0 + 128 * k) cd

/-- One iteration of the loop, exactly: it ends normally iff point `j` passes the range checks.
    Used by `g1Loop_sem`. -/
theorem g1Loop_iter (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b aw : U256)
    (wk : String) (rg : RegionName) (n p0 t0 a0 j : ℕ)
    (hF : C.F.lookup "common_uncompressed_g1" = some g1Sig.2)
    (hw1 : wk ≠ "buf_len") (hw2 : wk ≠ "proof_cptr") (hw3 : wk ≠ "end")
    (hb : "buf_len" ∈ V.map Prod.fst) (hp : "proof_cptr" ∈ V.map Prod.fst)
    (ha : wk ∈ V.map Prod.fst) (hc : p0 + 128 * j + 128 < 2 ^ 256) :
    iterStep (fun i W τ => blockRes W (semL C env ω (g1BodyP wk rg t0 a0 i) W τ))
      (fun i W τ => blockRes W (semL C env ω ((fun _ => ([] : List ACode)) i) W τ)) j
      (advEndV p0 n :: loopVars wk V b aw p0 j) (loopStore env.calldata σ rg p0 t0 a0 j) =
    if g1Ok env.calldata (p0 + 128 * j) then
      .next (advEndV p0 n :: loopVars wk V b aw p0 (j + 1))
        (loopStore env.calldata σ rg p0 t0 a0 (j + 1))
    else .reject := by
  have hg := g1_sem C env ω (advEndV p0 n :: loopVars wk V b aw p0 j)
    (loopStore env.calldata σ rg p0 t0 a0 j) (b + BitVec.ofNat 256 (128 * j)) (p0 + 128 * j)
    (t0 + 4 * j) hF
    (by simp [advEndV, loopVars, look_cons, look_vset, vset_names, hb, ha, hp, hw1])
    (by simp [advEndV, loopVars, look_cons, look_vset, vset_names, hp]) (by omega)
  have m0 : (p0 + 128 * j) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936
      = p0 + 128 * j := Nat.mod_eq_of_lt (by omega)
  simp only [iterStep, semL, g1BodyP]
  rw [hg]
  by_cases h : g1Ok env.calldata (p0 + 128 * j)
  · simp only [h, ite_true]
    simp [ACode.sem, AExpr.eval, Op2.eval, advEndV, loopVars, look_cons, look_vset, vset_names, ha,
      hp, vset, m0, vset_vset_vset _ _ _ _ _ _ hw2, vset_vset_same,
      vset_vset4 _ _ _ _ _ _ _ _ (Ne.symm hw1), restoreV, vset_length, loopStore,
      Ne.symm hw2, Ne.symm hw3]
    have e1 : ∀ x : U256,
        x + BitVec.ofNat 256 (128 * j) + 128#256 = x + BitVec.ofNat 256 (128 * (j + 1)) := by
      intro x
      rw [show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.add_assoc,
          BitVec.ofNat_add_ofNat]
      congr 2
    rw [e1, e1, show (128#256 : U256) = BitVec.ofNat 256 128 from rfl, BitVec.ofNat_add_ofNat]
    congr 2
  · simp [h]

/-- **The loop over points, for every walk and region.**

    In words: if the `n` points from byte `p0` of the calldata pass the range checks, the loop
    copies each to the buffer and to the region `rg`, and moves the three cursors; else it rejects.

    `advLoopP_sem` is the case of the walk `advice_walk` and the region `adv`. Used by the walks of
    the phases, of the sections of points and of the lookups' helpers. -/
theorem g1Loop_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b aw : U256)
    (wk : String) (rg : RegionName) (n p0 t0 a0 : ℕ)
    (hF : C.F.lookup "common_uncompressed_g1" = some g1Sig.2)
    (hwk : wk ∉ ["buf_len", "proof_cptr", "end"])
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p0))
    (ha : look V wk = some aw) (hc : p0 + 128 * n < 2 ^ 256) :
    (g1LoopP wk rg n t0 a0).sem C env ω V σ =
      if ∀ j < n, g1Ok env.calldata (p0 + 128 * j) then
        .next (loopVars wk V b aw p0 n) (loopStore env.calldata σ rg p0 t0 a0 n)
      else .reject := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hwk
  convert forCursor_sem C env ω n 128 p0 "proof_cptr" "end" (g1BodyP wk rg t0 a0) V σ
    (loopVars wk V b aw p0) (loopStore env.calldata σ rg p0 t0 a0)
    (fun j => g1Ok env.calldata (p0 + 128 * j)) hp
    (by simp only [loopVars, Nat.mul_zero, BitVec.add_zero, Nat.add_zero]
        rw [vset_self _ _ _ hb, vset_self V wk aw ha, vset_self V "proof_cptr" _ hp])
    rfl (fun j => by simp [loopVars, vset_length])
    (fun j hj => g1Loop_iter C env ω V σ b aw wk rg n p0 t0 a0 j hF hwk.1 hwk.2.1 hwk.2.2
      (mem_of_look hb) (mem_of_look hp) (mem_of_look ha) (by omega)) using 1
  congr

/-- **The store after a copy of `m` calldata words**, from byte `p0` on, to the buffer from word
    `t0` and to the region `rg` from word `a0`. -/
def cdStore (cd : List UInt8) (σ : Store) (rg : RegionName) (p0 t0 a0 m : ℕ) : Store :=
  Store.setCd (Store.setCd σ "tr" t0 m p0 cd) rg a0 m p0 cd

/-- Two copies in a row to one region are one copy. Used by `loopStore_eq`. -/
theorem setCd_setCd (cd : List UInt8) (σ : Store) (rg : RegionName) (i m w p : ℕ) :
    Store.setCd (Store.setCd σ rg i m p cd) rg (i + m) w (p + 32 * m) cd =
      Store.setCd σ rg i (m + w) p cd := by
  funext k
  cases k with
  | var x => rfl
  | mem q j =>
    simp only [Store.setCd]
    by_cases hq : q = rg
    · simp only [hq, true_and]
      by_cases h1 : i + m ≤ j ∧ j < i + m + w
      · rw [ite_eq_left h1, ite_eq_left (by omega)]
        congr 1; omega
      · rw [ite_eq_right h1]
        by_cases h2 : i ≤ j ∧ j < i + m
        · rw [ite_eq_left h2, ite_eq_left (by omega)]
        · rw [ite_eq_right h2, ite_eq_right (by omega)]
    · simp [hq]

/-- Copies to two regions commute. Used by `loopStore_eq`. -/
theorem setCd_comm (cd : List UInt8) (σ : Store) {rg rg' : RegionName} (h : rg ≠ rg')
    (i m p i' m' p' : ℕ) :
    Store.setCd (Store.setCd σ rg i m p cd) rg' i' m' p' cd =
      Store.setCd (Store.setCd σ rg' i' m' p' cd) rg i m p cd := by
  funext k
  cases k with
  | var x => rfl
  | mem q j =>
    simp only [Store.setCd]
    by_cases hq : q = rg
    · simp [hq, h]
    · simp [hq]

/-- **The store of the loop in closed form**: `4 n` words are copied to each place. The region is
    not the buffer, so the order of the copies does not matter. Used by the walks. -/
theorem loopStore_eq (cd : List UInt8) (σ : Store) {rg : RegionName} (hrg : rg ≠ "tr")
    (p0 t0 a0 n : ℕ) : loopStore cd σ rg p0 t0 a0 n = cdStore cd σ rg p0 t0 a0 (4 * n) := by
  induction n with
  | zero =>
    funext k
    cases k with
    | var x => rfl
    | mem q j =>
      simp only [loopStore, cdStore, Store.setCd]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | succ n ih =>
    rw [loopStore, ih, cdStore, cdStore, show p0 + 128 * n = p0 + 32 * (4 * n) by omega,
      setCd_comm _ _ hrg, setCd_setCd, setCd_setCd, Nat.mul_succ]

/-- **The store of a copy, slot by slot**: the words are in the buffer and in the region `rg`; no
    other slot changes. Used by the walks over points. -/
theorem cdStore_at (cd : List UInt8) (σ : Store) {rg : RegionName} (hrg : rg ≠ "tr")
    (p0 t0 a0 m : ℕ) :
    (∀ j < m, cdStore cd σ rg p0 t0 a0 m (.mem "tr" (t0 + j)) = wordFrom cd (p0 + 32 * j)) ∧
    (∀ j < m, cdStore cd σ rg p0 t0 a0 m (.mem rg (a0 + j)) = wordFrom cd (p0 + 32 * j)) ∧
    ∀ k, (¬ ∃ j < m, k = .mem "tr" (t0 + j)) → (¬ ∃ j < m, k = .mem rg (a0 + j)) →
      cdStore cd σ rg p0 t0 a0 m k = σ k := by
  refine ⟨fun j hj => ?_, fun j hj => ?_, fun k h1 h2 => ?_⟩
  · simp [cdStore, Store.setCd, Ne.symm hrg, hj]
  · simp [cdStore, Store.setCd, hj]
  · cases k with
    | var x => rfl
    | mem q j =>
      simp only [cdStore, Store.setCd]
      rw [ite_eq_right fun ⟨hq, h, h'⟩ => h2 ⟨j - a0, by omega, by rw [hq]; congr 1; omega⟩,
        ite_eq_right fun ⟨hq, h, h'⟩ => h1 ⟨j - t0, by omega, by rw [hq]; congr 1; omega⟩]

/-! ### One point -/

/-- **The read of one point**, copied to the region `rg`, with the walk `wk` or without one.

    In words: if the point at byte `p0` of the calldata passes the range checks, its four words are
    copied to the buffer and to `rg`, and the cursors move behind it. Used for the running sums of
    the lookups, for `f_com` and for `pi`. -/
theorem g1Read_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b : U256)
    (pre note : List Trivia) (dst : PExpr) (wk : Option String) (rg : RegionName) (p0 t a : ℕ)
    (hF : C.F.lookup "common_uncompressed_g1" = some g1Sig.2)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p0))
    (hw : ∀ x ∈ wk, x ≠ "buf_len" ∧ x ≠ "proof_cptr") (hc : p0 + 128 < 2 ^ 256)
    (hok : g1Ok env.calldata p0) :
    ∃ V', semL C env ω (toACodeL (g1ReadPC pre note dst wk rg t a)) V σ =
        .next V' (cdStore env.calldata σ rg p0 t a 4) ∧
      look V' "buf_len" = some (b + 128#256) ∧
      look V' "proof_cptr" = some (BitVec.ofNat 256 (p0 + 128)) ∧ V'.length = V.length ∧
      (∀ x, x ≠ "buf_len" → x ≠ "proof_cptr" → (x ∉ wk) → look V' x = look V x) ∧
      ∀ x, (look V x).isSome → (look V' x).isSome := by
  have hg := g1_sem C env ω V σ b p0 t hF hb hp (by omega)
  rw [ite_eq_left hok] at hg
  have hb' := mem_of_look hb
  have hp' := mem_of_look hp
  have m0 : (BitVec.ofNat 256 p0).toNat = p0 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have e : ∀ (W : Vars) (x y : String) (v : U256), (look W y).isSome →
      (look (vset W x v) y).isSome := by
    intro W x y v h
    obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp h
    by_cases hxy : x = y
    · subst hxy
      rw [look_vset_same W x v (mem_of_look hw)]; rfl
    · rw [look_vset_ne W x y v hxy]; exact h
  have hsum : BitVec.ofNat 256 p0 + BitVec.ofNat 256 0x80 = BitVec.ofNat 256 (p0 + 128) :=
    BitVec.ofNat_add_ofNat ..
  cases wk with
  | none =>
    refine ⟨vset (vset V "buf_len" (b + 128#256)) "proof_cptr" (BitVec.ofNat 256 (p0 + 128)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show semL C env ω [_, _, _] V σ = _
      refine (semL_cons_next _ hg).trans ?_
      simp [semL, ACode.sem, PCode.toACode, PExpr.toAExpr, AExpr.eval, Op2.eval, look_vset,
        hb', hp, m0, hsum, cdStore]
    · simp [look_vset, vset_names, hb', hp']
    · simp [look_vset, vset_names, hp']
    · simp [vset_length]
    · intro x h1 h2 _
      rw [look_vset_ne _ _ _ _ (Ne.symm h2), look_vset_ne _ _ _ _ (Ne.symm h1)]
    · exact fun x h => e _ _ _ _ (e _ _ _ _ h)
  | some w =>
    obtain ⟨hw1, hw2⟩ := hw w rfl
    refine ⟨vset (vset (vset V "buf_len" (b + 128#256)) w
      (((look V w).getD 0) + BitVec.ofNat 256 0x80)) "proof_cptr" (BitVec.ofNat 256 (p0 + 128)),
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show semL C env ω [_, _, _, _] V σ = _
      refine (semL_cons_next _ hg).trans ?_
      simp [semL, ACode.sem, PCode.toACode, PExpr.toAExpr, AExpr.eval, Op2.eval, look_vset,
        hb', hp, m0, hsum, cdStore, look_vset_ne _ _ _ _ hw2, Ne.symm hw1]
    · rw [look_vset_ne _ _ _ _ (by decide), look_vset_ne _ _ _ _ hw1, look_vset_same _ _ _ hb']
    · simp [look_vset, vset_names, hp']
    · simp [vset_length]
    · intro x h1 h2 h3
      have h3 : w ≠ x := fun h => h3 (by rw [h]; rfl)
      rw [look_vset_ne _ _ _ _ (Ne.symm h2), look_vset_ne _ _ _ _ h3,
        look_vset_ne _ _ _ _ (Ne.symm h1)]
    · exact fun x h => e _ _ _ _ (e _ _ _ _ (e _ _ _ _ h))

/-! ### The loop over scalars -/

/-- Iteration `j` of a scalar loop, erased. -/
def frBodyP (spill : Bool) (rg : RegionName) (t0 e0 j : ℕ) : List ACode :=
  toACodeL (frBodyPC [] spill (t0 + j) (e0 + j) rg)

/-- The variables after `j` iterations of a scalar loop. With copies the walk `eval_buf` moves. -/
def frVars (spill : Bool) (V : Vars) (b ew : U256) (p0 j : ℕ) : Vars :=
  vset (vset (if spill then vset V "eval_buf" (ew + BitVec.ofNat 256 (32 * j)) else V) "buf_len"
    (b + BitVec.ofNat 256 (32 * j))) "proof_cptr" (BitVec.ofNat 256 (p0 + 32 * j))

/-- The store after `j` iterations of a scalar loop. -/
def frStore (spill : Bool) (cd : List UInt8) (σ : Store) (rg : RegionName) (p0 t0 e0 : ℕ) :
    ℕ → Store
  | 0 => σ
  | k + 1 =>
      let τ := frStore spill cd σ rg p0 t0 e0 k
      (if spill then τ.set (.mem rg (e0 + k)) (wordFrom cd (p0 + 32 * k)) else τ).set
        (.mem "tr" (t0 + k)) (wordFrom cd (p0 + 32 * k))

/-- One iteration of a scalar loop, exactly: it ends normally iff scalar `j` is below `r`. Used by
    `frLoop_sem`. -/
theorem frLoop_iter (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b ew : U256)
    (spill : Bool) (rg : RegionName) (n p0 t0 e0 j : ℕ)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    (hr : look V "r" = some rW)
    (hb : "buf_len" ∈ V.map Prod.fst) (hp : "proof_cptr" ∈ V.map Prod.fst)
    (he : spill = true → "eval_buf" ∈ V.map Prod.fst) (hc : p0 + 32 * j + 32 < 2 ^ 256) :
    iterStep (fun i W τ => blockRes W (semL C env ω (frBodyP spill rg t0 e0 i) W τ))
      (fun i W τ => blockRes W (semL C env ω ((fun _ => ([] : List ACode)) i) W τ)) j
      (("end", BitVec.ofNat 256 p0 + BitVec.ofNat 256 (32 * n)) :: frVars spill V b ew p0 j)
      (frStore spill env.calldata σ rg p0 t0 e0 j) =
    if (wordFrom env.calldata (p0 + 32 * j)).ult rW then
      .next (("end", BitVec.ofNat 256 p0 + BitVec.ofNat 256 (32 * n)) ::
        frVars spill V b ew p0 (j + 1)) (frStore spill env.calldata σ rg p0 t0 e0 (j + 1))
    else .reject := by
  -- Strategy: both values of `spill`, both results of the check; each case is one `simp`.
  have m0 : (p0 + 32 * j) %
      115792089237316195423570985008687907853269984665640564039457584007913129639936
      = p0 + 32 * j := Nat.mod_eq_of_lt (by omega)
  have e1 : ∀ x : U256,
      x + BitVec.ofNat 256 (32 * j) + 32#256 = x + BitVec.ofNat 256 (32 * (j + 1)) := by
    intro x
    rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.add_assoc,
        BitVec.ofNat_add_ofNat]
    congr 2
  have e2 : BitVec.ofNat 256 (p0 + 32 * j) + 32#256 = BitVec.ofNat 256 (p0 + 32 * (j + 1)) := by
    rw [show (32#256 : U256) = BitVec.ofNat 256 32 from rfl, BitVec.ofNat_add_ofNat]
    congr 1
  cases spill
  · by_cases h : (wordFrom env.calldata (p0 + 32 * j)).ult rW = true
    · simp [iterStep, semL, ACode.sem, frBodyP, frBodyPC, toACodeL, PCode.toACode, PExpr.toAExpr, h,
        frVars, frStore, AExpr.eval, Op1.eval, Op2.eval, look_cons, look_vset, vset_names, hb, hp,
        hr, m0, hF, cwI, fnEnv, vsetMany, vset, restoreV, vset_length, vset_vset_same,
        vset_vset_vset, PFn.sig, commonWordPF, b2w, e1, e2]
    · simp [iterStep, semL, ACode.sem, frBodyP, frBodyPC, toACodeL, PCode.toACode, PExpr.toAExpr, h,
        frVars, AExpr.eval, Op1.eval, Op2.eval, look_cons, look_vset, vset_names, hb, hp,
        hr, m0, b2w]
  · by_cases h : (wordFrom env.calldata (p0 + 32 * j)).ult rW = true
    · simp [iterStep, semL, ACode.sem, frBodyP, frBodyPC, toACodeL, PCode.toACode, PExpr.toAExpr, h,
        frVars, frStore, AExpr.eval, Op1.eval, Op2.eval, look_cons, look_vset, vset_names, hb, hp,
        hr, he rfl, m0, hF, cwI, fnEnv, vsetMany, vset, restoreV, vset_length, vset_vset_same,
        vset_vset_vset, vset_vset4, PFn.sig, commonWordPF, b2w, e1, e2]
    · simp [iterStep, semL, ACode.sem, frBodyP, frBodyPC, toACodeL, PCode.toACode, PExpr.toAExpr, h,
        frVars, AExpr.eval, Op1.eval, Op2.eval, look_cons, look_vset, vset_names, hb, hp,
        hr, he rfl, m0, b2w]

/-- **The loop over scalars, exactly, for both forms.**

    In words: if the `n` words from byte `p0` of the calldata are below `r`, the loop copies each to
    the buffer, with `spill` also to the region `rg`, and moves the cursors; else it rejects.

    Used by the walks of the evaluations (with copies) and of the evaluations at `x3` (without). -/
theorem frLoop_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (b ew : U256)
    (chk : List Trivia) (spill : Bool) (rg : RegionName) (n p0 t0 e0 : ℕ)
    (hF : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    (hr : look V "r" = some rW)
    (hb : look V "buf_len" = some b) (hp : look V "proof_cptr" = some (BitVec.ofNat 256 p0))
    (he : spill = true → look V "eval_buf" = some ew) (hc : p0 + 32 * n < 2 ^ 256) :
    (frLoopPC chk spill n t0 e0 rg).toACode.sem C env ω V σ =
      if ∀ j < n, (wordFrom env.calldata (p0 + 32 * j)).ult rW then
        .next (frVars spill V b ew p0 n) (frStore spill env.calldata σ rg p0 t0 e0 n)
      else .reject := by
  convert forCursor_sem C env ω n 32 p0 "proof_cptr" "end" (frBodyP spill rg t0 e0) V σ
    (frVars spill V b ew p0) (frStore spill env.calldata σ rg p0 t0 e0)
    (fun j => (wordFrom env.calldata (p0 + 32 * j)).ult rW = true) hp
    (by simp only [frVars, Nat.mul_zero, BitVec.add_zero, Nat.add_zero]
        cases spill
        · rw [ite_eq_right (by simp), vset_self _ _ _ hb, vset_self _ _ _ hp]
        · rw [ite_eq_left rfl, vset_self _ _ _ (he rfl), vset_self _ _ _ hb, vset_self _ _ _ hp])
    rfl (fun j => by cases spill <;> simp [frVars, vset_length])
    (fun j hj => frLoop_iter C env ω V σ b ew spill rg n p0 t0 e0 j hF hr
      (mem_of_look hb) (mem_of_look hp) (fun h => mem_of_look (he h)) (by omega)) using 1
  cases spill <;> rfl

/-- **The store of a scalar loop, slot by slot**: the words are in the buffer; with copies also in
    the region `rg`; no other slot changes. Used by the two walks over scalars. -/
theorem frStore_at (spill : Bool) (cd : List UInt8) (σ : Store) {rg : RegionName}
    (hrg : rg ≠ "tr") (p0 t0 e0 n : ℕ) :
    (∀ j < n, frStore spill cd σ rg p0 t0 e0 n (.mem "tr" (t0 + j)) = wordFrom cd (p0 + 32 * j)) ∧
    (spill = true → ∀ j < n,
      frStore spill cd σ rg p0 t0 e0 n (.mem rg (e0 + j)) = wordFrom cd (p0 + 32 * j)) ∧
    ∀ k, (¬ ∃ j < n, k = .mem "tr" (t0 + j)) → (spill = true → ¬ ∃ j < n, k = .mem rg (e0 + j)) →
      frStore spill cd σ rg p0 t0 e0 n k = σ k := by
  induction n with
  | zero =>
      exact ⟨fun j h => absurd h (by omega), fun _ j h => absurd h (by omega), fun _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have key : ∀ k, frStore spill cd σ rg p0 t0 e0 (n + 1) k =
        if k = .mem "tr" (t0 + n) then wordFrom cd (p0 + 32 * n) else
        if spill = true ∧ k = .mem rg (e0 + n) then wordFrom cd (p0 + 32 * n) else
        frStore spill cd σ rg p0 t0 e0 n k := by
      intro k
      cases spill <;> simp [frStore, Store.set]
    refine ⟨fun j hj => ?_, fun hs j hj => ?_, fun k hk1 hk2 => ?_⟩
    · rw [key]
      by_cases h : j = n
      · subst h; rw [ite_eq_left rfl]
      · rw [ite_eq_right (by simp; omega), ite_eq_right (by simp [Ne.symm hrg]), h1 j (by omega)]
    · rw [key, ite_eq_right (by simp [hrg])]
      by_cases h : j = n
      · subst h; rw [ite_eq_left ⟨hs, rfl⟩]
      · rw [ite_eq_right (by simp; omega), h2 hs j (by omega)]
    · rw [key, ite_eq_right fun h => hk1 ⟨n, by omega, h⟩,
        ite_eq_right fun h => hk2 h.1 ⟨n, by omega, h.2⟩,
        h3 k (fun ⟨j, hj, h⟩ => hk1 ⟨j, by omega, h⟩) fun hs ⟨j, hj, h⟩ => hk2 hs ⟨j, by omega, h⟩]

end Midfall.Proofs.Algebra.Stages
