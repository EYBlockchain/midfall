import Midfall.Proofs.Lowering.Stmt

/-!
# Midfall.Proofs.Lowering.Loop: soundness of the counted loop `forN`

## Purpose
The `forN` case of the soundness theorem: `for { init } c { post } { body }` with the per-iteration
annotated bodies `body i` / `post i`, the static states of the iterations computed by the checker
itself (`loopChk`), and a meaning that runs exactly `n` iterations without evaluating the condition.

## Main definitions
* `Sub L o lv`: every state in `o` is weakened into `lv` (leave exits accumulate by joins).
* `bodyRes`, `postRes`, `stepRes`: the meaning of one body block, post block, iteration, at an
  oracle.

## Main statements
* `loopChk_acc`: leave states accumulated by the loop check end up in its result.
* `sound_forN`: the case of the main theorem.

## Proof strategy
`TT.forLoop` (init, then the iteration) and `TT.loopN` (counted iteration) of
`Midfall.Proofs.Yul.Run`. The invariant at head `j` says: the loop check from `j` (with the
remaining count `n - j`) succeeds with the same final result, the global meaning equals the meaning
of the remaining iterations from the current variables and store, and the representation invariant
holds at the check's head state. One iteration is `block_tt` for `body j` (whose erasure is
`body 0`'s) and for `post j`. The condition's value is its static value (`stat_sound`): non-zero
while `j < n`, zero at `j = n`.

With calls, the invariant at head `j` also carries the site counter `b` there (the remaining
iterations' sites are `[b, hi)`) and an admissible oracle `ωj` that keeps `ω` outside `[lo, b)`;
"the global meaning equals the remaining iterations' meaning" is stated for EVERY oracle that agrees
with `ωj` on `[lo, b)`. The body of iteration `j` moves the oracle to `ω1` (agreeing with `ωj`
outside `[b, m1)`), the post block to `ω2`; locality (`sitesL_local`) carries the equation.

The invariant at head `j` (and after each body) also says that memory outside the layout's
footprint is as at the loop's start (`MemKeep`); each block extends it by `MemKeep.trans`.

## Assumptions
None; at every world.

## References
SPEC §4 (`Triple.forCount`), §5.6. Transcribed from prototype round 4a, `Proto/Code/Loop.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-- Every state of `o` has a weaker counterpart (same scope) in `lv`. -/
def Sub (L : Layout) (o lv : Option SState) : Prop :=
  ∀ Sa, o = some Sa → ∃ S', lv = some S' ∧ S'.ns = Sa.ns ∧
    ∀ env σ V st, Inv L env Sa σ V st → Inv L env S' σ V st

/-- `Sub` is reflexive. -/
theorem Sub.refl (L : Layout) (o : Option SState) : Sub L o o :=
  fun Sa h => ⟨Sa, h, rfl, fun _ _ _ _ h => h⟩

/-- `Sub` is transitive. -/
theorem Sub.trans {L : Layout} {a b c : Option SState} (h1 : Sub L a b) (h2 : Sub L b c) : Sub L a
    c := by
  intro Sa ha
  obtain ⟨Sb, hb, hns, hi⟩ := h1 Sa ha
  obtain ⟨Sc, hc, hns', hi'⟩ := h2 Sb hb
  exact ⟨Sc, hc, hns'.trans hns, fun env σ V st h => hi' env σ V st (hi env σ V st h)⟩

/-- Both sides of a join are weakened into it. -/
theorem joinO_sub {L : Layout} {a b o : Option SState} (h : joinO L a b = .ok o) :
    Sub L a o ∧ Sub L b o := by
  refine ⟨fun Sa ha => ?_, fun Sb hb => ?_⟩
  · subst ha; exact joinO_left h
  · subst hb; exact joinO_right h

/-- **Leave states accumulated by the loop check reach its result.** -/
theorem loopChk_acc (L : Layout) (ce : AExpr) (chkB chkP : Nat → SState → Except CErr CRes) :
    ∀ k i S acc RL, loopChk L ce chkB chkP k i S acc = .ok RL → Sub L acc RL.lv := by
  intro k
  induction k with
  | zero =>
      intro i S acc RL h
      simp only [loopChk] at h
      split at h
      · cases h; exact Sub.refl L _
      · cases h
  | succ k ih =>
      intro i S acc RL h
      simp only [loopChk] at h
      split at h
      · split at h
        · split at h
          · obtain ⟨Rb, _, h⟩ := bindE_ok h
            obtain ⟨acc', hacc, h⟩ := bindE_ok h
            have hs := (joinO_sub hacc).1
            split at h
            · cases h; exact hs
            · obtain ⟨Rp, _, h⟩ := bindE_ok h
              split at h
              · cases h
              · split at h
                · cases h; exact hs
                · exact hs.trans (ih _ _ _ _ h)
          · cases h
        · cases h
      · cases h

/-- The meaning of the body block of iteration `i` at oracle `ω`. -/
def bodyRes (C : Ctx) (env : ExecEnv) (ω : Oracle) (body : Nat → List ACode) (i : Nat) (W : Vars)
    (τ : Store) : Res := blockRes W (semL C env ω (body i) W τ)

/-- One iteration at oracle `ω`. -/
def stepRes (C : Ctx) (env : ExecEnv) (ω : Oracle) (post body : Nat → List ACode) :
    Nat → Vars → Store → Res :=
  iterStep (bodyRes C env ω body) (bodyRes C env ω post)

/-- The meaning of `forN`, unfolded. -/
theorem forN_sem (C : Ctx) (env : ExecEnv) (ω : Oracle) (n : Nat) (init : List ACode) (ce : AExpr)
    (post body : Nat → List ACode) (V : Vars) (σ : Store) :
    (ACode.forN n init ce post body).sem C env ω V σ = match semL C env ω init V σ with
      | .next Vi σi => blockRes V (forIter (stepRes C env ω post body) n 0 Vi σi)
      | r => blockRes V r := by
  simp only [ACode.sem]; rfl

/-- Locality of one block's meaning. -/
theorem bodyRes_local (C : Ctx) (env : ExecEnv) (body : Nat → List ACode) (i : Nat) {b m : Nat}
    {ω ω' : Oracle} (hb : sitesL (body i) b = some m) (hag : AgreeOn b m ω ω') (W : Vars)
    (τ : Store) : bodyRes C env ω body i W τ = bodyRes C env ω' body i W τ := by
  simp only [bodyRes, (sitesL_local C (body i) b m hb).2 ω ω' hag env W τ]

open YulSemantics.SyntaxEq in
/-- **The counted loop.** Soundness of `forN n init c post body` at the world `W`, given soundness
    of `init` and of every `body i` and `post i`. Reading guide: as `Sound1`; the oracle the run
    ends at is built iteration by iteration. -/
theorem sound_forN (W : World) (C : Ctx) (n : Nat) (init : List ACode) (ce : AExpr)
    (post body : Nat → List ACode) (hinit : SoundL W C init)
    (hpost : ∀ i, SoundL W C (post i)) (hbody : ∀ i, SoundL W C (body i)) :
    Sound1 W C (.forN n init ce post body) := by
  -- Strategy: see the module header.
  intro fs S R lo hi h hsite env funs V σ st ω hω hfs hF hI
  simp only [ACode.sites] at hsite
  split at hsite
  · cases hsite
  rename_i m0 hm0
  have hlm0 := (sitesL_local C init lo m0 hm0).1
  have hm0hi := loopSites_mono C body post n 0 m0 hi hsite
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i herase
  have hsame : ∀ j < n, emitL C.OT (body j) = emitL C.OT (body 0) ∧
      emitL C.OT (post j) = emitL C.OT (post 0) := by
    have hall : ∀ x, x < n → stmtsBeq (emitL C.OT (body x)) (emitL C.OT (body 0)) = true ∧
        stmtsBeq (emitL C.OT (post x)) (emitL C.OT (post 0)) = true := by simpa using herase
    intro j hj
    exact ⟨stmtsBeq_eq _ _ (hall j hj).1, stmtsBeq_eq _ _ (hall j hj).2⟩
  obtain ⟨Ri, hRi, h⟩ := bindE_ok h
  split at h
  · exact absurd h fail_ne
  rename_i hlv
  have hlv' : Ri.lv = none := by simpa using hlv
  simp only [ACode.emit]
  let funs' : FunEnv (DG W.calls W.gas) := hoist (DG W.calls W.gas) (emitL C.OT init) :: funs
  have hF' : FunsOk C.F funs' := by simp only [funs', hoist_emitL]; exact hF.cons_nil
  -- The final post-condition.
  let Q : Vars → EvmState → Outcome → Prop := fun Ve ste o =>
    PostW W C.L env fs S.ns.length (fun ω' => (ACode.forN n init ce post body).sem C env ω' V σ)
      R lo hi ω (restoreV V Ve) ste o ∧ MemKeep C.L st.memory ste.memory
  -- The initial part: `init` runs in the loop's scope.
  let P : Vars → EvmState → Prop := fun Vi sti =>
    ∃ Si σi ω0, Ri.nx = some Si ∧ semL C env ω0 init V σ = .next Vi σi ∧ W.Adm ω0 ∧
      Keep lo m0 ω ω0 ∧ S.ns.length ≤ Si.ns.length ∧ Inv C.L env Si σi Vi sti ∧
      MemKeep C.L st.memory sti.memory
  refine TT.single (TT.forLoop (Q := fun V' st' o => PostW W C.L env fs S.ns.length
    (fun ω' => (ACode.forN n init ce post body).sem C env ω' V σ) R lo hi ω V' st' o ∧
      MemKeep C.L st.memory st'.memory) P ?_ ?_)
  · refine (hinit fs S 0 Ri lo m0 hRi hm0 env funs' V σ st ω hω hfs hF' hI).conseq ?_
    intro Vi sti oi ⟨⟨ω0, hω0, hk0, hq⟩, hm0⟩
    dsimp only at hq
    have hk0' : Keep lo hi ω ω0 := hk0.widen (Nat.le_refl _) hm0hi
    simp only [Post] at hq
    split at hq
    · rename_i Vm σm hs
      obtain ⟨rfl, rfl, Si, hSi, hle, hIi⟩ := hq
      exact Or.inl ⟨rfl, Si, σm, ω0, hSi, hs, hω0, hk0, hle, hIi, hm0⟩
    · obtain ⟨_, _, S', hS', _⟩ := hq; rw [hlv'] at hS'; cases hS'
    · rename_i hs
      refine Or.inr ⟨hq.1, ⟨ω0, hω0, hk0', ?_⟩, hm0⟩
      dsimp only
      rw [forN_sem, hs]
      exact ⟨rfl, hq.2⟩
    · rename_i w σr hs
      refine Or.inr ⟨hq.1, ⟨ω0, hω0, hk0', ?_⟩, hm0⟩
      dsimp only
      rw [forN_sem, hs]
      exact ⟨rfl, hq.2⟩
  · -- The iteration.
    rintro Vi sti ⟨Si, σi, ω0, hSi, hsi, hω0, hk0, hle, hIi, hmi⟩
    rw [hSi] at h
    obtain ⟨RL, hRL, hR⟩ := bindE_ok h
    let chkB : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (body i))
        (exitBlock T.ns)
    let chkP : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (post i))
        (exitBlock T.ns)
    let fb : Nat → Nat → Option Nat := fun i n => sitesL (body i) n
    let fp : Nat → Nat → Option Nat := fun i n => sitesL (post i) n
    have hacc := loopChk_acc C.L ce chkB chkP _ _ _ _ _ hRL
    have hV := hI.1
    -- A leave exit at any state weaker than `RL.lv` is the loop's leave exit.
    have hleave : ∀ Vb σb stb S', Sub C.L (some S') RL.lv → fs = some S'.ns →
        S'.ns.length ≤ Vb.length → Inv C.L env S' σb (Vb.drop (Vb.length - S'.ns.length)) stb →
        ∀ ω', W.Adm ω' → Keep lo hi ω ω' →
        (ACode.forN n init ce post body).sem C env ω' V σ = blockRes V (.leave Vb σb) →
        MemKeep C.L st.memory stb.memory → Q Vb stb .leave := by
      intro Vb σb stb S' hsub hfs' hle' hI' ω' hω' hk' hG hmb
      obtain ⟨S'', hS'', hns, hw⟩ := hsub S' rfl
      have hRlv : R.lv = RL.lv := by
        simp only [exitBlock] at hR; split at hR
        · cases hR; rfl
        · cases h' : exitTo S.ns _ with
          | error e => rw [h'] at hR; cases hR
          | ok _ => rw [h'] at hR; cases hR; rfl
      have hle2 : S'.ns.length ≤ V.length := by
        rw [← List.length_map (f := Prod.fst), hV]; exact hfs _ hfs'
      obtain ⟨h1, h2⟩ := restore_drop V Vb S'.ns.length hle' hle2
      refine ⟨⟨ω', hω', hk', ?_⟩, hmb⟩
      dsimp only
      rw [hG]
      refine ⟨rfl, rfl, S'', by rw [hRlv, hS''], by rw [hns]; exact hfs', by rw [hns]; exact h1, ?_⟩
      rw [hns, h2]
      exact hw _ _ _ _ hI'
    -- The invariant at head `j`, and after the body of iteration `j`.
    let IH : Nat → VEnv (DG W.calls W.gas) → EvmState → Prop := fun j Vj stj =>
      ∃ Sj acc σj b ωj, j ≤ n ∧ loopChk C.L ce chkB chkP (n - j) j Sj acc = .ok RL ∧
        loopSites fb fp (n - j) j b = some hi ∧ lo ≤ b ∧ W.Adm ωj ∧ Keep lo b ω ωj ∧
        (∀ ω', AgreeOn lo b ω' ωj → (ACode.forN n init ce post body).sem C env ω' V σ =
          blockRes V (forIter (stepRes C env ω' post body) (n - j) j Vj σj)) ∧
        Inv C.L env Sj σj Vj stj ∧ FsOk fs Sj ∧ MemKeep C.L st.memory stj.memory
    let RB : Nat → VEnv (DG W.calls W.gas) → EvmState → Prop := fun j Vb stb =>
      ∃ Sb acc' σb Rp m1 ωb, j < n ∧ chkP j Sb = .ok Rp ∧ Rp.lv = none ∧
        (match Rp.nx with
          | none => RL = ⟨none, acc'⟩
          | some Sp => loopChk C.L ce chkB chkP (n - (j + 1)) (j + 1) Sp acc' = .ok RL) ∧
        (∃ m2, fp j m1 = some m2 ∧ loopSites fb fp (n - (j + 1)) (j + 1) m2 = some hi) ∧
        lo ≤ m1 ∧ W.Adm ωb ∧ Keep lo m1 ω ωb ∧
        (∀ ω', AgreeOn lo m1 ω' ωb → (ACode.forN n init ce post body).sem C env ω' V σ =
          blockRes V (match bodyRes C env ω' post j Vb σb with
            | .next Vp σp => forIter (stepRes C env ω' post body) (n - (j + 1)) (j + 1) Vp σp
            | r => r)) ∧
        Inv C.L env Sb σb Vb stb ∧ FsOk fs Sb ∧ MemKeep C.L st.memory stb.memory
    have hfsi : FsOk fs Si := fun fns hf => Nat.le_trans (hfs fns hf) hle
    refine TT.loopN n IH RB ?_ ?_ ?_ ?_ ?_ 0 Vi sti
      ⟨Si, none, σi, m0, ω0, Nat.zero_le _, by simpa using hRL, by simpa using hsite, hlm0, hω0,
          hk0,
        fun ω' hag => by
          rw [forN_sem, (sitesL_local C init lo m0 hm0).2 ω' ω0 hag env V σ, hsi]; simp,
        hIi, hfsi, hmi⟩
    · -- the condition
      rintro j Vj stj ⟨Sj, acc, σj, _, _, hj, hchk, _, _, _, _, _, hIj, _, _⟩
      cases hk : n - j with
      | zero =>
          rw [hk] at hchk
          simp only [loopChk] at hchk
          split at hchk
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            refine ⟨_, hIj.eok funs' hc.1, ?_⟩
            rw [AExpr.stat_sound hIj.2.2.1 env σj ce _ hc.2]
            constructor
            · intro h0; exact absurd rfl h0
            · intro hlt; omega
          · cases hchk
      | succ k =>
          rw [hk] at hchk
          simp only [loopChk] at hchk
          split at hchk
          · rename_i hc
            split at hchk
            · rename_i v hv
              split at hchk
              · rename_i hv0
                refine ⟨_, hIj.eok funs' hc, ?_⟩
                rw [AExpr.stat_sound hIj.2.2.1 env σj ce _ hv]
                exact ⟨fun _ => by omega, fun _ => hv0⟩
              · cases hchk
            · cases hchk
          · cases hchk
    · rintro j Vj stj stj' ⟨Sj, acc, σj, b, ωj, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ hs
      exact ⟨Sj, acc, σj, b, ωj, h1, h2, h3, h4, h5, h6, h7, h8.same hs, h9,
        h10.trans (MemKeep.of_same hs)⟩
    · -- the body of iteration `j`
      rintro j Vj stj hj ⟨Sj, acc, σj, b, ωj, _, hchk, hls, hlob, hωj, hkj, hG, hIj, hfsj, hmj⟩
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      rw [hk] at hchk hls
      simp only [loopSites] at hls
      split at hls
      · cases hls
      rename_i m1 hm1
      split at hls
      · cases hls
      rename_i m2 hm2
      have hbm1 := (sitesL_local C (body j) b m1 hm1).1
      have hm12 := (sitesL_local C (post j) m1 m2 hm2).1
      have hm2hi := loopSites_mono C body post k (j + 1) m2 hi hls
      simp only [loopChk] at hchk
      split at hchk
      · split at hchk
        · split at hchk
          · obtain ⟨Rb, hRb, hchk⟩ := bindE_ok hchk
            obtain ⟨acc', hacc', hchk⟩ := bindE_ok hchk
            obtain ⟨Rb0, hRb0, hRbx⟩ := bindE_ok (atE_ok hRb)
            have T := block_tt W C (body j) (hbody j) hRb0 hm1 hRbx hωj hfsj hF' hIj
            rw [(hsame j hj).1] at T
            refine T.conseq ?_
            intro Vb stb o ⟨⟨ω1, hω1, hk1, hq⟩, hmf1⟩
            have hmb := hmj.trans hmf1
            dsimp only at hq
            have hag1 : AgreeOn lo b ω1 ωj := Keep.agree hk1
            have hkk : Keep lo m1 ω ω1 := Keep.trans hkj hk1 hlob hbm1
            have hkh : Keep lo hi ω ω1 := hkk.widen (Nat.le_refl _) (by omega)
            have hG1 := hG ω1 hag1
            rw [hk] at hG1
            simp only [forIter, stepRes, iterStep] at hG1
            simp only [Post] at hq
            split at hq
            · rename_i Vm σm hs
              obtain ⟨rfl, rfl, Sb, hSb, hle', hIb⟩ := hq
              rw [hSb] at hchk
              obtain ⟨Rp, hRp, hchk⟩ := bindE_ok hchk
              split at hchk
              · cases hchk
              rename_i hplv
              refine ⟨Sb, acc', σm, Rp, m1, ω1, hj, atE_ok hRp, by simpa using hplv, ?_,
                ⟨m2, hm2, by rw [show n - (j + 1) = k by omega]; exact hls⟩, by omega, hω1, hkk,
                fun ω' hag => ?_, hIb, fun fns hf => Nat.le_trans (hfsj fns hf) hle', hmb⟩
              · split at hchk
                · rename_i hpn; rw [hpn]; cases hchk; rfl
                · rename_i Sp hpn; rw [hpn]; rw [show n - (j + 1) = k by omega]; exact hchk
              · have hagj : AgreeOn lo b ω' ωj := fun s h1 h2 =>
                  (hag s h1 (by omega)).trans (hag1 s h1 h2)
                have hb' : bodyRes C env ω' body j Vj σj = .next Vb σm :=
                  (bodyRes_local C env body j hm1 (hag.sub hlob (Nat.le_refl _)) Vj σj).trans hs
                rw [hG ω' hagj, hk, show n - (j + 1) = k by omega]
                simp only [forIter, stepRes, iterStep, hb']
                rfl
            · rename_i Vm σm hs
              obtain ⟨rfl, rfl, S', hS', hfs', hle', hI'⟩ := hq
              have hrest : Sub C.L acc' RL.lv := by
                split at hchk
                · cases hchk; exact Sub.refl _ _
                · obtain ⟨Rp, _, hchk⟩ := bindE_ok hchk
                  split at hchk
                  · cases hchk
                  · split at hchk
                    · cases hchk; exact Sub.refl _ _
                    · exact loopChk_acc C.L ce chkB chkP _ _ _ _ _ hchk
              have hsub : Sub C.L (some S') RL.lv := by
                rw [← hS']; exact (joinO_sub hacc').2.trans hrest
              refine hleave Vb σm stb S' hsub hfs' hle' hI' ω1 hω1 hkh ?_ hmb
              rw [hG1]
              simp only [bodyRes] at hs ⊢
              rw [hs]
            · rename_i hs
              obtain ⟨rfl, hrej⟩ := hq
              refine ⟨⟨ω1, hω1, hkh, ?_⟩, hmb⟩
              dsimp only
              rw [hG1]
              simp only [bodyRes] at hs ⊢
              rw [hs]
              exact ⟨rfl, hrej⟩
            · rename_i w σr hs
              have ho := hq.1
              subst ho
              refine ⟨⟨ω1, hω1, hkh, ?_⟩, hmb⟩
              dsimp only
              rw [hG1]
              simp only [bodyRes] at hs ⊢
              rw [hs]
              exact hq
          · cases hchk
        · cases hchk
      · cases hchk
    · -- the post block of iteration `j`
      rintro j Vb stb _ ⟨Sb, acc', σb, Rp, m1, ωb, hj, hRp, hplv, hrest, ⟨m2, hm2, hls⟩, hlo1, hωb,
        hkb, hG, hIb, hfsb, hmb⟩
      have hm12 := (sitesL_local C (post j) m1 m2 hm2).1
      have hm2hi := loopSites_mono C body post _ (j + 1) m2 hi hls
      obtain ⟨Rp0, hRp0, hRpx⟩ := bindE_ok hRp
      have T := block_tt W C (post j) (hpost j) hRp0 hm2 hRpx hωb hfsb hF' hIb
      rw [(hsame j hj).2] at T
      refine T.conseq ?_
      intro Vp stp o ⟨⟨ω2, hω2, hk2, hq⟩, hm2'⟩
      have hmp := hmb.trans hm2'
      dsimp only at hq
      have hag2 : AgreeOn lo m1 ω2 ωb := Keep.agree hk2
      have hkk : Keep lo m2 ω ω2 := Keep.trans hkb hk2 hlo1 hm12
      have hG2 := hG ω2 hag2
      simp only [Post] at hq
      split at hq
      · rename_i Vm σm hs
        obtain ⟨rfl, rfl, Sp, hSp, hle', hIp⟩ := hq
        rw [hSp] at hrest
        refine ⟨Sp, acc', σm, m2, ω2, by omega, hrest, hls, by omega, hω2, hkk, fun ω' hag => ?_,
            hIp,
          fun fns hf => Nat.le_trans (hfsb fns hf) hle', hmp⟩
        have hagb : AgreeOn lo m1 ω' ωb := fun s h1 h2 =>
          (hag s h1 (by omega)).trans (hag2 s h1 h2)
        have hp' : bodyRes C env ω' post j Vb σb = .next Vp σm :=
          (bodyRes_local C env post j hm2 (hag.sub hlo1 (Nat.le_refl _)) Vb σb).trans hs
        rw [hG ω' hagb, hp']
      · obtain ⟨_, _, S', hS', _⟩ := hq; rw [hplv] at hS'; cases hS'
      · rename_i hs
        obtain ⟨rfl, hrej⟩ := hq
        refine ⟨⟨ω2, hω2, hkk.widen (Nat.le_refl _) hm2hi, ?_⟩, hmp⟩
        dsimp only
        rw [hG2]
        simp only [bodyRes] at hs ⊢
        rw [hs]
        exact ⟨rfl, hrej⟩
      · rename_i w σr hs
        have ho := hq.1
        subst ho
        refine ⟨⟨ω2, hω2, hkk.widen (Nat.le_refl _) hm2hi, ?_⟩, hmp⟩
        dsimp only
        rw [hG2]
        simp only [bodyRes] at hs ⊢
        rw [hs]
        exact hq
    · -- the exit
      rintro j Vj stj ⟨Sj, acc, σj, b, ωj, hj, hchk, hls, _, hωj, hkj, hG, hIj, _, hmj⟩ hnlt
      have hjn : n - j = 0 := by omega
      rw [hjn] at hchk hls
      simp only [loopSites, Option.some.injEq] at hls
      subst hls
      simp only [loopChk] at hchk
      split at hchk
      · cases hchk
        simp only [exitBlock] at hR
        cases he : exitTo S.ns Sj with
        | error e => rw [he] at hR; cases hR
        | ok S'' =>
            rw [he] at hR; cases hR
            obtain ⟨hns, hinv⟩ := exitTo_inv he hV hIj
            refine ⟨⟨ωj, hωj, hkj, ?_⟩, hmj⟩
            dsimp only
            rw [hG ωj (fun _ _ _ => rfl), hjn]
            exact ⟨rfl, rfl, S'', rfl, by rw [hns]; exact Nat.le_refl _, hinv⟩
      · cases hchk

end Midfall.Proofs.Lowering
