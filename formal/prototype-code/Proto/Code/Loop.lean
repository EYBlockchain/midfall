import Proto.Code.Stmt

/-!
# Proto.Code.Loop: soundness of the counted loop `forN`

## Purpose
The `forN` case of the soundness theorem: `for { init } c { post } { body }` with the per-iteration
annotated bodies `body i` / `post i`, the static states of the iterations computed by the checker
itself (`loopChk`), and a meaning that runs exactly `n` iterations without evaluating the
condition.

## Main definitions
* `Sub L o lv`: every state in `o` is weakened into `lv` (leave exits accumulate by joins).

## Main statements
* `loopChk_acc`: leave states accumulated by the loop check end up in its result.
* `sound_forN`: the case of the main theorem.

## Proof strategy
`TT.forLoop` (init, then the iteration) and `TT.loopN` (counted iteration) of `Proto.Code.Run`.
The invariant at head `j` says: the loop check from `j` (with the remaining count `n - j`)
succeeds with the same final result, the global meaning equals the meaning of the remaining
iterations from the current variables and store, and the representation invariant holds at the
check's head state. One iteration is `block_tt` for `body j` (whose erasure is `body 0`'s) and
for `post j`. The condition's value is its static value (`stat_sound`): non-zero while `j < n`,
zero at `j = n`.

## Assumptions
None; for every call relation and gas oracle.

## References
SPEC §4 (`Triple.forCount`), §5.6.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- Every state of `o` has a weaker counterpart (same scope) in `lv`. -/
def Sub (L : Layout) (o lv : Option SState) : Prop :=
  ∀ Sa, o = some Sa → ∃ S', lv = some S' ∧ S'.ns = Sa.ns ∧
    ∀ env σ V st, Inv L env Sa σ V st → Inv L env S' σ V st

/-- `Sub` is reflexive. -/
theorem Sub.refl (L : Layout) (o : Option SState) : Sub L o o :=
  fun Sa h => ⟨Sa, h, rfl, fun _ _ _ _ h => h⟩

/-- `Sub` is transitive. -/
theorem Sub.trans {L : Layout} {a b c : Option SState} (h1 : Sub L a b) (h2 : Sub L b c) : Sub L a c := by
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

section
variable {c : ExternalCalls} {g : ExternalGas}

open YulSemantics.SyntaxEq in
/-- **The counted loop.** Soundness of `forN n init c post body`, given soundness of `init` and of
    every `body i` and `post i`. -/
theorem sound_forN (C : Ctx) (n : Nat) (init : List ACode) (ce : AExpr)
    (post body : Nat → List ACode) (hinit : SoundL (c := c) (g := g) C init)
    (hpost : ∀ i, SoundL (c := c) (g := g) C (post i)) (hbody : ∀ i, SoundL (c := c) (g := g) C (body i)) :
    Sound1 (c := c) (g := g) C (.forN n init ce post body) := by
  -- Strategy: see the module header.
  intro fs S R h env funs V σ st hfs hF hI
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
  simp only [ACode.emit, ACode.sem]
  let funs' : FunEnv (DG c g) := hoist (DG c g) (emitL C.OT init) :: funs
  have hF' : FunsOk C.F funs' := by simp only [funs', hoist_emitL]; exact hF.cons_nil
  -- The initial part: `init` runs in the loop's scope.
  let P : Vars → EvmState → Prop := fun Vi sti =>
    ∃ Si σi, Ri.nx = some Si ∧ semL C env init V σ = .next Vi σi ∧
      S.ns.length ≤ Si.ns.length ∧ Inv C.L env Si σi Vi sti
  refine TT.single (TT.forLoop P ?_ ?_)
  · refine (hinit fs S 0 Ri hRi env funs' V σ st hfs hF' hI).conseq ?_
    intro Vi sti oi hq
    simp only [Post] at hq
    split at hq
    · rename_i Vm σm hs
      obtain ⟨rfl, rfl, Si, hSi, hle, hIi⟩ := hq
      exact Or.inl ⟨rfl, Si, σm, hSi, hs, hle, hIi⟩
    · obtain ⟨_, _, S', hS', _⟩ := hq; rw [hlv'] at hS'; cases hS'
    · rename_i hs
      refine Or.inr ⟨hq.1, ?_⟩
      simp only [hs]
      exact ⟨rfl, hq.2⟩
  · -- The iteration.
    rintro Vi sti ⟨Si, σi, hSi, hsi, hle, hIi⟩
    rw [hSi] at h
    obtain ⟨RL, hRL, hR⟩ := bindE_ok h
    simp only [hsi]
    let bodyR : Nat → Vars → Store → Res := fun i W τ => blockRes W (semL C env (body i) W τ)
    let postR : Nat → Vars → Store → Res := fun i W τ => blockRes W (semL C env (post i) W τ)
    let step := iterStep bodyR postR
    let G := forIter step n 0 Vi σi
    let chkB : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (body i)) (exitBlock T.ns)
    let chkP : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (post i)) (exitBlock T.ns)
    have hacc := loopChk_acc C.L ce chkB chkP _ _ _ _ _ hRL
    -- The final post-condition, as seen by the iteration.
    let Q : Vars → EvmState → Outcome → Prop := fun Ve ste o =>
      Post C.L env fs S.ns.length (blockRes V G) R (restoreV V Ve) ste o
    have hV := hI.1
    -- A leave exit at any state weaker than `RL.lv` is the loop's leave exit.
    have hleave : ∀ Vb σb stb S', Sub C.L (some S') RL.lv → fs = some S'.ns →
        S'.ns.length ≤ Vb.length → Inv C.L env S' σb (Vb.drop (Vb.length - S'.ns.length)) stb →
        G = .leave Vb σb → Q Vb stb .leave := by
      intro Vb σb stb S' hsub hfs' hle' hI' hG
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
      simp only [Q, hG, blockRes]
      refine ⟨rfl, rfl, S'', by rw [hRlv, hS''], by rw [hns]; exact hfs', by rw [hns]; exact h1, ?_⟩
      rw [hns, h2]
      exact hw _ _ _ _ hI'
    -- The invariant at head `j`, and after the body of iteration `j`.
    let IH : Nat → VEnv (DG c g) → EvmState → Prop := fun j Vj stj =>
      ∃ Sj acc σj, j ≤ n ∧ loopChk C.L ce chkB chkP (n - j) j Sj acc = .ok RL ∧
        G = forIter step (n - j) j Vj σj ∧ Inv C.L env Sj σj Vj stj ∧ FsOk fs Sj
    let RB : Nat → VEnv (DG c g) → EvmState → Prop := fun j Vb stb =>
      ∃ Sb acc' σb Rp, j < n ∧ chkP j Sb = .ok Rp ∧ Rp.lv = none ∧
        (match Rp.nx with
          | none => RL = ⟨none, acc'⟩
          | some Sp => loopChk C.L ce chkB chkP (n - (j + 1)) (j + 1) Sp acc' = .ok RL) ∧
        G = (match postR j Vb σb with
          | .next Vp σp => forIter step (n - (j + 1)) (j + 1) Vp σp
          | r => r) ∧
        Inv C.L env Sb σb Vb stb ∧ FsOk fs Sb
    have hfsi : FsOk fs Si := fun fns hf => Nat.le_trans (hfs fns hf) hle
    refine TT.loopN n IH RB ?_ ?_ ?_ ?_ ?_ 0 Vi sti
      ⟨Si, none, σi, Nat.zero_le _, by simpa using hRL, by simp [G], hIi, hfsi⟩
    · -- the condition
      rintro j Vj stj ⟨Sj, acc, σj, hj, hchk, _, hIj, _⟩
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
    · rintro j Vj stj stj' ⟨Sj, acc, σj, h1, h2, h3, h4, h5⟩ hs
      exact ⟨Sj, acc, σj, h1, h2, h3, h4.same hs, h5⟩
    · -- the body of iteration `j`
      rintro j Vj stj hj ⟨Sj, acc, σj, _, hchk, hG, hIj, hfsj⟩
      obtain ⟨k, hk⟩ : ∃ k, n - j = k + 1 := ⟨n - j - 1, by omega⟩
      rw [hk] at hchk hG
      simp only [loopChk] at hchk
      split at hchk
      · split at hchk
        · split at hchk
          · obtain ⟨Rb, hRb, hchk⟩ := bindE_ok hchk
            obtain ⟨acc', hacc', hchk⟩ := bindE_ok hchk
            obtain ⟨Rb0, hRb0, hRbx⟩ := bindE_ok (atE_ok hRb)
            have T := block_tt C (body j) (hbody j) hRb0 hRbx hfsj hF' hIj
            rw [(hsame j hj).1] at T
            refine T.conseq ?_
            intro Vb stb o hq
            simp only [Post] at hq
            simp only [forIter, step, iterStep] at hG
            split at hq
            · rename_i Vm σm hs
              obtain ⟨rfl, rfl, Sb, hSb, hle', hIb⟩ := hq
              rw [hSb] at hchk
              obtain ⟨Rp, hRp, hchk⟩ := bindE_ok hchk
              split at hchk
              · cases hchk
              rename_i hplv
              refine ⟨Sb, acc', σm, Rp, hj, atE_ok hRp, by simpa using hplv, ?_, ?_, hIb,
                fun fns hf => Nat.le_trans (hfsj fns hf) hle'⟩
              · split at hchk
                · rename_i hpn; rw [hpn]; cases hchk; rfl
                · rename_i Sp hpn; rw [hpn]; rw [show n - (j + 1) = k by omega]; exact hchk
              · simp only [bodyR] at hG; rw [hs] at hG
                (rw [hG, show n - (j + 1) = k by omega]) <;> rfl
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
              refine hleave Vb σm stb S' hsub hfs' hle' hI' ?_
              simp only [bodyR] at hG; rw [hs] at hG; exact hG
            · rename_i hs
              obtain ⟨rfl, hrej⟩ := hq
              show Q _ _ .halt
              simp only [bodyR] at hG; rw [hs] at hG
              simp only [Q, hG, blockRes]
              exact ⟨rfl, hrej⟩
          · cases hchk
        · cases hchk
      · cases hchk
    · -- the post block of iteration `j`
      rintro j Vb stb _ ⟨Sb, acc', σb, Rp, hj, hRp, hplv, hrest, hG, hIb, hfsb⟩
      obtain ⟨Rp0, hRp0, hRpx⟩ := bindE_ok hRp
      have T := block_tt C (post j) (hpost j) hRp0 hRpx hfsb hF' hIb
      rw [(hsame j hj).2] at T
      refine T.conseq ?_
      intro Vp stp o hq
      simp only [Post] at hq
      split at hq
      · rename_i Vm σm hs
        obtain ⟨rfl, rfl, Sp, hSp, hle', hIp⟩ := hq
        rw [hSp] at hrest
        simp only [postR] at hG; rw [hs] at hG
        exact ⟨Sp, acc', σm, by omega, hrest, hG, hIp, fun fns hf => Nat.le_trans (hfsb fns hf) hle'⟩
      · obtain ⟨_, _, S', hS', _⟩ := hq; rw [hplv] at hS'; cases hS'
      · rename_i hs
        obtain ⟨rfl, hrej⟩ := hq
        show Q _ _ .halt
        simp only [postR] at hG; rw [hs] at hG
        simp only [Q, hG, blockRes]
        exact ⟨rfl, hrej⟩
    · -- the exit
      rintro j Vj stj ⟨Sj, acc, σj, hj, hchk, hG, hIj, _⟩ hnlt
      have hjn : n - j = 0 := by omega
      rw [hjn] at hchk hG
      simp only [loopChk] at hchk
      split at hchk
      · cases hchk
        simp only [exitBlock] at hR
        cases he : exitTo S.ns Sj with
        | error e => rw [he] at hR; cases hR
        | ok S'' =>
            rw [he] at hR; cases hR
            obtain ⟨hns, hinv⟩ := exitTo_inv he hV hIj
            show Post C.L env fs S.ns.length (blockRes V G) _ (restoreV V Vj) stj .normal
            rw [hG]
            exact ⟨rfl, rfl, S'', rfl, by rw [hns]; exact Nat.le_refl _, hinv⟩
      · cases hchk

end
end Proto.AC
