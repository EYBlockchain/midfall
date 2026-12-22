import Midfall.Proofs.Lowering.Sound

/-!
# Midfall.Proofs.Lowering.MayFail: the ghost cell and failure monotonicity of any checked program

## Purpose
SPEC §3.3's `failure_monotone`, for every program the check accepts, with no code-specific lemma: if
a run in the may-fail world returns, then in the ordinary world every run returns the same bytes,
and one exists. Round 2 proved this per block (`Proto.Call.*`) from a hand-written "divergence"
analysis; here it follows from the merged soundness theorem and one induction on the meaning (Lemma
A), because the check's flag discipline (Lemma B, carried in `Inv` as `FlagInv`,
`Midfall.Proofs.Lowering.Inv`) makes every `return` happen with the failure ghost at 0.

## Main definitions
* `OracleLe ω1 ω2`: `ω1` answers as `ω2` or fails, at every site (a choice of failing sites is below
  the ordinary oracle: `chosen_le`).
* `Clean r`: the result carries the failure ghost at 0 (and is not a rejection).
* `GhostSet r`: the result carries the failure ghost not 0 (or is a rejection).
* `OGhost OT`: the hand-proved blocks never reset the ghost (vacuous for an empty table).

## Main statements
* `ghost_sticky`: once a call has failed, the ghost stays set (the meaning never resets it).
* `mono_sem` / `mono_semL` (**Lemma A**): if the meaning at `ω1 ⊑ ω2` ends clean, it ends the same
  at `ω2`.
* `failure_monotone_of_checkG`: the theorem above, at any gas oracle of the ordinary world;
  `failure_monotone_of_check` (gas a function of the state) and `failure_monotone_of_check_any`
  (gas any word, the dialects of `Midfall.Spec.Contract.Accepts`) are its instances.

## Proof strategy
`ghost_sticky`: structural induction; the ghost is a store slot only a failing `callFlag` writes.
Lemma A: structural induction; a clean end means every call on the path was answered (a failed
`callRevert` rejects, a failed `callFlag` sets the ghost, which `ghost_sticky` keeps until the end),
and an answer of `ω1` is `ω2`'s. "Divergence" of the design is thus replaced by "failure", which is
enough: `Oracle.chosen P c` differs from `P` only by failing. The main theorem: may-fail soundness
(all runs) gives a choice `c` whose meaning returns, with the ghost at 0 (the check only accepts
`return` on a clean path); Lemma A moves it to the ordinary oracle; ordinary soundness (both halves)
gives the ordinary runs.

## Assumptions
`OGhost C.OT` for the hand-proved blocks; the opaque contracts in both worlds.

## References
SPEC §3.3 (`failure_monotone`); round 2's `Proto.Call.Spec` (`failure_monotone` per block).
Transcribed from prototype round 4a, `Proto/Code/Mono.lean` (its oracle order `OLe` is renamed
`OracleLe`: `OLe` is the order on optional static states of `Midfall.Proofs.Coverage.Mono`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-- `ω1` answers as `ω2` or fails, at every site and request. -/
def OracleLe (ω1 ω2 : Oracle) : Prop := ∀ s a i, ω1 s a i = none ∨ ω1 s a i = ω2 s a i

/-- A choice of failing sites is below the ordinary oracle. -/
theorem chosen_le (P : Precompiles) (c : Nat → Bool) : OracleLe (Oracle.chosen P c)
    (Oracle.ordinary P) := by
  intro s a i
  simp only [Oracle.chosen, Oracle.ordinary]
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The result ends with the failure ghost at 0 (a rejection is never clean). -/
def Clean : Res → Prop
  | .next _ σ | .leave _ σ | .returned _ σ => σ ghost = 0
  | .reject => False

/-- The result ends with the failure ghost set (or rejects). -/
def GhostSet : Res → Prop
  | .next _ σ | .leave _ σ | .returned _ σ => σ ghost ≠ 0
  | .reject => True

/-- **The hand-proved blocks never reset the ghost.** -/
def OGhost (OT : OTable) : Prop :=
  ∀ id e, OT id = some e → ∀ env V σ, σ ghost ≠ 0 → GhostSet (e.sem env V σ)

/-- An empty table resets nothing. -/
theorem OGhost.empty : OGhost (fun _ => none) := fun _ _ h => by cases h

/-- A clean result is not ghost-set. -/
theorem Clean.not_set {r : Res} (h : Clean r) (h' : GhostSet r) : False := by
  cases r <;> simp_all [Clean, GhostSet]

/-- `blockRes` keeps the ghost. -/
theorem GhostSet.block {V : Vars} {r : Res} (h : GhostSet r) : GhostSet (blockRes V r) := by
  cases r <;> exact h

/-- `blockRes` keeps cleanliness. -/
theorem Clean.of_block {V : Vars} {r : Res} (h : Clean (blockRes V r)) : Clean r := by
  cases r <;> exact h

/-- Iterations keep the ghost. -/
theorem GhostSet.forIter (step : Nat → Vars → Store → Res)
    (hs : ∀ i V σ, σ ghost ≠ 0 → GhostSet (step i V σ)) :
    ∀ k i V σ, σ ghost ≠ 0 → GhostSet (forIter step k i V σ) := by
  intro k
  induction k with
  | zero => intro i V σ h; exact h
  | succ k ih =>
      intro i V σ h
      simp only [Midfall.Ir.forIter]
      have := hs i V σ h
      cases he : step i V σ with
      | next V' σ' => rw [he] at this; exact ih _ _ _ this
      | _ => rw [he] at this; exact this

/-- One iteration keeps the ghost. -/
theorem GhostSet.iterStep (b p : Nat → Vars → Store → Res)
    (hb : ∀ i V σ, σ ghost ≠ 0 → GhostSet (b i V σ)) (hp : ∀ i V σ,
        σ ghost ≠ 0 → GhostSet (p i V σ)) :
    ∀ i V σ, σ ghost ≠ 0 → GhostSet (iterStep b p i V σ) := by
  intro i V σ h
  simp only [Midfall.Ir.iterStep]
  have := hb i V σ h
  cases he : b i V σ with
  | next V' σ' => rw [he] at this; exact hp _ _ _ this
  | _ => rw [he] at this; exact this

mutual
/-- **The ghost is sticky**: from a store whose ghost is set, every result keeps it set (or
    rejects). -/
theorem ghost_sticky (C : Ctx) (env : ExecEnv) (ω : Oracle) (hG : OGhost C.OT) :
    (x : ACode) → ∀ V σ, σ ghost ≠ 0 → GhostSet (x.sem C env ω V σ)
  | .letE _ _, _, _, h | .assign _ _, _, _, h => h
  | .store _ r i _, _, _, h => by
      show (Store.set _ _ _) ghost ≠ 0
      simpa [Store.set, ghost_ne_mem] using h
  | .copyCd .., _, _, h | .copyM .., _, _, h => h
  | .revert0, _, _, _ => trivial
  | .block b, V, σ, h => (ghost_stickyL C env ω hG b V σ h).block
  | .ifNZ c b, V, σ, h => by
      simp only [ACode.sem]
      split
      · exact (ghost_stickyL C env ω hG b V σ h).block
      · exact h
  | .forN n init _ post body, V, σ, h => by
      simp only [ACode.sem]
      have hi := ghost_stickyL C env ω hG init V σ h
      split
      · rename_i Vi σi he
        rw [he] at hi
        exact (GhostSet.forIter _ (GhostSet.iterStep _ _
          (fun i W τ hτ => (ghost_stickyL C env ω hG (body i) W τ hτ).block)
          (fun i W τ hτ => (ghost_stickyL C env ω hG (post i) W τ hτ).block)) n 0 Vi σi hi).block
      · rename_i r _
        exact hi.block
  | .call decl rets f args inst, V, σ, h => by
      simp only [ACode.sem]
      split
      · trivial
      · rename_i sig _
        have hb := (ghost_stickyL C env ω hG inst (fnEnv sig (args.map (AExpr.eval env V σ))) σ
            h).block
          (V := fnEnv sig (args.map (AExpr.eval env V σ)))
        split
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · trivial
        · rename_i w σ' he; rw [he] at hb; exact hb
  | .leave, _, _, h => h
  | .opaque id, V, σ, h => by
      simp only [ACode.sem]
      split
      · rename_i e he; exact hG id e he env V σ h
      · trivial
  | .callRevert s io, V, σ, h => by
      simp only [ACode.sem]
      split
      · trivial
      · split
        · exact h
        · trivial
  | .callFlag s x io, V, σ, h => by
      simp only [ACode.sem]
      split
      · show (Store.set _ _ _) ghost ≠ 0
        simp [Store.set]
      · exact h
  | .ret .., _, _, h => h
  | .switch e n key arm, V, σ, h => by
      simp only [ACode.sem]
      exact (ghost_stickyL C env ω hG (arm (selSw n key (e.eval env V σ))) V σ h).block
  | .codeCopy .., V, σ, h => by
      simp only [ACode.sem]
      split <;> exact h
/-- The ghost is sticky (a list). -/
theorem ghost_stickyL (C : Ctx) (env : ExecEnv) (ω : Oracle) (hG : OGhost C.OT) :
    (cs : List ACode) → ∀ V σ, σ ghost ≠ 0 → GhostSet (semL C env ω cs V σ)
  | [], _, _, h => h
  | c :: cs, V, σ, h => by
      simp only [semL]
      have hc := ghost_sticky C env ω hG c V σ h
      cases he : c.sem C env ω V σ with
      | next V' σ' => rw [he] at hc; exact ghost_stickyL C env ω hG cs V' σ' hc
      | _ => rw [he] at hc; exact hc
end

/-- A clean result came from a store whose ghost was 0. -/
theorem clean_start {C : Ctx} {env : ExecEnv} {ω : Oracle} (hG : OGhost C.OT) {cs : List ACode}
    {V : Vars} {σ : Store} (h : Clean (semL C env ω cs V σ)) : σ ghost = 0 :=
  Classical.byContradiction fun h' => h.not_set (ghost_stickyL C env ω hG cs V σ h')

/-- Lemma A for iterations. -/
theorem mono_forIter (s1 s2 : Nat → Vars → Store → Res)
    (hsticky : ∀ i V σ, σ ghost ≠ 0 → GhostSet (s1 i V σ))
    (hs : ∀ i V σ, Clean (s1 i V σ) → s2 i V σ = s1 i V σ) :
    ∀ k i V σ, Clean (forIter s1 k i V σ) → forIter s2 k i V σ = forIter s1 k i V σ := by
  intro k
  induction k with
  | zero => intro i V σ _; rfl
  | succ k ih =>
      intro i V σ h
      simp only [Midfall.Ir.forIter] at h ⊢
      cases he : s1 i V σ with
      | next V' σ' =>
          rw [he] at h
          have hc : Clean (s1 i V σ) := by
            rw [he]
            exact Classical.byContradiction fun h' =>
              h.not_set (GhostSet.forIter s1 hsticky k (i + 1) V' σ' h')
          rw [hs i V σ hc, he]
          exact ih _ _ _ h
      | _ => rw [he] at h; rw [hs i V σ (by rw [he]; exact h), he]

/-- Lemma A for one iteration. -/
theorem mono_iterStep (b1 b2 p1 p2 : Nat → Vars → Store → Res)
    (hpst : ∀ i V σ, σ ghost ≠ 0 → GhostSet (p1 i V σ))
    (hb : ∀ i V σ, Clean (b1 i V σ) → b2 i V σ = b1 i V σ)
    (hp : ∀ i V σ, Clean (p1 i V σ) → p2 i V σ = p1 i V σ) :
    ∀ i V σ, Clean (iterStep b1 p1 i V σ) → iterStep b2 p2 i V σ = iterStep b1 p1 i V σ := by
  intro i V σ h
  simp only [Midfall.Ir.iterStep] at h ⊢
  cases he : b1 i V σ with
  | next V' σ' =>
      rw [he] at h
      have hc : Clean (b1 i V σ) := by
        rw [he]
        exact Classical.byContradiction fun h' => h.not_set (hpst i V' σ' h')
      rw [hb i V σ hc, he]
      exact hp _ _ _ h
  | _ => rw [he] at h; rw [hb i V σ (by rw [he]; exact h), he]

mutual
/-- **Lemma A** (one statement). Reading guide:
    * Statement: if `ω1` answers as `ω2` or fails at every site, and the meaning of `x` at `ω1` ends
      clean (failure ghost 0, not a rejection), the meaning at `ω2` is the same.
    * Why `OGhost`: a hand-proved block must not reset the ghost, or a failure could be hidden.
    * It does not say anything about a result that is not clean. -/
theorem mono_sem (C : Ctx) (env : ExecEnv) {ω1 ω2 : Oracle} (hle : OracleLe ω1 ω2) (hG : OGhost
    C.OT) :
    (x : ACode) → ∀ V σ, Clean (x.sem C env ω1 V σ) → x.sem C env ω2 V σ = x.sem C env ω1 V σ
  | .letE .., _, _, _ | .assign .., _, _, _ | .store .., _, _, _ | .copyCd .., _, _, _
  | .copyM .., _, _, _ | .revert0, _, _, _ | .leave, _, _, _ | .opaque _, _, _, _
  | .ret .., _, _, _ | .codeCopy .., _, _, _ => rfl
  | .switch e n key arm, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      rw [mono_semL C env hle hG _ V σ h.of_block]
  | .block b, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      rw [mono_semL C env hle hG b V σ h.of_block]
  | .ifNZ c b, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      split
      · rename_i hc
        rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
        rw [mono_semL C env hle hG b V σ h.of_block]
      · rfl
  | .forN n init _ post body, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      cases he : semL C env ω1 init V σ with
      | next Vi σi =>
          rw [he] at h
          have hsticky := GhostSet.iterStep (fun i W τ => blockRes W (semL C env ω1 (body i) W τ))
            (fun i W τ => blockRes W (semL C env ω1 (post i) W τ))
            (fun i W τ hτ => (ghost_stickyL C env ω1 hG (body i) W τ hτ).block)
            (fun i W τ hτ => (ghost_stickyL C env ω1 hG (post i) W τ hτ).block)
          have hci : Clean (semL C env ω1 init V σ) := by
            rw [he]
            exact Classical.byContradiction fun h' =>
              h.of_block.not_set (GhostSet.forIter _ hsticky n 0 Vi σi h')
          rw [mono_semL C env hle hG init V σ hci, he]
          simp only
          rw [mono_forIter _ _ hsticky (mono_iterStep _ _ _ _
            (fun i W τ hτ => (ghost_stickyL C env ω1 hG (post i) W τ hτ).block (V := W))
            (fun i W τ hc => by
              show blockRes W _ = blockRes W _
              rw [mono_semL C env hle hG (body i) W τ hc.of_block])
            (fun i W τ hc => by
              show blockRes W _ = blockRes W _
              rw [mono_semL C env hle hG (post i) W τ hc.of_block]))
            n 0 Vi σi h.of_block]
      | _ =>
          rw [he] at h
          rw [mono_semL C env hle hG init V σ (by rw [he]; exact h.of_block), he]
  | .call decl rets f args inst, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      split
      · rfl
      · rename_i sig hsig
        rw [hsig] at h
        simp only at h ⊢
        have key : Clean (semL C env ω1 inst (fnEnv sig (args.map (AExpr.eval env V σ))) σ) := by
          apply Clean.of_block (V := fnEnv sig (args.map (AExpr.eval env V σ)))
          revert h
          cases blockRes (fnEnv sig (args.map (AExpr.eval env V σ)))
            (semL C env ω1 inst (fnEnv sig (args.map (AExpr.eval env V σ))) σ) with
          | next _ _ => exact id
          | «leave» _ _ => exact id
          | reject => exact id
          | returned _ _ => exact id
        rw [mono_semL C env hle hG inst _ σ key]
  | .callRevert s io, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      rcases hle s (BitVec.ofNat 256 io.addr) (io.input σ) with h0 | h0
      · rw [h0] at h; exact absurd h id
      · rw [h0]
  | .callFlag s x io, V, σ, h => by
      simp only [ACode.sem] at h ⊢
      rcases hle s (BitVec.ofNat 256 io.addr) (io.input σ) with h0 | h0
      · rw [h0] at h
        exact absurd h (by simp [Clean, Store.set])
      · rw [h0]
/-- **Lemma A** (a list). -/
theorem mono_semL (C : Ctx) (env : ExecEnv) {ω1 ω2 : Oracle} (hle : OracleLe ω1 ω2) (hG : OGhost
    C.OT) :
    (cs : List ACode) → ∀ V σ,
        Clean (semL C env ω1 cs V σ) → semL C env ω2 cs V σ = semL C env ω1 cs V σ
  | [], _, _, _ => rfl
  | c :: cs, V, σ, h => by
      simp only [semL] at h ⊢
      cases he : c.sem C env ω1 V σ with
      | next V' σ' =>
          rw [he] at h
          have hc : Clean (c.sem C env ω1 V σ) := by
            rw [he]; exact clean_start hG h
          rw [mono_sem C env hle hG c V σ hc, he]
          exact mono_semL C env hle hG cs V' σ' h
      | _ =>
          rw [he] at h
          rw [mono_sem C env hle hG c V σ (by rw [he]; exact h), he]
end

/-- **Failure monotonicity for every checked program, at any gas oracle of the ordinary world.**
    Reading guide:
    * Statement: if the check accepts `p` and a run of its printed Yul in the may-fail world (every
      precompile call may fail, `gas()` any word) halts returning the bytes `d`, then every run in
      the ordinary world (calls answer as `P`, `gas()` reports what `G` allows) halts returning
      `d`, and one does.
    * Hypotheses: `h`, `hs`: the check and the site pass accept `p`; `hOmf`, `hOord`: the opaque
      contracts in the two worlds, `hG`: they never reset the ghost (all vacuous for an empty
      table); `hFmf`, `hFo`: the helpers are declared in both function environments; `hI`: the start
      state is described by `S`.
    * It does not say anything about a may-fail run that reverts (calls may fail; the ordinary run
      may then succeed: that is the point of the may-fail world), nor about outcomes other than
      `return` (only outcomes are compared, not states).
    * `hGas`: `gas()` has an answer in every state of the ordinary world (`holds_ordinaryG`).
    * Used by `failure_monotone_of_check` and `failure_monotone_of_check_any`. -/
theorem failure_monotone_of_checkG (P : Precompiles) (G : ExternalGas)
    (hGas : ∀ st, ∃ w, G.Gas st w) (C : Ctx) (hOmf : OpaqueOk (World.mayFail P) C.L C.OT)
    (hOord : OpaqueOk (World.ordinaryG P G hGas) C.L C.OT)
    (hG : OGhost C.OT) (p : List ACode) (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funsMF : FunEnv (DG (Midfall.Ir.mayFail P) ExternalGas.any)) (hFmf : FunsOk C.F funsMF)
    (funsO : FunEnv (DG (ordinaryCalls P) G)) (hFo : FunsOk C.F funsO)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) (d : List UInt8)
    {V' : Vars} {st' : EvmState}
    (hrun : Step (DG (Midfall.Ir.mayFail P) ExternalGas.any) funsMF V st
      (.stmts (emitL C.OT p)) (.sres V' st' .halt))
    (hret : st'.halted = some (.ret, d)) :
    (∀ V'' st'' o, Step (DG (ordinaryCalls P) G) funsO V st
        (.stmts (emitL C.OT p)) (.sres V'' st'' o) → o = .halt ∧ st''.halted = some (.ret, d)) ∧
      ∃ V'' st'', Step (DG (ordinaryCalls P) G) funsO V st
        (.stmts (emitL C.OT p)) (.sres V'' st'' .halt) ∧ st''.halted = some (.ret, d) := by
  -- Strategy: see the module header.
  obtain ⟨c, hp⟩ := (holds_mayFail P C hOmf p S R h n hs env funsMF hFmf V σ st hI).1 V' st'
      .halt
      hrun
  have hO := holds_ordinaryG P G hGas C hOord p S R h n hs env funsO hFo V σ st hI
  cases hsem : semL C env (Oracle.chosen P c) p V σ with
  | next _ _ => rw [hsem] at hp; cases hp.1
  | «leave» _ _ => rw [hsem] at hp; cases hp.1
  | reject => rw [hsem] at hp; have := hp.2; rw [Rejected, hret] at this; cases this
  | returned w σr =>
      rw [hsem] at hp
      obtain ⟨_, hh, hg⟩ := hp
      rw [hret] at hh
      have hd : d = Bytes.wordBytes w := by cases hh; rfl
      have hcl : Clean (semL C env (Oracle.chosen P c) p V σ) := by rw [hsem]; exact hg
      have hord : semL C env (Oracle.ordinary P) p V σ = .returned w σr := by
        rw [mono_semL C env (chosen_le P c) hG p V σ hcl, hsem]
      rw [hord] at hO
      refine ⟨fun V'' st'' o hr => ?_, ?_⟩
      · obtain ⟨⟨ho, hh', _⟩, _⟩ := hO.1 V'' st'' o hr
        exact ⟨ho, by rw [hh', hd]⟩
      · obtain ⟨V'', st'', o, hr, ⟨ho, hh', _⟩, _⟩ := hO.2
        subst ho
        exact ⟨V'', st'', hr, by rw [hh', hd]⟩

/-- **Failure monotonicity for every checked program** (ordinary world with gas a function `gf`
    of the state). Reading guide: as `failure_monotone_of_checkG`, at `G = ExternalGas.ofFun gf`.
    Used by the examples. -/
theorem failure_monotone_of_check (P : Precompiles) (gf : EvmState → U256) (C : Ctx)
    (hOmf : OpaqueOk (World.mayFail P) C.L C.OT) (hOord : OpaqueOk (World.ordinary P gf) C.L C.OT)
    (hG : OGhost C.OT) (p : List ACode) (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funsMF : FunEnv (DG (Midfall.Ir.mayFail P) ExternalGas.any)) (hFmf : FunsOk C.F funsMF)
    (funsO : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf))) (hFo : FunsOk C.F funsO)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) (d : List UInt8)
    {V' : Vars} {st' : EvmState}
    (hrun : Step (DG (Midfall.Ir.mayFail P) ExternalGas.any) funsMF V st
      (.stmts (emitL C.OT p)) (.sres V' st' .halt))
    (hret : st'.halted = some (.ret, d)) :
    (∀ V'' st'' o, Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funsO V st
        (.stmts (emitL C.OT p)) (.sres V'' st'' o) → o = .halt ∧ st''.halted = some (.ret, d)) ∧
      ∃ V'' st'', Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funsO V st
        (.stmts (emitL C.OT p)) (.sres V'' st'' .halt) ∧ st''.halted = some (.ret, d) :=
  failure_monotone_of_checkG P _ _ C hOmf hOord hG p S R h n hs env funsMF hFmf funsO hFo V σ st
    hI d hrun hret

/-- **Failure monotonicity in the worlds of the statements.** Reading guide:
    * Statement: if the check accepts `p` and a run of its printed Yul in the may-fail world halts
      returning the bytes `d`, then every run in the world of `Midfall.Spec.Contract.Accepts`
      (`evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any`: calls answer as
      `P`, `gas()` any word, no contract creation) halts returning `d`, and one does. Both
      dialects are written as `Contract.Accepts` and `Contract.AcceptsDespiteFailures` write them.
    * Hypotheses: as `failure_monotone_of_checkG`, with `hOord` at `World.ordinaryAny P`.
    * Why the gas report cannot matter: the code reads `gas()` only as the gas argument of
      `staticcall`, which neither call relation reads (`World.ordinaryG`).
    * It does not say: anything about the shell around the code (`Midfall.Spec.Shell.runtime`).
    * Used by: the lowering statement, when it is proved. -/
theorem failure_monotone_of_check_any (P : Precompiles) (C : Ctx)
    (hOmf : OpaqueOk (World.mayFail P) C.L C.OT) (hOord : OpaqueOk (World.ordinaryAny P) C.L C.OT)
    (hG : OGhost C.OT) (p : List ACode) (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R)
    (n : Nat) (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funsMF : FunEnv (evmWithExternal (Midfall.Ir.mayFail P) ExternalCreates.none ExternalGas.any))
    (hFmf : FunsOk C.F funsMF)
    (funsO : FunEnv (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any))
    (hFo : FunsOk C.F funsO)
    (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) (d : List UInt8)
    {V' : Vars} {st' : EvmState}
    (hrun : Step (evmWithExternal (Midfall.Ir.mayFail P) ExternalCreates.none ExternalGas.any)
      funsMF V st (.stmts (emitL C.OT p)) (.sres V' st' .halt))
    (hret : st'.halted = some (.ret, d)) :
    (∀ V'' st'' o, Step (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
        funsO V st (.stmts (emitL C.OT p)) (.sres V'' st'' o) →
        o = .halt ∧ st''.halted = some (.ret, d)) ∧
      ∃ V'' st'', Step (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any)
        funsO V st (.stmts (emitL C.OT p)) (.sres V'' st'' .halt) ∧
        st''.halted = some (.ret, d) :=
  failure_monotone_of_checkG P _ _ C hOmf hOord hG p S R h n hs env funsMF hFmf funsO hFo V σ st
    hI d hrun hret

end Midfall.Proofs.Lowering
