import Proto.Call.Lift

/-!
# Proto.Call.Seq: sequencing in both worlds, and monotonicity on meanings

## Purpose
SPEC §5.5 (sequencing is generic) for blocks whose meaning takes answers by site, in both worlds,
and SPEC §3.3 steps 2–3 at the program level: the may-fail statements of consecutive blocks
combine by merging their choices of failing sites, and on the meaning a failed reached site can
only turn acceptance into rejection. Layer: program IR (SPEC §3).

## Main definitions
* `CBlock`: a certified block: its emitter, its `CSpec`, both contracts, and the two meaning
  facts `failure_monotone` needs (`mono`, `absorb`).
* `CProg`, `CProg.emit`, `CProg.run`, `CProg.sites`, `CProg.outD`.
* `CProg.wf`: the computable check: layout needs, reads meaningful, no static values required,
  and every site of a block distinct from the sites of the blocks after it.
* `ProgPost q`: the post-condition the meaning at answers `q` dictates.

## Main statements
* `CProg.run_onlySites`: the program's meaning reads the oracle at the program's sites only.
* `CProg.holds`: ordinary world, both directions (the prototype's `Prog.holds` for `CBlock`).
* `CProg.holdsMF`: may-fail world: every run ends as the meaning says for some choice of failing
  sites (SPEC §3.3 step 2, "sequencing combines the choices").
* `CProg.run_mono`: if the meaning at some choice ends with `success ≠ 0`, it ends the same way
  at the ordinary answers (SPEC §3.3 step 3, contrapositive form).

## Proof strategy
All by induction on the block list. `holds`: `Triple.append`, the first block's contract, the
frame lemma `rep_after`. `holdsMF`: split the run (`execStmts_append_inv`), take the first block's
choice `c1` and the rest's `c2`, merge them as `c1` on the first block's sites and `c2` elsewhere;
`onlySites` and `run_onlySites` show neither meaning sees the difference, because `wf` makes the
site lists disjoint. `run_mono`: if the first block left `success = 0`, `absorb` keeps it 0 to
the end, contradiction; otherwise the first block's `mono` applies.

## Assumptions
None.

## References
SPEC §3.3, §5.5. The prototype's `Proto.Ir.Prog` (`Prog.holds`) is the model for `CProg.holds`;
it is not reused because its blocks are a closed inductive of three families.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- A certified block: code, meaning, both contracts, and the two meaning facts that make the
    program failure-monotone. -/
structure CBlock where
  /-- The emitter. -/
  code : Layout → Block Op
  /-- The specification, with answers by site. -/
  spec : CSpec
  /-- The ordinary contract, for every layout. -/
  holds : ∀ L, spec.Holds L (code L)
  /-- The may-fail contract, for every layout. -/
  holdsMF : ∀ L, spec.HoldsMF L (code L)
  /-- **Monotone**: if the meaning at a choice of failing sites ends with `success ≠ 0`, the
      meaning at the ordinary answers ends in the same store. A call site that ignored its
      failure flag would not have this property; this is where it would be found (SPEC §3.3
      step 3). -/
  mono : ∀ P c env σ σ', spec.sem (Oracle.chosen P c) env σ = .next σ' →
    σ' (.var "success") ≠ 0 → spec.sem (Oracle.ordinary P) env σ = .next σ'
  /-- **Absorbing**: a block started with `success = 0` ends with `success = 0`. -/
  absorb : ∀ q env σ σ', σ (.var "success") = 0 → spec.sem q env σ = .next σ' →
    σ' (.var "success") = 0

/-- A program: certified blocks run in order. -/
abbrev CProg := List CBlock

/-- The code of a program: the blocks' code, concatenated. -/
def CProg.emit (L : Layout) : CProg → Block Op
  | [] => []
  | b :: p => b.code L ++ CProg.emit L p

/-- The meaning of a program at the answers `q`: the blocks' meanings in order; the first
    rejection rejects. -/
def CProg.run (q : Oracle) (env : ExecEnv) : Store → CProg → Result
  | σ, [] => .next σ
  | σ, b :: p =>
      match b.spec.sem q env σ with
      | .next σ' => CProg.run q env σ' p
      | .reject => .reject

/-- The call sites of a program. -/
def CProg.sites : CProg → List Site
  | [] => []
  | b :: p => b.spec.sites ++ CProg.sites p

/-- The meaningful slots after the program. -/
def CProg.outD (L : Layout) : List Slot → CProg → List Slot
  | D, [] => D
  | D, b :: p => CProg.outD L (b.spec.sig.after L D) p

/-- **Well-formedness**, computable: for each block, its layout needs hold, the slots it reads are
    meaningful, it requires no static values, and its sites are not sites of a later block. -/
def CProg.wf (L : Layout) : List Slot → CProg → Bool
  | _, [] => true
  | D, b :: p =>
      b.spec.sig.needs L
      && b.spec.sig.reads.all (fun x => decide (x ∈ D))
      && b.spec.sig.pre.isEmpty
      && b.spec.sites.all (fun s => decide (s ∉ CProg.sites p))
      && CProg.wf L (b.spec.sig.after L D) p

/-- The post-condition of a program at the answers `q`, decided by its meaning: on `next σ'` the
    run ends normally, with the same call environment, representing `σ'` on `outD`; on `reject`
    it halts with revert and empty data. -/
def ProgPost (q : Oracle) (L : Layout) (p : CProg) (D : List Slot) (σ : Store) (st : EvmState)
    (V' : List (String × U256)) (st' : EvmState) (o : Outcome) : Prop :=
  match CProg.run q st.env σ p with
  | .next σ' => o = .normal ∧ st'.env = st.env ∧ Rep L (CProg.outD L D p) σ' V' st'
  | .reject => o = .halt ∧ Rejected st'

/-- **Locality of the program's meaning.** Two oracles that agree on the program's sites give the
    same meaning. *Used in:* `CProg.holdsMF`, to merge choices. -/
theorem CProg.run_onlySites (q q' : Oracle) (env : ExecEnv) :
    ∀ (p : CProg) (σ : Store), (∀ s ∈ CProg.sites p, q s = q' s) →
      CProg.run q env σ p = CProg.run q' env σ p := by
  intro p
  induction p with
  | nil => intro σ _; rfl
  | cons b p ih =>
      intro σ h
      have hb : b.spec.sem q = b.spec.sem q' :=
        b.spec.onlySites q q' (fun s hs => h s (List.mem_append_left _ hs))
      simp only [CProg.run, hb]
      split
      · exact ih _ (fun s hs => h s (List.mem_append_right _ hs))
      · rfl

/-- Unpack one step of `wf`. -/
theorem CProg.wf_cons {L : Layout} {D : List Slot} {b : CBlock} {p : CProg}
    (h : CProg.wf L D (b :: p) = true) :
    b.spec.sig.needs L = true ∧ (∀ x ∈ b.spec.sig.reads, x ∈ D) ∧ (∀ q ∈ b.spec.sig.pre, False) ∧
      (∀ s ∈ b.spec.sites, s ∉ CProg.sites p) ∧ CProg.wf L (b.spec.sig.after L D) p = true := by
  simp only [CProg.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact ⟨h1, h2, by simp [h3], h4, h5⟩

/-- **Sequencing, ordinary world.** For a well-formed program, from a state representing `σ` on
    `D`, every run of the code ends as the meaning at `Oracle.ordinary P` says, and such a run
    exists.
    * Hypotheses: `wf` (computed); `Rep`.
    * Does not say: anything when `wf` is false.
    * Used in: `CProg.lowering` (`Proto.Call.Program`). -/
theorem CProg.holds (L : Layout) : ∀ (p : CProg) (D : List Slot), CProg.wf L D p = true →
    ∀ (P : Precompiles) (gf : EvmState → U256) (funs : FunEnv (YD (ordinary P gf))) (σ : Store)
      (V : VEnv (YD (ordinary P gf))) (st : EvmState), Rep L D σ V st →
      Triple (ordinary P gf) funs V st (CProg.emit L p) (ProgPost (Oracle.ordinary P) L p D σ st) := by
  -- Strategy: induction on `p`. (1) nil: ends where it started. (2) cons: `Triple.append` with
  -- the first block's contract; (2a) normal end: the meaning is `next σ1`, `rep_after` gives
  -- `Rep` on `after D`, induction hypothesis; (2b) early end: the meaning rejected.
  intro p
  induction p with
  | nil => intro D _ P gf funs σ V st hR; exact Triple.nil ⟨rfl, rfl, hR⟩
  | cons b p ih =>
      intro D hwf P gf funs σ V st hR
      obtain ⟨hn, hr, hp, _, hrest⟩ := CProg.wf_cons hwf
      refine Triple.append (b.holds L P gf hn funs D σ V st hr (fun q hq => (hp q hq).elim) hR) ?_ ?_
      · -- Step 2a.
        intro V1 st1 hpost
        cases hs : b.spec.sem (Oracle.ordinary P) st.env σ with
        | reject => simp only [BlockPost, CSpec.at, hs] at hpost; exact absurd hpost.1 (by decide)
        | next σ1 =>
            obtain ⟨_, he, hR1⟩ := rep_after (B := b.spec.at (Oracle.ordinary P)) hR hs hpost
            refine (ih _ hrest P gf funs σ1 V1 st1 hR1).conseq ?_
            intro V' st' o hq
            simp only [ProgPost, CProg.run, hs, CProg.outD, he] at hq ⊢
            exact hq
      · -- Step 2b.
        intro V1 st1 o ho hpost
        cases hs : b.spec.sem (Oracle.ordinary P) st.env σ with
        | reject =>
            simp only [BlockPost, CSpec.at, hs] at hpost
            simp only [ProgPost, CProg.run, hs]
            exact hpost
        | next σ1 => simp only [BlockPost, CSpec.at, hs] at hpost; exact absurd hpost.1 ho

/-- **Sequencing, may-fail world (SPEC §3.3 step 2).** For a well-formed program, every run of
    the code in the may-fail world ends as the meaning at `Oracle.chosen P c` says, for some
    choice `c` of failing sites.
    * Hypotheses: `wf` (in particular, distinct sites); `Rep`.
    * Does not say: that a run exists; which sites were reached.
    * Used in: `CProg.mayFail` (`Proto.Call.Program`). -/
theorem CProg.holdsMF (L : Layout) : ∀ (p : CProg) (D : List Slot), CProg.wf L D p = true →
    ∀ (P : Precompiles) (funs : FunEnv (MF P)) (σ : Store) (V : VEnv (MF P)) (st : EvmState),
      Rep L D σ V st → ∀ V' st' o, ExecStmts (MF P) funs V st (CProg.emit L p) V' st' o →
        ∃ c : Site → Bool, ProgPost (Oracle.chosen P c) L p D σ st V' st' o := by
  -- Strategy: induction on `p`. (1) nil: the empty run. (2) cons: split the run.
  -- (2a) the first block ended normally with choice `c1`; the rest's run has choice `c2` by
  -- the induction hypothesis; the merged choice is `c1` on the block's sites, `c2` elsewhere.
  -- (2b) the first block stopped early with choice `c1`: its meaning rejected; take `c1`.
  intro p
  induction p with
  | nil =>
      intro D _ P funs σ V st hR V' st' o hrun
      cases hrun
      exact ⟨fun _ => false, rfl, rfl, hR⟩
  | cons b p ih =>
      intro D hwf P funs σ V st hR V' st' o hrun
      obtain ⟨hn, hr, hp, hdis, hrest⟩ := CProg.wf_cons hwf
      have hb := b.holdsMF L P hn funs D σ V st hr (fun q hq => (hp q hq).elim) hR
      rcases execStmts_append_inv _ _ _ _ _ _ _ hrun with ⟨V1, st1, h1, h2⟩ | ⟨h1, hne⟩
      · -- Step 2a.
        obtain ⟨c1, hpost⟩ := hb _ _ _ h1
        cases hs : b.spec.sem (Oracle.chosen P c1) st.env σ with
        | reject => simp only [BlockPost, CSpec.at, hs] at hpost; exact absurd hpost.1 (by decide)
        | next σ1 =>
            obtain ⟨_, he, hR1⟩ := rep_after (B := b.spec.at (Oracle.chosen P c1)) hR hs hpost
            obtain ⟨c2, hq⟩ := ih _ hrest P funs σ1 V1 st1 hR1 V' st' o h2
            let c : Site → Bool := fun s => if s ∈ b.spec.sites then c1 s else c2 s
            have e1 : b.spec.sem (Oracle.chosen P c) = b.spec.sem (Oracle.chosen P c1) :=
              b.spec.onlySites _ _ (fun s hs => by simp [Oracle.chosen, c, hs])
            have e2 : CProg.run (Oracle.chosen P c) st.env σ1 p =
                CProg.run (Oracle.chosen P c2) st.env σ1 p :=
              CProg.run_onlySites _ _ _ _ _ (fun s hs => by
                have : s ∉ b.spec.sites := fun h => hdis s h hs
                simp [Oracle.chosen, c, this])
            refine ⟨c, ?_⟩
            simp only [ProgPost, CProg.run, e1, hs, CProg.outD, e2]
            simp only [ProgPost, he] at hq
            exact hq
      · -- Step 2b.
        obtain ⟨c1, hpost⟩ := hb _ _ _ h1
        refine ⟨c1, ?_⟩
        cases hs : b.spec.sem (Oracle.chosen P c1) st.env σ with
        | reject =>
            simp only [BlockPost, CSpec.at, hs] at hpost
            simp only [ProgPost, CProg.run, hs]
            exact hpost
        | next σ1 => simp only [BlockPost, CSpec.at, hs] at hpost; exact absurd hpost.1 hne

/-- `success = 0` stays 0 to the end of a program. *Used in:* `CProg.run_mono`. -/
theorem CProg.run_absorb (q : Oracle) (env : ExecEnv) : ∀ (p : CProg) (σ σ' : Store),
    σ (.var "success") = 0 → CProg.run q env σ p = .next σ' → σ' (.var "success") = 0 := by
  intro p
  induction p with
  | nil => intro σ σ' h hr; cases hr; exact h
  | cons b p ih =>
      intro σ σ' h hr
      simp only [CProg.run] at hr
      split at hr
      · next σ1 hs => exact ih σ1 σ' (b.absorb _ _ _ _ h hs) hr
      · cases hr

/-- **Failure-monotonicity of the meaning (SPEC §3.3 step 3).** If the meaning at a choice `c` of
    failing sites ends in `σ'` with `success ≠ 0`, the meaning at the ordinary answers ends in
    `σ'` too. Contrapositive reading: a reached site answered with a failure leaves
    `success = 0` or rejects.
    * Hypotheses: `mono` and `absorb` of each block (fields of `CBlock`).
    * Does not say: anything about a run that rejects or ends with `success = 0`.
    * Used in: `CProg.failure_monotone`. -/
theorem CProg.run_mono (P : Precompiles) (c : Site → Bool) (env : ExecEnv) :
    ∀ (p : CProg) (σ σ' : Store), CProg.run (Oracle.chosen P c) env σ p = .next σ' →
      σ' (.var "success") ≠ 0 → CProg.run (Oracle.ordinary P) env σ p = .next σ' := by
  -- Strategy: induction on `p`. The first block ends in `σ1`. If `σ1` has `success = 0`, it
  -- stays 0 (`run_absorb`), contradiction. Otherwise the block's `mono` gives the same `σ1` at
  -- the ordinary answers, and the induction hypothesis finishes.
  intro p
  induction p with
  | nil => intro σ σ' h _; exact h
  | cons b p ih =>
      intro σ σ' h hs'
      simp only [CProg.run] at h ⊢
      split at h
      · next σ1 hs =>
          have h1 : σ1 (.var "success") ≠ 0 := fun h0 => hs' (CProg.run_absorb _ _ p σ1 σ' h0 h)
          rw [b.mono P c env σ σ1 hs h1]
          exact ih σ1 σ' h hs'
      · cases h

end Proto
