import Proto.Call.Seq
import Proto.Blocks.Check

/-!
# Proto.Call.Program: the verdict, and `failure_monotone` for every well-formed program

## Purpose
SPEC §2.2 and §2.4 on the prototype: a program is a well-formed `CProg` followed by the final
verdict code (`if iszero(success) { revert(0, 0) }`, then return the ABI word `true`). This file
states, for every such program, the ordinary verdict (both directions), the may-fail statement,
and `failure_monotone`, all on the vendored Yul semantics. Layer: the headline (SPEC §2).

## Main definitions
* `finishCode`: the final verdict code.
* `abiTrue`: the 32 bytes of the ABI word `true`.
* `Verdict`, `verdictOf`, `CProg.verdict q env σ p`: the program's verdict at the answers `q`.
* `VerdictPost`: what a run must look like for a verdict: return `abiTrue`, or revert with no data.
* `ReturnsTrue D funs V st code`: some run of `code` in dialect `D` returns `abiTrue` (the shape of
  SPEC §2.2's `Contract.Accepts`, on Yul instead of the Solidity shell).

## Main statements
* `CProg.lowering`: ordinary world: every run ends as the verdict at `Oracle.ordinary P` says,
  and such a run exists.
* `CProg.accepts_iff`: the code returns `true` in the ordinary world iff the verdict is accept
  (SPEC §2.4 `lowering`, for this program shape).
* `CProg.mayFail`: may-fail world: every run ends as the verdict at some choice of failing sites
  says.
* `CProg.failure_monotone`: if some run in the may-fail world returns `true`, some run in the
  ordinary world returns `true` (SPEC §2.4 `failure_monotone`).

## Proof strategy
SPEC §3.3 step 4, literally. An accepting may-fail run gives, by `mayFail`, a choice `c` whose
verdict is accept (a reject verdict would have made the run revert); `run_mono` turns the meaning
at `c` into the meaning at the ordinary answers; `lowering`'s existence half gives an ordinary run
that returns `true`.

## Assumptions
None. Not modelled (see the report): the Solidity shell around the assembly body (SPEC §12), so
the entry state is any state representing a store, not the state the dispatcher builds.

## References
SPEC §2.2 (`Contract.Accepts`, `mayFail`, `Contract.AcceptsDespiteFailures`), §2.4
(`failure_monotone`), §3.1 step 4 (both directions from one judgement), §3.3.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpTac

/-- The final verdict code of the toy contract:
    ```
    if iszero(success) { revert(0, 0) }
    mstore(0, 1)
    return(0, 0x20)
    ``` -/
def finishCode : Block Op :=
  [.cond (.builtin .iszero [.var "success"])
    [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])],
   .exprStmt (.builtin .mstore [.lit (.number 0), .lit (.number 1)]),
   .exprStmt (.builtin .ret [.lit (.number 0), .lit (.number 32)])]

/-- The ABI encoding of `true`: the word 1, 32 bytes big-endian. -/
def abiTrue : List UInt8 := Bytes.wordBytes 1

/-- The verdict of a call. -/
inductive Verdict
  /-- The call returns the ABI word `true`. -/
  | accept
  /-- The call reverts. -/
  | reject
  deriving DecidableEq

/-- The verdict of a program's result: accept iff it ends normally with `success ≠ 0`. -/
def verdictOf : Result → Verdict
  | .next σ' => if σ' (.var "success") = 0 then .reject else .accept
  | .reject => .reject

/-- The program's verdict at the answers `q`. -/
def CProg.verdict (q : Oracle) (env : ExecEnv) (σ : Store) (p : CProg) : Verdict :=
  verdictOf (CProg.run q env σ p)

/-- What a run looks like for a verdict: accept returns `abiTrue`; reject reverts with no data. -/
def VerdictPost (v : Verdict) (st' : EvmState) (o : Outcome) : Prop :=
  match v with
  | .accept => o = .halt ∧ st'.halted = some (.ret, abiTrue)
  | .reject => o = .halt ∧ Rejected st'

/-- The code of a program with its verdict code. -/
def CProg.code (L : Layout) (p : CProg) : Block Op := CProg.emit L p ++ finishCode

/-- Some run of `code` returns the ABI word `true`. SPEC §2.2's `Contract.Accepts` on Yul. -/
def ReturnsTrue (D : Dialect) [DecidableEq D.Value] (funs : FunEnv D) (V : VEnv D)
    (st : D.State) (code : Block D.Op) (proj : D.State → EvmState) : Prop :=
  ∃ V' st', ExecStmts D funs V st code V' st' .halt ∧ (proj st').halted = some (.ret, abiTrue)

/-- The 32 bytes `return(0, 0x20)` exposes after `mstore(0, 1)` are `abiTrue`. -/
theorem readBytes_storeWord_one (mem : Nat → UInt8) :
    readBytes (storeWord mem 0 1) 0 32 = abiTrue := by
  rw [Bytes.readBytes_word, Word.loadWord_storeWord_same]; rfl

set_option wpLets false in
/-- **The verdict code, ordinary world.** From any state whose variables are `envOf σ`, every
    run of `finishCode` reverts with no data if `σ(success) = 0` and returns `abiTrue` otherwise,
    and such a run exists. For every oracle pair (the code makes no call).
    *Used in:* `CProg.lowering`, and through `lift` in `CProg.mayFail`. -/
theorem finish_holds (O : Oracles) (funs : FunEnv (YD O)) (σ : Store) (st : EvmState) :
    Triple O funs (envOf σ) st finishCode fun _ st' o =>
      VerdictPost (verdictOf (.next σ)) st' o := by
  -- Strategy: `wp_run`; two leaves, split by the `iszero` guard; the return data is
  -- `readBytes_storeWord_one`.
  refine (Triple.of_wp 20
    (Q := fun _ st' o => Hold (VerdictPost (verdictOf (.next σ)) st' o)) ?_).conseq
    (fun _ _ _ h => h.elim)
  simp only [envOf, Γ, List.map]
  wp_run
  · -- The guard is 0: `success ≠ 0`, store 1 and return it.
    rename_i hc
    have hc' : b2w (decide (σ (.var "success") = 0)) = 0 := hc
    have h0 : σ (.var "success") ≠ 0 := fun h => by
      rw [h] at hc'; exact absurd hc' (by decide)
    refine ⟨?_⟩
    simp only [verdictOf, h0, ite_false, VerdictPost]
    exact ⟨trivial, congrArg (fun b => some (HaltKind.ret, b)) (readBytes_storeWord_one _)⟩
  · -- The guard is not 0: `success = 0`, revert.
    rename_i hc
    have hc' : b2w (decide (σ (.var "success") = 0)) ≠ 0 := hc
    have h0 : σ (.var "success") = 0 := by
      by_cases h : σ (.var "success") = 0
      · exact h
      · exact absurd (by rw [decide_eq_false h]; rfl) hc'
    exact ⟨by simp only [verdictOf, h0, ite_true, VerdictPost]; exact ⟨trivial, rfl⟩⟩

/-- **Lowering for a program (SPEC §2.4 `lowering`, both halves in one judgement).** For a
    well-formed program, from a state representing `σ` on `D`, every run in the ordinary world
    ends as the verdict at `Oracle.ordinary P` says, and such a run exists.
    * Hypotheses: `wf` (computed), `Rep`.
    * Does not say: anything about the may-fail world (that is `mayFail`).
    * Used in: `accepts_iff`, `failure_monotone`. -/
theorem CProg.lowering (L : Layout) (p : CProg) (D : List Slot) (hwf : CProg.wf L D p = true)
    (P : Precompiles) (gf : EvmState → U256) (funs : FunEnv (YD (ordinary P gf))) (σ : Store)
    (V : VEnv (YD (ordinary P gf))) (st : EvmState) (hR : Rep L D σ V st) :
    Triple (ordinary P gf) funs V st (CProg.code L p) fun _ st' o =>
      VerdictPost (CProg.verdict (Oracle.ordinary P) st.env σ p) st' o := by
  -- Strategy: `Triple.append` of `CProg.holds` and `finish_holds`; the store after the blocks is
  -- represented, so the variables are `envOf σ'` and the machine is live.
  refine Triple.append (CProg.holds L p D hwf P gf funs σ V st hR) ?_ ?_
  · intro V1 st1 hpost
    simp only [ProgPost] at hpost
    split at hpost
    · next σ' hrun =>
        obtain ⟨_, he, hR1⟩ := hpost
        rw [hR1.vars]
        refine (finish_holds _ funs σ' st1).conseq (fun _ _ _ h => ?_)
        simp only [CProg.verdict, hrun]; exact h
    · exact absurd hpost.1 (by decide)
  · intro V1 st1 o ho hpost
    simp only [ProgPost] at hpost
    split at hpost
    · exact absurd hpost.1 ho
    · next hrun => simp only [CProg.verdict, hrun, verdictOf, VerdictPost]; exact hpost

/-- **SPEC §2.4 `lowering`, the "iff" form, for a program.** Some ordinary run returns `true`
    exactly when the verdict at the ordinary answers is accept.
    * Hypotheses: as `lowering`.
    * Does not say: that every run returns `true` when one does (true here: the ordinary dialect is
      deterministic, `Proto.Engine.Det`; the all-runs half of `lowering` says it anyway).
    * Used in: the toy's non-vacuity check. -/
theorem CProg.accepts_iff (L : Layout) (p : CProg) (D : List Slot) (hwf : CProg.wf L D p = true)
    (P : Precompiles) (gf : EvmState → U256) (funs : FunEnv (YD (ordinary P gf))) (σ : Store)
    (V : VEnv (YD (ordinary P gf))) (st : EvmState) (hR : Rep L D σ V st) :
    ReturnsTrue (YD (ordinary P gf)) funs V st (CProg.code L p) id ↔
      CProg.verdict (Oracle.ordinary P) st.env σ p = .accept := by
  have hT := CProg.lowering L p D hwf P gf funs σ V st hR
  constructor
  · rintro ⟨V', st', hrun, hret⟩
    have h := hT.1 _ _ _ hrun
    cases hv : CProg.verdict (Oracle.ordinary P) st.env σ p
    · rfl
    · rw [hv] at h; simp only [VerdictPost, Rejected] at h; simp only [id] at hret
      rw [h.2] at hret; cases hret
  · intro hv
    obtain ⟨V', st', o, hrun, h⟩ := hT.2
    rw [hv] at h
    obtain ⟨rfl, hret⟩ := h
    exact ⟨V', st', hrun, hret⟩

/-- **The may-fail statement for a program (SPEC §3.3 step 2).** For a well-formed program, from
    a state representing `σ` on `D`, every run in the may-fail world ends as the verdict at
    `Oracle.chosen P c` says, for some choice `c` of failing sites.
    * Hypotheses: as `lowering`.
    * Does not say: that a run exists.
    * Used in: `failure_monotone`. -/
theorem CProg.mayFail (L : Layout) (p : CProg) (D : List Slot) (hwf : CProg.wf L D p = true)
    (P : Precompiles) (funs : FunEnv (MF P)) (σ : Store) (V : VEnv (MF P)) (st : EvmState)
    (hR : Rep L D σ V st) :
    ∀ V' st' o, ExecStmts (MF P) funs V st (CProg.code L p) V' st' o →
      ∃ c : Site → Bool, VerdictPost (CProg.verdict (Oracle.chosen P c) st.env σ p) st' o := by
  -- Strategy: split the run at the verdict code. The blocks' part has a choice `c`
  -- (`CProg.holdsMF`). If it ended normally, the verdict code's run is an ordinary run (`lift`),
  -- which `finish_holds` describes; otherwise the meaning at `c` rejected.
  intro V' st' o hrun
  rcases execStmts_append_inv _ _ _ _ _ _ _ hrun with ⟨V1, st1, h1, h2⟩ | ⟨h1, hne⟩
  · obtain ⟨c, hpost⟩ := CProg.holdsMF L p D hwf P funs σ V st hR _ _ _ h1
    refine ⟨c, ?_⟩
    simp only [ProgPost] at hpost
    split at hpost
    · next σ' hr =>
        obtain ⟨_, _, hR1⟩ := hpost
        let O := ordinary P (fun _ => 0)
        have h2' := lift (c2 := O.calls) (g2 := ExternalGas.ofFun O.gas) h2 rfl []
        rw [hR1.vars] at h2'
        have := (finish_holds O [] σ' st1).1 _ _ _ h2'
        simp only [CProg.verdict, hr]; exact this
    · exact absurd hpost.1 (by decide)
  · obtain ⟨c, hpost⟩ := CProg.holdsMF L p D hwf P funs σ V st hR _ _ _ h1
    refine ⟨c, ?_⟩
    simp only [ProgPost] at hpost
    split at hpost
    · exact absurd hpost.1 hne
    · next hr => simp only [CProg.verdict, hr, verdictOf, VerdictPost]; exact hpost

/-- **`failure_monotone` (SPEC §2.4), for every well-formed program.** If some run of the program
    returns `true` in the world where every precompile call may fail and `gas()` may report any
    word, then some run returns `true` in the ordinary world (precompiles answer as `P`, gas is
    any function `gf`).
    * Hypotheses: `wf` (computed by the generator); `Rep`: the start state represents a store.
      No hypothesis on `P` or `gf`.
    * Does not say: that the two runs end in the same state, or that the may-fail run's answers
      were `P`'s (a site that is not reached may be marked failed).
    * Used in: the toy instance (`Proto.Call.Toy`); in the real project it would be stated on the
      contract through the shell model. -/
theorem CProg.failure_monotone (L : Layout) (p : CProg) (D : List Slot)
    (hwf : CProg.wf L D p = true) (P : Precompiles) (gf : EvmState → U256)
    (funs : FunEnv (MF P)) (funs' : FunEnv (YD (ordinary P gf))) (σ : Store)
    (V : List (String × U256)) (st : EvmState) (hR : Rep L D σ V st) :
    ReturnsTrue (MF P) funs V st (CProg.code L p) id →
      ReturnsTrue (YD (ordinary P gf)) funs' V st (CProg.code L p) id := by
  -- Strategy (SPEC §3.3 step 4): (1) the may-fail run has a choice `c` with an accepting verdict
  -- (a rejecting one would have reverted); (2) `run_mono` moves the meaning to the ordinary
  -- answers; (3) `accepts_iff` gives the ordinary run.
  rintro ⟨V', st', hrun, hret⟩
  -- Step 1.
  obtain ⟨c, hpost⟩ := CProg.mayFail L p D hwf P funs σ V st hR _ _ _ hrun
  have hacc : CProg.verdict (Oracle.chosen P c) st.env σ p = .accept := by
    cases hv : CProg.verdict (Oracle.chosen P c) st.env σ p
    · rfl
    · rw [hv] at hpost; simp only [VerdictPost, Rejected] at hpost
      simp only [id] at hret; rw [hpost.2] at hret; cases hret
  -- Step 2.
  have hord : CProg.verdict (Oracle.ordinary P) st.env σ p = .accept := by
    simp only [CProg.verdict, verdictOf] at hacc ⊢
    split at hacc
    · next σ' hr =>
        rw [CProg.run_mono P c st.env p σ σ' hr (by intro h; simp [h] at hacc)]
        exact hacc
    · cases hacc
  -- Step 3.
  exact (CProg.accepts_iff L p D hwf P gf funs' σ V st hR).mpr hord

end Proto
