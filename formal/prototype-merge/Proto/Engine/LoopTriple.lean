import Proto.Blocks.Value

/-!
# Proto.Engine.LoopTriple: the counted-loop rule with a `Triple` for the body

## Purpose
The loop rule the `Loop` kernel needs. `Triple.for_cons` (in `Proto.Engine.Triple`) asks for one
iteration as a `wp` goal, which a kernel cannot supply: kernels produce `Triple`s, and a
`Triple` cannot be turned back into a fuel-indexed `wp`. This rule takes the body as a `Triple`
and the condition as a value lemma (`WpVal`) instead. Layer: Yul engine (SPEC §4).

## Main definitions
None.

## Main statements
* `Triple.loop`: for `for {} c {} { body }`, an invariant indexed by the iteration count, a
  condition whose value is non-zero exactly while `i < N`, and a body `Triple` that re-establishes
  the invariant at `i + 1` (or halts in `Q`), every run ends in `Q` and a run exists.

## Proof strategy
All runs: the vendored-semantics rule `allRuns_loop` with the unindexed invariant `∃ i, Inv i`,
fed by the all-runs halves of the condition's `wp` and of the body's `Triple`. Existence: strong
induction on `N - i`, using the existence halves (as `loop_exists` does).

## Assumptions
None. Restriction: empty `init` and `post` blocks (the template's loops have empty `post`; an
`init` is a straight line that can be moved before the loop).

## References
SPEC §4 (`Triple.forCount`); `Proto.Engine.LoopRule` (`IterAll`, `allRuns_loop`).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.LoopRule

section
variable {O : Oracles}

/-- All runs of an expression with a value lemma end in its value, in a `Same` state. -/
theorem WpVal.all {funs : FunEnv (YD O)} {V : VEnv (YD O)} {d : Nat} {st : EvmState} {e : Expr Op}
    {v : U256} (h : WpVal funs V d st e v) :
    ∀ r, EvalExpr (YD O) funs V st e r → ∃ st', r = .vals [v] st' ∧ Same st st' :=
  wpE_sound (YD O) (BO O) (C0 O) (BO_sound O) (Cnone_sound _)
    (h d (Nat.le_refl _) st (Same.refl st) _ (fun st' hs => ⟨st', rfl, hs⟩))

/-- An expression with a value lemma has a run, ending in its value, in a `Same` state. -/
theorem WpVal.ex {funs : FunEnv (YD O)} {V : VEnv (YD O)} {d : Nat} {st : EvmState} {e : Expr Op}
    {v : U256} (h : WpVal funs V d st e v) :
    ∃ st', EvalExpr (YD O) funs V st e (.vals [v] st') ∧ Same st st' := by
  obtain ⟨r, hr, st', rfl, hs⟩ :=
    wpE_ex (h d (Nat.le_refl _) st (Same.refl st) (fun r => ∃ st', r = .vals [v] st' ∧ Same st st')
      (fun st' hs => ⟨st', rfl, hs⟩))
  exact ⟨st', hr, hs⟩

/-- The empty block runs normally and changes nothing. -/
theorem execStmt_emptyBlock {funs : FunEnv (YD O)} {V : VEnv (YD O)} {st : EvmState}
    {V' : VEnv (YD O)} {st' : EvmState} {o : Outcome}
    (h : ExecStmt (YD O) funs V st (.block []) V' st' o) : V' = V ∧ st' = st ∧ o = .normal := by
  cases h with
  | block hb => cases hb; exact ⟨by simp [restore], rfl, rfl⟩

/-- **Counted loop rule, body as a `Triple` (both halves).** Reading guide:
    * Statement: for the statement `for {} c {} { body }`, if `Inv 0` holds at the start, then
      every run ends in `Q` and a run ending in `Q` exists.
    * Hypotheses: `hsame` (the invariant ignores `activeWords`, which evaluating `c` may move);
      `hcond` (at iteration `i`, `c` has a value that is non-zero exactly when `i < N` — this is
      the variant that makes the existence half terminate); `hbody` (one iteration, as a
      `Triple`: normal end re-establishes `Inv (i+1)` on the restored environment, a halt ends in
      `Q`, `break`/`continue`/`leave` do not occur); `hexit` (the exit is in `Q`).
    * Does not say: anything for a loop with a non-empty `init` or `post`.
    * Used in: `Loop.triple`. -/
theorem Triple.loop {funs : FunEnv (YD O)} {V : VEnv (YD O)} {st : EvmState} {c : Expr Op}
    {body : Block Op} {Q : VEnv (YD O) → EvmState → Outcome → Prop} (N : Nat)
    (Inv : Nat → VEnv (YD O) → EvmState → Prop)
    (hsame : ∀ i Vi sti sti', Inv i Vi sti → Same sti sti' → Inv i Vi sti')
    (hcond : ∀ i Vi sti, Inv i Vi sti →
      ∃ d b, WpVal (hoist (YD O) [] :: funs) Vi d sti c b ∧ (b ≠ 0 ↔ i < N))
    (hbody : ∀ i Vi sti, i < N → Inv i Vi sti →
      Triple O (hoist (YD O) body :: hoist (YD O) [] :: funs) Vi sti body
        (fun Vb stb o => match o with
          | .normal => Inv (i + 1) (restore Vi Vb) stb
          | .halt => Q (restore V (restore Vi Vb)) stb .halt
          | _ => False))
    (hexit : ∀ i Vi sti, Inv i Vi sti → ¬ i < N → Q (restore V Vi) sti .normal)
    (h0 : Inv 0 V st) :
    Triple O funs V st [.forLoop [] c [] body] Q := by
  -- Strategy: (1) all runs of the loop end in `Q' := Q ∘ restore V` (rule `allRuns_loop`,
  -- invariant `∃ i, Inv i`, one `IterAll` per iteration from the condition's and the body's
  -- all-runs halves); (2) a run exists (strong induction on `N - i`); (3) the statement list
  -- `[for …]` adds the empty `init` and the final `restore`.
  let funs' := hoist (YD O) [] :: funs
  let Q' : VEnv (YD O) → EvmState → Outcome → Prop := fun Ve ste o => Q (restore V Ve) ste o
  -- Step 1.
  have hall : ∀ Vi sti, (∃ i, Inv i Vi sti) →
      ∀ Ve ste o, ExecLoop (YD O) funs' Vi sti c [] body Ve ste o → Q' Ve ste o := by
    refine allRuns_loop _ Q' ?_
    rintro Vi sti ⟨i, hi⟩
    obtain ⟨d, b, hv, hb⟩ := hcond i Vi sti hi
    refine ⟨fun st1 hc => ?_, fun cv st1 hc hz => ?_, fun cv st1 hc hnz Vb stb ob hbd => ?_⟩
    · obtain ⟨_, h, _⟩ := hv.all _ hc; cases h
    · obtain ⟨st', h, hs⟩ := hv.all _ hc
      cases h
      exact hexit i Vi st1 (hsame _ _ _ _ hi hs) (fun hlt => hb.2 hlt hz)
    · obtain ⟨st', h, hs⟩ := hv.all _ hc
      cases h
      have hlt : i < N := hb.1 hnz
      cases hbd with
      | block hbb =>
          have hq := (hbody i Vi st1 hlt (hsame _ _ _ _ hi hs)).1 _ _ _ hbb
          cases ob with
          | normal =>
              intro Vp stp op hp
              obtain ⟨rfl, rfl, rfl⟩ := execStmt_emptyBlock hp
              exact ⟨fun _ => ⟨i + 1, hq⟩, fun h => by cases h⟩
          | halt => exact hq
          | «break» => exact hq.elim
          | «continue» => exact hq.elim
          | «leave» => exact hq.elim
  -- Step 2.
  have hex : ∀ k i Vi sti, N - i = k → Inv i Vi sti →
      ∃ Ve ste o, ExecLoop (YD O) funs' Vi sti c [] body Ve ste o ∧ Q' Ve ste o := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih i Vi sti hk hi
    obtain ⟨d, b, hv, hb⟩ := hcond i Vi sti hi
    obtain ⟨st1, hc, hs⟩ := hv.ex
    by_cases hz : b = (YD O).zero
    · exact ⟨Vi, st1, .normal, Step.loopDone hc hz,
        hexit i Vi st1 (hsame _ _ _ _ hi hs) (fun hlt => hb.2 hlt hz)⟩
    · have hlt : i < N := hb.1 hz
      obtain ⟨Vb, stb, ob, hrun, hq⟩ := (hbody i Vi st1 hlt (hsame _ _ _ _ hi hs)).2
      cases ob with
      | normal =>
          obtain ⟨Ve, ste, o, hl, hQ⟩ := ih (N - (i + 1)) (by omega) (i + 1) _ stb rfl hq
          have hp : ExecStmt (YD O) funs' (restore Vi Vb) stb (.block []) (restore Vi Vb) stb
              .normal := by
            have := Step.block (D := YD O) (funs := funs') (V := restore Vi Vb) (st := stb)
              (body := []) Step.seqNil
            simpa [restore] using this
          exact ⟨Ve, ste, o, Step.loopStep hc hz (Step.block hrun) (Or.inl rfl) hp hl, hQ⟩
      | halt => exact ⟨_, stb, .halt, Step.loopBodyHalt hc hz (Step.block hrun), hq⟩
      | «break» => exact hq.elim
      | «continue» => exact hq.elim
      | «leave» => exact hq.elim
  -- Step 3.
  refine ⟨?_, ?_⟩
  · intro V' st' o hrun
    cases hrun with
    | seqCons h1 h2 =>
        cases h1 with
        | forLoop hi hl => cases hi; cases h2; exact hall _ _ ⟨0, h0⟩ _ _ _ hl
    | seqStop h1 hne =>
        cases h1 with
        | forLoop hi hl => cases hi; exact hall _ _ ⟨0, h0⟩ _ _ _ hl
        | forInitHalt hi => cases hi
  · obtain ⟨Ve, ste, o, hl, hq⟩ := hex _ 0 V st rfl h0
    cases o with
    | normal => exact ⟨_, _, _, Step.seqCons (Step.forLoop Step.seqNil hl) Step.seqNil, hq⟩
    | halt => exact ⟨_, _, _, Step.seqStop (Step.forLoop Step.seqNil hl) (by decide), hq⟩
    | «break» => exact ⟨_, _, _, Step.seqStop (Step.forLoop Step.seqNil hl) (by decide), hq⟩
    | «continue» => exact ⟨_, _, _, Step.seqStop (Step.forLoop Step.seqNil hl) (by decide), hq⟩
    | «leave» => exact ⟨_, _, _, Step.seqStop (Step.forLoop Step.seqNil hl) (by decide), hq⟩

end

end Proto
