import Proto.Code.Basic

/-!
# Proto.Code.Flags: the flag check is sound (Lemma B, statement by statement)

## Purpose
The facts that keep the flag invariant `FlagInv` (the reading of `clean`/`flags`) true across the
check's rules: assignments, `if` on a flag, joins (in `Proto.Code.Basic`), scope exits (there
too), helper entry and exit. With them the soundness theorem carries `FlagInv` in its invariant,
which is Lemma B of the design: along the meaning, a clean path has no failed call, and after a
failure every flag is 0.

## Main statements
* `isFlagE_zero`: a flag expression is 0 once some call has failed.
* `FlagInv.setVar`: the rule for `x := e` / `let x := e`.
* `FlagInv.enterIf`, `FlagInv.skipIf`, `Inv.enterIf`, `Inv.skipIf`: the two `if` rules.
* `FlagInv.weaken`: forgetting `clean` and the flags is sound.

## Proof strategy
Unfolding; induction on the expression for `isFlagE_zero`.

## Assumptions
None.

## References
The design's flag table (round-merge brief, item 5); SPEC §3.3 ("Step 3 as a check").
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- `0 &&& b = 0`. -/
theorem zero_and' (b : U256) : (0 : U256) &&& b = 0 := by simp
/-- `a &&& 0 = 0`. -/
theorem and_zero' (a : U256) : a &&& (0 : U256) = 0 := by simp

/-- **A flag expression is 0 once some call has failed.** -/
theorem isFlagE_zero {S : SState} {σ : Store} {V : Vars} (hF : FlagInv S σ V) (hg : σ ghost ≠ 0)
    (env : ExecEnv) : ∀ e : AExpr, isFlagE S e = true → e.eval env V σ = 0 := by
  intro e
  induction e with
  | lit n => intro h; cases n with
    | zero => rfl
    | succ n => simp [isFlagE] at h
  | var y => intro h; simp only [isFlagE, decide_eq_true_eq] at h; exact hF.2 hg y h
  | op2 o a b iha ihb =>
      intro h
      cases o
      case and =>
        have h' : isFlagE S a = true ∨ isFlagE S b = true := by
          simpa only [isFlagE, Bool.or_eq_true] using h
        show Op2.eval .and (a.eval env V σ) (b.eval env V σ) = 0
        rcases h' with h' | h'
        · rw [iha h']; exact zero_and' _
        · rw [ihb h']; exact and_zero' _
      all_goals (change false = true at h; cases h)
  | _ => intro h; simp [isFlagE] at h

/-- **The rule for `x := e`.** If `V'` gives `x` the value of `e` and keeps every other variable,
    the flags after are `setFlag S x (isFlagE S e)`. -/
theorem FlagInv.setVar {S : SState} {σ : Store} {V V' : Vars} {x : String} {e : AExpr}
    {env : ExecEnv} (hF : FlagInv S σ V) (hx : look V' x = some (e.eval env V σ))
    (hy : ∀ y, y ≠ x → look V' y = look V y) :
    FlagInv { S with flags := setFlag S x (isFlagE S e) } σ V' := by
  refine ⟨hF.1, fun hg y hy' => ?_⟩
  by_cases hyx : y = x
  · subst hyx
    simp only [setFlag] at hy'
    split at hy'
    · rename_i hfl
      rw [hx]; exact isFlagE_zero hF hg env e hfl
    · simp at hy'
  · rw [hy y hyx]
    have hm : y ∈ S.flags := by
      unfold setFlag at hy'
      split at hy'
      · simp only [List.mem_cons, List.mem_filter] at hy'
        rcases hy' with h | h
        · exact absurd h hyx
        · exact h.1
      · simp only [List.mem_filter] at hy'; exact hy'.1
    exact hF.2 hg y hm

/-- **The rule for `if c`, entering the body**: when `c ≠ 0`, the body may start clean if `c` is
    a flag expression. -/
theorem FlagInv.enterIf {S : SState} {σ : Store} {V : Vars} {c : AExpr} {env : ExecEnv}
    (hF : FlagInv S σ V) (hc : c.eval env V σ ≠ 0) : FlagInv (bodyS S c) σ V := by
  simp only [bodyS]
  split
  · rename_i hfl
    refine ⟨fun _ => ?_, hF.2⟩
    exact Classical.byContradiction fun hg => hc (isFlagE_zero hF hg env c hfl)
  · exact hF

/-- **The rule for `if c`, skipping the body**: when `c = 0`, the path is clean if `c` is
    `iszero` of a flag expression. -/
theorem FlagInv.skipIf {S : SState} {σ : Store} {V : Vars} {c : AExpr} {env : ExecEnv}
    (hF : FlagInv S σ V) (hc : c.eval env V σ = 0) : FlagInv (skipS S c) σ V := by
  simp only [skipS]
  split
  · rename_i hfl
    refine ⟨fun _ => ?_, hF.2⟩
    refine Classical.byContradiction fun hg => ?_
    cases c with
    | op1 o e =>
        cases o with
        | iszero =>
            simp only [skipClean] at hfl
            have h0 := isFlagE_zero hF hg env e hfl
            simp only [AExpr.eval, Op1.eval, h0] at hc
            exact absurd hc (by decide)
        | not => simp [skipClean] at hfl
    | _ => simp [skipClean] at hfl
  · exact hF

/-- `bodyS` keeps the scope. -/
theorem bodyS_ns (S : SState) (c : AExpr) : (bodyS S c).ns = S.ns := by
  simp only [bodyS]; split <;> rfl

/-- `skipS` keeps the scope. -/
theorem skipS_ns (S : SState) (c : AExpr) : (skipS S c).ns = S.ns := by
  simp only [skipS]; split <;> rfl

/-- The invariant at `S` gives it at `bodyS S c` when `c ≠ 0`. -/
theorem Inv.enterIf {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    {c : AExpr} (h : Inv L env S σ V st) (hc : c.eval env V σ ≠ 0) : Inv L env (bodyS S c) σ V st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hF := h7.enterIf hc
  simp only [bodyS] at hF ⊢
  split
  · exact ⟨h1, h2, h3, h4, h5, h6, by simpa [*] using hF⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The invariant at `S` gives it at `skipS S c` when `c = 0`. -/
theorem Inv.skipIf {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    {c : AExpr} (h : Inv L env S σ V st) (hc : c.eval env V σ = 0) : Inv L env (skipS S c) σ V st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  have hF := h7.skipIf hc
  simp only [skipS] at hF ⊢
  split
  · exact ⟨h1, h2, h3, h4, h5, h6, by simpa [*] using hF⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- The flag invariant ignores memory: it only reads `clean`, the flags, the ghost and `V`. -/
theorem FlagInv.ghost_eq {S S' : SState} {σ σ' : Store} {V : Vars} (h : FlagInv S σ V)
    (hc : S'.clean = S.clean) (hf : S'.flags = S.flags) (hg : σ' ghost = σ ghost) :
    FlagInv S' σ' V :=
  ⟨fun h1 => by rw [hg]; exact h.1 (hc ▸ h1), fun h2 x hx => h.2 (hg ▸ h2) x (hf ▸ hx)⟩

/-- Not clean with no flags: the flag invariant holds of every store and variables. -/
theorem FlagInv.none (S : SState) (σ : Store) (V : Vars) (hc : S.clean = false) (hf : S.flags = []) :
    FlagInv S σ V :=
  ⟨fun h => absurd (hc ▸ h) (by decide), fun _ x hx => absurd (hf ▸ hx) (List.not_mem_nil)⟩

end Proto.AC
