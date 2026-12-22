import Proto.Blocks.Check

/-!
# Proto.Kernel.Expr: word expressions over Yul variables and memory slots

## Purpose
The `Word` kernel of PLAN §5.6 for the kernel experiment: one expression syntax `WExpr` (Yul
variables, memory slots, calldata, `add`, `lt`, `addmod`, `mulmod`), one emitter, one meaning,
one static evaluator, and one lemma covering every expression. Unlike `FExpr`, variables are any
bound Yul variable (locals included), not only the long-lived ones.

## Main definitions
* `look`, `vset`: variable lookup and update on a plain list (definitionally the vendored
  `VEnv.get` / `VEnv.set`).
* `WExpr`, `WExpr.toYul`, `WExpr.eval`, `WExpr.stat`, `WExpr.ok`, `WExpr.depth`.

## Main statements
* `look_cons`, `look_vset_same`, `look_vset_ne`, `vset_names`: the variable algebra.
* `WExpr.stat_sound`: a statically known value is the value.
* `WExpr.wpVal`: every well-scoped expression evaluates to its meaning and changes nothing a
  post-condition sees.

## Proof strategy
`WExpr.wpVal`: structural induction, one rule of `Proto.Blocks.Value` per constructor.
`stat_sound`: structural induction.

## Assumptions
None.

## References
PLAN §5.6 (Kernels: `Word`), SPEC §5.7.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge

/-! ### Variables -/

/-- Innermost binding of `x` in `V` (as the vendored `VEnv.get`). -/
def look (V : List (String × U256)) (x : String) : Option U256 :=
  (V.find? (fun p => p.1 = x)).map (·.2)

/-- Update the innermost binding of `x` (as the vendored `VEnv.set`). -/
def vset : List (String × U256) → String → U256 → List (String × U256)
  | [], _, _ => []
  | (y, w) :: rest, x, v => if y = x then (x, v) :: rest else (y, w) :: vset rest x v

/-- `look` is the vendored lookup. -/
theorem look_eq {O : Oracles} (V : List (String × U256)) (x : String) :
    VEnv.get (D := YD O) V x = look V x := rfl

/-- `vset` is the vendored update. -/
theorem vset_eq {O : Oracles} (V : List (String × U256)) (x : String) (v : U256) :
    VEnv.set (D := YD O) V x v = vset V x v := by
  induction V with
  | nil => rfl
  | cons p V ih => obtain ⟨y, w⟩ := p; simp only [VEnv.set, vset, ih]

/-- Lookup through a new innermost binding. -/
theorem look_cons (x y : String) (v : U256) (V : List (String × U256)) :
    look ((x, v) :: V) y = if x = y then some v else look V y := by
  by_cases h : x = y <;> simp [look, List.find?, h]

/-- After `vset`, a bound variable has the new value. -/
theorem look_vset_same (V : List (String × U256)) (x : String) (v : U256)
    (hx : x ∈ V.map Prod.fst) : look (vset V x v) x = some v := by
  induction V with
  | nil => simp at hx
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      by_cases h : y = x
      · subst h; simp [vset, look_cons]
      · simp only [List.map_cons, List.mem_cons] at hx
        simp only [vset, h, if_false, look_cons]
        exact ih (hx.resolve_left (Ne.symm h))

/-- `vset` of `x` does not change other variables. -/
theorem look_vset_ne (V : List (String × U256)) (x y : String) (v : U256) (h : x ≠ y) :
    look (vset V x v) y = look V y := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz; simp [vset, look_cons, h]
      · simp only [vset, hz, if_false, look_cons, ih]

/-- `vset` keeps the list of names. -/
theorem vset_names (V : List (String × U256)) (x : String) (v : U256) :
    (vset V x v).map Prod.fst = V.map Prod.fst := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      by_cases hz : z = x
      · subst hz; simp [vset]
      · simp [vset, hz, ih]

/-- A name in the list is bound. -/
theorem look_some_of_mem (V : List (String × U256)) (x : String) (hx : x ∈ V.map Prod.fst) :
    ∃ v, look V x = some v := by
  induction V with
  | nil => simp at hx
  | cons p V ih =>
      obtain ⟨z, w⟩ := p
      rw [look_cons]
      by_cases hz : z = x
      · exact ⟨w, by simp [hz]⟩
      · simp only [hz, if_false]
        simp only [List.map_cons, List.mem_cons] at hx
        exact ih (hx.resolve_left (Ne.symm hz))

/-! ### Expressions -/

/-- Word expressions of straight-line code. -/
inductive WExpr
  /-- A number literal. -/
  | lit (c : Nat)
  /-- A bound Yul variable (local or long-lived). -/
  | var (x : String)
  /-- Memory word `i` of region `r`, read by `mload` at its literal address. -/
  | load (r : RegionName) (i : Nat)
  /-- `calldataload(a)`. -/
  | cd (a : WExpr)
  /-- `add(a, b)`, wrapping. -/
  | add (a b : WExpr)
  /-- `lt(a, b)`, unsigned, as 0/1. -/
  | lt (a b : WExpr)
  /-- `addmod(a, b, r)`. -/
  | addmod (a b : WExpr)
  /-- `mulmod(a, b, r)`. -/
  | mulmod (a b : WExpr)
  deriving DecidableEq, Repr

/-- **Emitter** of expressions. The modulus of `addmod`/`mulmod` is the variable `r`. -/
def WExpr.toYul (L : Layout) : WExpr → Expr Op
  | .lit c => .lit (.number c)
  | .var x => .var x
  | .load r i => .builtin .mload [.lit (.number (L.addr r i))]
  | .cd a => .builtin .calldataload [a.toYul L]
  | .add a b => .builtin .add [a.toYul L, b.toYul L]
  | .lt a b => .builtin .lt [a.toYul L, b.toYul L]
  | .addmod a b => .builtin .addmod [a.toYul L, b.toYul L, .var "r"]
  | .mulmod a b => .builtin .mulmod [a.toYul L, b.toYul L, .var "r"]

/-- **Meaning** of an expression on calldata `cd`, variables `V` and store `σ`, exactly as the
    EVM computes it. An unbound variable reads 0 (`WExpr.ok` excludes that case). -/
def WExpr.eval (cd : List UInt8) (V : List (String × U256)) (σ : Store) : WExpr → U256
  | .lit c => BitVec.ofNat 256 c
  | .var x => (look V x).getD 0
  | .load r i => σ (.mem r i)
  | .cd a => wordFrom cd (a.eval cd V σ).toNat
  | .add a b => a.eval cd V σ + b.eval cd V σ
  | .lt a b => b2w ((a.eval cd V σ).ult (b.eval cd V σ))
  | .addmod a b => wAddmod (a.eval cd V σ) (b.eval cd V σ) ((look V "r").getD 0)
  | .mulmod a b => wMulmod (a.eval cd V σ) (b.eval cd V σ) ((look V "r").getD 0)

/-- **Static value** under known variable values `K` (constant folding): `some v` when the value
    does not depend on data. This is how the generator "computes every address" (PLAN §5.6). -/
def WExpr.stat (K : List (String × U256)) : WExpr → Option U256
  | .lit c => some (BitVec.ofNat 256 c)
  | .var x => look K x
  | .add a b => do let u ← a.stat K; let w ← b.stat K; pure (u + w)
  | .lt a b => do let u ← a.stat K; let w ← b.stat K; pure (b2w (u.ult w))
  | _ => none

/-- **Scoping check**: every variable read is bound (`ns` are the bound names; `addmod`/`mulmod`
    also read `r`), and every memory slot read is valid and meaningful (in `D`). -/
def WExpr.ok (L : Layout) (ns : List String) (D : List Slot) : WExpr → Bool
  | .lit _ => true
  | .var x => decide (x ∈ ns)
  | .load r i => decide (Slot.mem r i ∈ D) && (Slot.mem r i).valid L
  | .cd a => a.ok L ns D
  | .add a b | .lt a b => a.ok L ns D && b.ok L ns D
  | .addmod a b | .mulmod a b => a.ok L ns D && b.ok L ns D && decide ("r" ∈ ns)

/-- Fuel enough to evaluate (an upper bound). -/
def WExpr.depth : WExpr → Nat
  | .lit _ | .var _ => 1
  | .load _ _ => 3
  | .cd a => a.depth + 3
  | .add a b | .lt a b => max a.depth b.depth + 4
  | .addmod a b | .mulmod a b => max a.depth b.depth + 5

/-- Known values `K` are true of the environment `V`. -/
def KOk (K V : List (String × U256)) : Prop := ∀ x v, look K x = some v → look V x = some v

/-- **Static values are values.** If `stat K e = some v` and `K` is true of `V`, then `e`
    evaluates to `v`, whatever the calldata and store. *Used in:* the address check of `mstore`
    in `Straight.triple`. -/
theorem WExpr.stat_sound {K V : List (String × U256)} (hK : KOk K V) (cd : List UInt8)
    (σ : Store) : ∀ (e : WExpr) (v : U256), e.stat K = some v → e.eval cd V σ = v := by
  intro e
  induction e with
  | lit c => intro v h; cases h; rfl
  | var x => intro v h; simp only [WExpr.eval, hK x v h, Option.getD_some]
  | add a b iha ihb =>
      intro v h
      simp only [WExpr.stat, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      simp only [WExpr.eval, iha u hu, ihb w hw]
  | lt a b iha ihb =>
      intro v h
      simp only [WExpr.stat, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at h
      obtain ⟨u, hu, w, hw, rfl⟩ := h
      simp only [WExpr.eval, iha u hu, ihb w hw]
  | load => intro v h; cases h
  | cd => intro v h; cases h
  | addmod => intro v h; cases h
  | mulmod => intro v h; cases h

/-- Every expression needs fuel at least 1. -/
theorem WExpr.depth_pos (e : WExpr) : 1 ≤ e.depth := by
  cases e <;> simp [WExpr.depth] <;> omega

/-- **One lemma for every expression (the `Word` kernel).**
    * Statement: from any state `Same` as `st0`, whose memory holds `σ` on `D` and whose variables
      are `V`, a well-scoped `e` evaluates to `e.eval st0.env.calldata V σ`, ending `Same`.
    * Hypotheses: `hns` names in `ns` are bound in `V` (else `var` is stuck); `hmem` memory holds
      the store on `D`; `e.ok` (scoping, valid addresses).
    * Does not say: anything about field arithmetic (the meaning is word arithmetic).
    * Used in: every statement of `Straight.triple`. -/
theorem WExpr.wpVal {O : Oracles} (funs : FunEnv (YD O)) (L : Layout) (σ : Store) (D : List Slot)
    (ns : List String) (V : List (String × U256)) (st0 : EvmState)
    (hns : ∀ x ∈ ns, ∃ v, look V x = some v)
    (hmem : ∀ r i, Slot.mem r i ∈ D → loadWord st0.memory (L.addr r i) = σ (.mem r i)) :
    ∀ e : WExpr, e.ok L ns D = true →
      WpVal funs V e.depth st0 (e.toYul L) (e.eval st0.env.calldata V σ) := by
  -- Strategy: induction on `e`; each constructor is one rule of `Proto.Blocks.Value`; the
  -- executable step of each built-in is computed by `rfl`. Fuel: `mono` and `omega`.
  have hvar : ∀ x ∈ ns, WpVal (O := O) funs V 1 st0 (.var x) ((look V x).getD 0) := by
    intro x hx
    obtain ⟨v, hv⟩ := hns x hx
    rw [hv]; exact WpVal.var st0 (by rw [look_eq]; exact hv)
  intro e
  induction e with
  | lit c => intro _; exact WpVal.lit st0 c
  | var x => intro h; exact hvar x (by simpa [WExpr.ok] using h)
  | load r i =>
      intro h
      simp only [WExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      have hlt := L.addr_lt (by simpa [Slot.valid] using h.2)
      refine WpVal.builtin (WpArgs.cons (WpVal.lit st0 _) (WpArgs.nil st0)) ?_
      intro st hst
      refine ⟨touchMemory st (BitVec.ofNat 256 (L.addr r i)).toNat 32,
        hst.trans (same_touch _ _ _), ?_⟩
      rw [exec_mload, toNat_ofNat_small (by omega), hst.1, hmem r i h.1]
      rfl
  | cd a ih =>
      intro h
      refine (WpVal.builtin (WpArgs.cons (ih h) (WpArgs.nil st0)) ?_).mono
        (by have := a.depth_pos; simp only [WExpr.depth]; omega)
      intro st hst
      exact ⟨st, hst, by rw [← hst.2.1]; rfl⟩
  | add a b iha ihb =>
      intro h
      simp only [WExpr.ok, Bool.and_eq_true] at h
      refine (WpVal.builtin (WpArgs.cons (iha h.1) (WpArgs.cons (ihb h.2) (WpArgs.nil st0)))
        (fun st hst => ⟨st, hst, rfl⟩)).mono ?_
      have := a.depth_pos; have := b.depth_pos
      simp only [WExpr.depth]; omega
  | lt a b iha ihb =>
      intro h
      simp only [WExpr.ok, Bool.and_eq_true] at h
      refine (WpVal.builtin (WpArgs.cons (iha h.1) (WpArgs.cons (ihb h.2) (WpArgs.nil st0)))
        (fun st hst => ⟨st, hst, rfl⟩)).mono ?_
      have := a.depth_pos; have := b.depth_pos
      simp only [WExpr.depth]; omega
  | addmod a b iha ihb =>
      intro h
      simp only [WExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      refine (WpVal.builtin (WpArgs.cons (iha h.1.1) (WpArgs.cons (ihb h.1.2)
        (WpArgs.cons (hvar "r" h.2) (WpArgs.nil st0))))
        (fun st hst => ⟨st, hst, exec_addmod O _ _ _ st⟩)).mono ?_
      have := a.depth_pos; have := b.depth_pos
      simp only [WExpr.depth]; omega
  | mulmod a b iha ihb =>
      intro h
      simp only [WExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      refine (WpVal.builtin (WpArgs.cons (iha h.1.1) (WpArgs.cons (ihb h.1.2)
        (WpArgs.cons (hvar "r" h.2) (WpArgs.nil st0))))
        (fun st hst => ⟨st, hst, exec_mulmod O _ _ _ st⟩)).mono ?_
      have := a.depth_pos; have := b.depth_pos
      simp only [WExpr.depth]; omega

end Proto
