import Proto.Code.Mono

/-!
# Proto.Code.LoopGen: lower-bound acceptance triples and the generic loop rule

## Purpose
The generic tools for proving "the check accepts this code for every parameter value": a small
Hoare-like calculus whose assertions are *lower bounds* on the checker's static state, and one
rule for counted loops whose iterations are described by a family of lower bounds `T j`, with the
body checked once for a symbolic iteration `j`.

## Main definitions
* `Acc C fs S cs T`: from every static state above `S`, the check accepts the list `cs`, no run
  leaves, and the normal exit state (if any run gets there) is above `T`.
* `Acc1 C fs S x T`: the same for one statement.

## Main statements
* `checkL_index`: a successful list check does not depend on the starting index.
* `Acc1.of_check`, `Acc.of_check`: one exact evaluation from `S` gives the triple for every state
  above `S` (this is where monotonicity, `Proto.Code.Mono`, is used).
* `Acc.nil`, `Acc.cons`, `Acc.weaken`, `Acc1.weaken`, `Acc1.block`: composition.
* `Acc1.forN`: **the loop rule**. Hypotheses, each for a symbolic iteration `j < n`: the
  condition is statically non-zero at `T j` (and zero at `T n`); the body block goes from `T j`
  to above `U j`; the post block goes from `U j` to above `T (j + 1)`.

## Proof strategy
`Acc1.forN`: induction on the number of remaining iterations, following `loopChk` step by step;
each step uses the hypotheses at the current lower bound and monotonicity at the actual state.

## Assumptions
`OMono C.L C.OT` where an exact evaluation is lifted (`of_check`).

## References
SPEC §5.6; round 1's `readEvalsK_facts` (`Proto.Kernel.Instances`), which this replaces.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- **Lower-bound acceptance triple for a list.** -/
def Acc (C : Ctx) (fs : Option (List String)) (S : SState) (cs : List ACode) (T : SState) : Prop :=
  ∀ S', SLe C.L S S' → ∃ R, checkL C fs S' 0 cs = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx

/-- **Lower-bound acceptance triple for one statement.** -/
def Acc1 (C : Ctx) (fs : Option (List String)) (S : SState) (x : ACode) (T : SState) : Prop :=
  ∀ S', SLe C.L S S' → ∃ R, x.check C fs S' = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx

/-- `bindE` of a success. -/
@[simp] theorem bindE_ok_eq {α β : Type} (a : α) (f : α → Except CErr β) : bindE (.ok a) f = f a := rfl

/-- `atE` of a success. -/
@[simp] theorem atE_ok_eq {α : Type} (k : Nat) (a : α) : atE k (.ok a : Except CErr α) = .ok a := rfl

/-- A successful list check gives the same result from any starting index (the index only
    labels errors). -/
theorem checkL_index (C : Ctx) (fs : Option (List String)) :
    ∀ (cs : List ACode) (S : SState) (k k' : Nat) (R : CRes),
      checkL C fs S k cs = .ok R → checkL C fs S k' cs = .ok R
  | [], S, k, k', R, h => by simpa [checkL] using h
  | x :: cs, S, k, k', R, h => by
      simp only [checkL] at h ⊢
      obtain ⟨R1, h1, h⟩ := bindE_ok h
      rw [atE_ok_iff.mpr (atE_ok h1), bindE_ok_eq]
      split at h
      · exact h
      · rename_i S1 hn
        obtain ⟨R2, h2, h⟩ := bindE_ok h
        rw [checkL_index C fs cs S1 (k + 1) (k' + 1) R2 h2]
        exact h

/-- The check of a block is the check of its body, then the scope exit. -/
theorem check_block_eq (C : Ctx) (fs : Option (List String)) (S : SState) (b : List ACode) :
    (ACode.block b).check C fs S = bindE (checkL C fs S 0 b) (exitBlock S.ns) := by
  simp only [ACode.check]

/-- **One exact evaluation gives the triple** (one statement): if the check accepts `x` from `S`
    with no leave exit and a normal exit above `T`, then so it does from every state above `S`. -/
theorem Acc1.of_check {C : Ctx} (hO : OMono C.L C.OT) {fs : Option (List String)} {S T : SState}
    {x : ACode} (h : ∃ R, x.check C fs S = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx) :
    Acc1 C fs S x T := by
  obtain ⟨R, hR, hlv, hnx⟩ := h
  intro S' hS
  obtain ⟨R', hR', hle⟩ := check_mono C hO x fs S S' R hR hS
  refine ⟨R', hR', ?_, hnx.trans hle.1⟩
  have h2 := hle.2
  rw [hlv] at h2
  exact OLe.of_none h2

/-- **One exact evaluation gives the triple** (a list). -/
theorem Acc.of_check {C : Ctx} (hO : OMono C.L C.OT) {fs : Option (List String)} {S T : SState}
    {cs : List ACode} (h : ∃ R, checkL C fs S 0 cs = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx) :
    Acc C fs S cs T := by
  obtain ⟨R, hR, hlv, hnx⟩ := h
  intro S' hS
  obtain ⟨R', hR', hle⟩ := checkL_mono C hO cs fs S S' 0 R hR hS
  refine ⟨R', hR', ?_, hnx.trans hle.1⟩
  have h2 := hle.2
  rw [hlv] at h2
  exact OLe.of_none h2

/-- A weaker post-state. -/
theorem Acc.weaken {C : Ctx} {fs : Option (List String)} {S T T' : SState} {cs : List ACode}
    (h : Acc C fs S cs T) (hT : SLe C.L T' T) : Acc C fs S cs T' := by
  intro S' hS
  obtain ⟨R, h1, h2, h3⟩ := h S' hS
  exact ⟨R, h1, h2, (OLe.of_sle hT).trans h3⟩

/-- A weaker post-state (one statement). -/
theorem Acc1.weaken {C : Ctx} {fs : Option (List String)} {S T T' : SState} {x : ACode}
    (h : Acc1 C fs S x T) (hT : SLe C.L T' T) : Acc1 C fs S x T' := by
  intro S' hS
  obtain ⟨R, h1, h2, h3⟩ := h S' hS
  exact ⟨R, h1, h2, (OLe.of_sle hT).trans h3⟩

/-- A stronger pre-state. -/
theorem Acc1.strengthen {C : Ctx} {fs : Option (List String)} {S S0 T : SState} {x : ACode}
    (h : Acc1 C fs S0 x T) (hS : SLe C.L S0 S) : Acc1 C fs S x T :=
  fun S' hS' => h S' (hS.trans hS')

/-- The empty list. -/
theorem Acc.nil {C : Ctx} {fs : Option (List String)} {S T : SState} (h : SLe C.L T S) :
    Acc C fs S [] T := by
  intro S' hS
  exact ⟨_, rfl, rfl, OLe.of_sle (h.trans hS)⟩

/-- **Sequencing.** -/
theorem Acc.cons {C : Ctx} {fs : Option (List String)} {S T1 T2 : SState} {x : ACode}
    {cs : List ACode} (h1 : Acc1 C fs S x T1) (h2 : Acc C fs T1 cs T2) : Acc C fs S (x :: cs) T2 := by
  intro S' hS
  obtain ⟨R1, hR1, hlv1, hnx1⟩ := h1 S' hS
  simp only [checkL]
  rw [atE_ok_iff.mpr hR1, bindE_ok_eq]
  cases hn : R1.nx with
  | none => exact ⟨_, rfl, hlv1, trivial⟩
  | some S1 =>
      rw [hn] at hnx1
      obtain ⟨R2, hR2, hlv2, hnx2⟩ := h2 S1 hnx1
      dsimp only
      rw [checkL_index C fs cs S1 0 (0 + 1) R2 hR2, hlv1]
      refine ⟨⟨R2.nx, R2.lv⟩, ?_, hlv2, hnx2⟩
      simp only [bindE_ok_eq, hlv2, joinO]

/-- **A block**: its body's triple, then the scope exit of the lower bound. -/
theorem Acc1.block {C : Ctx} {fs : Option (List String)} {S T T' : SState} {b : List ACode}
    (h : Acc C fs S b T) (he : exitTo S.ns T = .ok T') : Acc1 C fs S (.block b) T' := by
  intro S' hS
  obtain ⟨R, hR, hlv, hnx⟩ := h S' hS
  rw [check_block_eq, hR, hS.ns]
  simp only [bindE, exitBlock]
  cases hn : R.nx with
  | none => exact ⟨_, rfl, hlv, trivial⟩
  | some Sn =>
      rw [hn] at hnx
      obtain ⟨T'', he', hle⟩ := exitTo_mono he hnx
      dsimp only
      rw [he']
      exact ⟨_, rfl, hlv, hle⟩

open YulSemantics.SyntaxEq in
/-- **The loop rule.** In words: the check accepts `for { init } c { post } { body }` (run `n`
    times) from every state above `S`, with no leave exit and a normal exit above `Tend`, if

    * `herase`: every iteration's annotated body and post erase to iteration 0's (a closed fact,
      usually `fun _ => rfl`);
    * `hinit`: `init` goes from `S` to above `T 0`;
    * `hcond`/`hlast`: at `T j` the condition passes the expression check and is statically
      non-zero for `j < n`, zero for `j = n`;
    * `hbody`: for each `j < n`, the body block goes from `T j` to above `U j`;
    * `hpost`: for each `j < n`, the post block goes from `U j` to above `T (j + 1)`;
    * `hexit`: leaving the loop's scope from `T n` gives `Tend`.

    The hypotheses are about the lower bounds `T j`, `U j` only, for a symbolic `j`: they are
    proved once, not per iteration. The actual states of the check, which differ from the lower
    bounds (they carry growing lists), are handled by monotonicity inside the `Acc1` hypotheses.

    What it does not say: anything about a loop with a `leave` (the rule requires none). -/
theorem Acc1.forN {C : Ctx} {fs : Option (List String)} {S Tend : SState} {n : Nat}
    {init : List ACode} {ce : AExpr} {post body : Nat → List ACode} (T U : Nat → SState)
    (herase : ∀ i, (stmtsBeq (emitL C.OT (body i)) (emitL C.OT (body 0)) &&
      stmtsBeq (emitL C.OT (post i)) (emitL C.OT (post 0))) = true)
    (hinit : Acc C fs S init (T 0))
    (hcond : ∀ j < n, ce.ok C.L (T j) = true ∧ ∃ v, ce.stat (T j).K = some v ∧ v ≠ 0)
    (hlast : ce.ok C.L (T n) = true ∧ ce.stat (T n).K = some 0)
    (hbody : ∀ j < n, Acc1 C fs (T j) (.block (body j)) (U j))
    (hpost : ∀ j < n, Acc1 C fs (U j) (.block (post j)) (T (j + 1)))
    (hexit : exitTo S.ns (T n) = .ok Tend) :
    Acc1 C fs S (.forN n init ce post body) Tend := by
  -- Strategy: see the module header.
  intro S' hS
  let chkB : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (body i)) (exitBlock T.ns)
  let chkP : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (post i)) (exitBlock T.ns)
  -- The loop part, by induction on the remaining iterations.
  have hloop : ∀ k j W, j + k = n → SLe C.L (T j) W →
      ∃ RL, loopChk C.L ce chkB chkP k j W none = .ok RL ∧ RL.lv = none ∧
        OLe C.L (some (T n)) RL.nx := by
    intro k
    induction k with
    | zero =>
        intro j W hj hW
        simp only [Nat.add_zero] at hj
        subst hj
        simp only [loopChk]
        rw [if_pos (by simp only [Bool.and_eq_true, decide_eq_true_eq]
                       exact ⟨AExpr.ok_mono hW ce hlast.1, AExpr.stat_mono hW.K ce 0 hlast.2⟩)]
        exact ⟨_, rfl, rfl, OLe.of_sle hW⟩
    | succ k ih =>
        intro j W hj hW
        have hjn : j < n := by omega
        obtain ⟨hok, v, hv, hv0⟩ := hcond j hjn
        simp only [loopChk]
        rw [if_pos (AExpr.ok_mono hW ce hok), AExpr.stat_mono hW.K ce v hv]
        dsimp only
        rw [if_pos hv0]
        obtain ⟨Rb, hRb, hlvb, hnxb⟩ := hbody j hjn W hW
        have hRb' : chkB j W = .ok Rb := by rw [← hRb, check_block_eq]
        rw [atE_ok_iff.mpr hRb']
        simp only [bindE_ok_eq, hlvb, joinO]
        cases hn : Rb.nx with
        | none => exact ⟨_, rfl, rfl, trivial⟩
        | some Sb =>
            rw [hn] at hnxb
            obtain ⟨Rp, hRp, hlvp, hnxp⟩ := hpost j hjn Sb hnxb
            have hRp' : chkP j Sb = .ok Rp := by rw [← hRp, check_block_eq]
            dsimp only
            rw [atE_ok_iff.mpr hRp']
            simp only [bindE_ok_eq, hlvp, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
            cases hp : Rp.nx with
            | none => exact ⟨_, rfl, rfl, trivial⟩
            | some Sp =>
                rw [hp] at hnxp
                exact ih (j + 1) Sp (by omega) hnxp
  -- The whole statement.
  simp only [ACode.check]
  rw [if_neg (by simp only [Bool.not_eq_true', List.all_eq_false]; simp [herase])]
  obtain ⟨Ri, hRi, hlvi, hnxi⟩ := hinit S' hS
  rw [hRi]
  simp only [bindE_ok_eq, hlvi, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  cases hn : Ri.nx with
  | none => exact ⟨_, rfl, rfl, trivial⟩
  | some Si =>
      rw [hn] at hnxi
      obtain ⟨RL, hRL, hlvL, hnxL⟩ := hloop n 0 Si (by omega) hnxi
      dsimp only
      rw [show loopChk C.L ce (fun i T => bindE (checkL C fs T 0 (body i)) (exitBlock T.ns))
        (fun i T => bindE (checkL C fs T 0 (post i)) (exitBlock T.ns)) n 0 Si none = .ok RL from hRL]
      simp only [bindE_ok_eq, exitBlock]
      cases hm : RL.nx with
      | none => exact ⟨_, rfl, hlvL, trivial⟩
      | some Sn =>
          rw [hm] at hnxL
          obtain ⟨T'', he', hle⟩ := exitTo_mono hexit hnxL
          rw [hS.ns]
          dsimp only
          rw [he']
          exact ⟨_, rfl, hlvL, hle⟩

/-! ### Evaluating the check on symbolic states: one equation per statement form

These are conditional rewrite rules: `simp` uses them to compute the check of straight-line code
from a static state whose lists have symbolic tails, discharging the side conditions (scope
membership, static values) by `simp` itself. -/

/-- `let x := e` from any state where it is accepted. -/
theorem check_letE_ok {C : Ctx} {fs : Option (List String)} {S : SState} {x : String} {e : AExpr}
    (he : e.ok C.L S = true) (hx : x ∉ S.ns) :
    (ACode.letE x e).check C fs S = .ok ⟨some ⟨x :: S.ns, kset S.K x (e.stat S.K), S.D⟩, none⟩ := by
  simp only [ACode.check]
  rw [if_pos (by simp [he, hx])]

/-- `x := e` from any state where it is accepted. -/
theorem check_assign_ok {C : Ctx} {fs : Option (List String)} {S : SState} {x : String} {e : AExpr}
    (he : e.ok C.L S = true) (hx : x ∈ S.ns) :
    (ACode.assign x e).check C fs S = .ok ⟨some ⟨S.ns, kset S.K x (e.stat S.K), S.D⟩, none⟩ := by
  simp only [ACode.check]
  rw [if_pos (by simp [he, hx])]

/-- `calldatacopy(dst, src, 32 w)` into `r[i…]` from any state where it is accepted. -/
theorem check_copyCd_ok {C : Ctx} {fs : Option (List String)} {S : SState} {dst src : AExpr}
    {r : RegionName} {i w : Nat} (hd : dst.ok C.L S = true) (hs : src.ok C.L S = true)
    (hw : i + w ≤ (C.L.region r).words)
    (ha : dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i))) :
    (ACode.copyCd dst r i src w).check C fs S = .ok ⟨some ⟨S.ns, S.K,
      S.D.write C.L (C.L.addr r i, 32 * w) ((List.range w).map fun k => (r, i + k))⟩, none⟩ := by
  simp only [ACode.check]
  rw [if_neg (by simp [hd, hs]), if_neg (by simp [hw]), if_pos ha]

/-- `if c { revert(0, 0) }` with `c` unknown at check time: both paths are possible and the
    state is unchanged. -/
theorem check_guard_unknown {C : Ctx} {fs : Option (List String)} {S : SState} {c : AExpr}
    (hc : c.ok C.L S = true) (hs : c.stat S.K = none) :
    (ACode.guard c).check C fs S = .ok ⟨some S, none⟩ := by
  simp only [ACode.check, checkL, atE, bindE, exitBlock, joinO]
  rw [if_neg (by simp [hc]), hs]

/-- `if c { revert(0, 0) }` with `c` statically zero: the guard never fires. -/
theorem check_guard_zero {C : Ctx} {fs : Option (List String)} {S : SState} {c : AExpr}
    (hc : c.ok C.L S = true) (hs : c.stat S.K = some 0) :
    (ACode.guard c).check C fs S = .ok ⟨some S, none⟩ := by
  simp only [ACode.check]
  rw [if_neg (by simp [hc]), hs]
  rfl

/-- A statement with a normal exit and no leave exit, followed by a list. -/
theorem checkL_cons_ok {C : Ctx} {fs : Option (List String)} {S S1 : SState} {k : Nat} {x : ACode}
    {cs : List ACode} (h : x.check C fs S = .ok ⟨some S1, none⟩) :
    checkL C fs S k (x :: cs) = checkL C fs S1 (k + 1) cs := by
  simp only [checkL, h, atE, bindE_ok_eq]
  cases checkL C fs S1 (k + 1) cs with
  | error e => rfl
  | ok R2 => simp only [bindE_ok_eq, joinO]

/-- The empty list. -/
theorem checkL_nil_eq (C : Ctx) (fs : Option (List String)) (S : SState) (k : Nat) :
    checkL C fs S k [] = .ok ⟨some S, none⟩ := by
  simp only [checkL]

/-- Known values restricted to a scope (what `exitTo` computes). -/
def scopeK (ns : List String) (K : List (String × U256)) : List (String × U256) :=
  K.filter (fun p => decide (p.1 ∈ ns))

/-- Lookup in `scopeK`. -/
theorem look_scopeK (ns : List String) (K : List (String × U256)) (x : String) :
    look (scopeK ns K) x = if x ∈ ns then look K x else none :=
  look_filter_names K ns x

/-- Leaving a scope whose names are a suffix. -/
theorem exitTo_cons {ns : List String} {S : SState} {xs : List String} (h : S.ns = xs ++ ns) :
    exitTo ns S = .ok ⟨ns, scopeK ns S.K, S.D⟩ := by
  simp only [exitTo]
  rw [if_pos (by rw [h]; simp)]
  rfl

/-- Leaving to the same scope. -/
theorem exitTo_same {ns : List String} {S : SState} (h : S.ns = ns) :
    exitTo ns S = .ok ⟨ns, scopeK ns S.K, S.D⟩ := exitTo_cons (xs := []) (by simpa using h)

/-- Leaving to the same scope (a state given by its fields). -/
theorem exitTo_mk (ns : List String) (K : List (String × U256)) (D : DSet) :
    exitTo ns ⟨ns, K, D⟩ = .ok ⟨ns, scopeK ns K, D⟩ := exitTo_same rfl

/-- Lookup in the empty list. -/
@[simp] theorem look_nil (x : String) : look [] x = none := rfl

/-- Known values a block keeps: those of names in scope that it does not change (`N`). The
    frame part of a lower bound. -/
def keepK (N : List String) (S : SState) : List (String × U256) :=
  S.K.filter fun p => decide (p.1 ∉ N) && decide (p.1 ∈ S.ns)

/-- Lookup in `keepK`. -/
theorem look_keepK (N : List String) (S : SState) (y : String) :
    look (keepK N S) y = if y ∉ N ∧ y ∈ S.ns then look S.K y else none := by
  have := look_filter_pred S.K (fun x => decide (x ∉ N) && decide (x ∈ S.ns)) y
  simp only [keepK] at this ⊢
  rw [this]
  simp

/-- `tr[i] + 32` is `tr[i+1]`. -/
theorem addr_succ (L : Layout) (r : RegionName) (i : Nat) :
    BitVec.ofNat 256 (L.addr r i) + 32#256 = BitVec.ofNat 256 (L.addr r (i + 1)) := by
  rw [BitVec.ofNat_add_ofNat]
  simp only [Layout.addr]
  congr 1

/-- `r[i] + 32 k` is `r[i+k]`. -/
theorem addr_add (L : Layout) (r : RegionName) (i k : Nat) :
    BitVec.ofNat 256 (L.addr r i) + BitVec.ofNat 256 (32 * k) = BitVec.ofNat 256 (L.addr r (i + k)) := by
  rw [BitVec.ofNat_add_ofNat]
  simp only [Layout.addr]
  congr 1
  omega

/-- An empty block leaves a state whose known names are all in scope unchanged (as a lower bound). -/
theorem Acc1.block_nil {C : Ctx} (hO : OMono C.L C.OT) {fs : Option (List String)} {S : SState}
    (hK : ∀ x v, look S.K x = some v → x ∈ S.ns) : Acc1 C fs S (.block []) S := by
  apply Acc1.of_check hO
  rw [check_block_eq, checkL_nil_eq, bindE_ok_eq]
  simp only [exitBlock]
  rw [exitTo_same rfl]
  refine ⟨_, rfl, rfl, rfl, fun x v hx => ?_, DLe.refl _ _⟩
  rw [look_scopeK, if_pos (hK x v hx)]
  exact hx

/-! ### Slot sets after runs of writes -/

/-- The slots `r[i] … r[i+w-1]`. -/
def runSlots (r : RegionName) (i w : Nat) : List (RegionName × Nat) :=
  (List.range w).map fun k => (r, i + k)

/-- Membership in a run. -/
theorem mem_runSlots {r q : RegionName} {i w j : Nat} :
    (q, j) ∈ runSlots r i w ↔ q = r ∧ i ≤ j ∧ j < i + w := by
  simp only [runSlots, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, rfl, rfl⟩; exact ⟨rfl, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩; exact ⟨j - i, by omega, rfl, by omega⟩

/-- `D` after writing the run `r[i … i+w-1]` (one interval, its slots). -/
def DSet.run (L : Layout) (D : DSet) (r : RegionName) (i w : Nat) : DSet :=
  D.write L (L.addr r i, 32 * w) (runSlots r i w)

/-- Membership after a run. -/
theorem DSet.has_run (L : Layout) (D : DSet) (r q : RegionName) (i w j : Nat) :
    (D.run L r i w).has L q j = true ↔
      (q = r ∧ i ≤ j ∧ j < i + w) ∨
        ((L.addr q j + 32 ≤ L.addr r i ∨ L.addr r i + 32 * w ≤ L.addr q j) ∧ D.has L q j = true) := by
  simp only [DSet.run, DSet.has_write, Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem,
    decide_eq_true_eq, mem_runSlots, ivDisjoint]

/-- **A run followed by the next run is (at least) the longer run.** The generic slot-set fact of
    every loop that writes consecutive slots of one region. -/
theorem DLe.run_add (L : Layout) (D : DSet) (r : RegionName) (i w w' : Nat) :
    DLe L (D.run L r i (w + w')) ((D.run L r i w).run L r (i + w) w') := by
  intro q j h
  rw [DSet.has_run] at h
  rw [DSet.has_run, DSet.has_run]
  simp only [Layout.addr] at h ⊢
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩
  · by_cases hj : i + w ≤ j
    · exact Or.inl ⟨rfl, hj, by omega⟩
    · exact Or.inr ⟨Or.inl (by omega), Or.inl ⟨rfl, h1, by omega⟩⟩
  · exact Or.inr ⟨by omega, Or.inr ⟨by omega, h2⟩⟩

/-- A single store is a run of one slot. -/
theorem DSet.write_one (L : Layout) (D : DSet) (r : RegionName) (i : Nat) :
    DLe L (D.run L r i 1) (D.write L (L.addr r i, 32) [(r, i)]) := by
  intro q j h
  rw [DSet.has_run] at h
  rw [DSet.has_write]
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq,
    List.mem_singleton, Prod.mk.injEq, ivDisjoint]
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨rfl, by omega⟩
  · exact Or.inr ⟨by omega, h2⟩

/-- Runs in byte-disjoint places commute (one direction suffices, by symmetry). -/
theorem DLe.run_comm (L : Layout) (D : DSet) (r r' : RegionName) (i w i' w' : Nat)
    (hdis : L.addr r i + 32 * w ≤ L.addr r' i' ∨ L.addr r' i' + 32 * w' ≤ L.addr r i) :
    DLe L ((D.run L r i w).run L r' i' w') ((D.run L r' i' w').run L r i w) := by
  intro q j h
  rw [DSet.has_run, DSet.has_run] at h
  rw [DSet.has_run, DSet.has_run]
  rcases h with ⟨rfl, h1, h2⟩ | ⟨h1, ⟨rfl, h3, h4⟩ | ⟨h3, h4⟩⟩
  · -- a slot of the second run lies outside the first run's bytes
    have : L.addr q j + 32 ≤ L.addr r i ∨ L.addr r i + 32 * w ≤ L.addr q j := by
      simp only [Layout.addr] at hdis ⊢; omega
    exact Or.inr ⟨this, Or.inl ⟨rfl, h1, h2⟩⟩
  · exact Or.inl ⟨rfl, h3, h4⟩
  · exact Or.inr ⟨h3, Or.inr ⟨h1, h4⟩⟩

/-- **A run followed by one store at its end is (at least) the run one longer.** -/
theorem DLe.run_succ_store (L : Layout) (D : DSet) (r : RegionName) (i w : Nat) :
    DLe L (D.run L r i (w + 1)) ((D.run L r i w).write L (L.addr r (i + w), 32) [(r, i + w)]) :=
  (DLe.run_add L D r i w 1).trans (DSet.write_one L _ r (i + w))

/-- An empty run changes nothing (as a lower bound). -/
theorem DLe.run_zero (L : Layout) (D : DSet) (r : RegionName) (i : Nat) : DLe L (D.run L r i 0) D := by
  intro q j h
  rw [DSet.has_run] at h
  rcases h with ⟨_, h1, h2⟩ | ⟨_, h2⟩
  · omega
  · exact h2

/-- Runs are monotone in the set they start from. -/
theorem DLe.run {L : Layout} {D D' : DSet} (h : DLe L D D') (r : RegionName) (i w : Nat) :
    DLe L (D.run L r i w) (D'.run L r i w) := DLe.write h _ _

end Proto.AC
