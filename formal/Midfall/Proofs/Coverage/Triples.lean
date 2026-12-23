import Midfall.Proofs.Coverage.Mono
import Midfall.Proofs.Coverage.Attr

/-!
# Midfall.Proofs.Coverage.Triples: lower-bound acceptance triples and the generic loop rule

## Purpose
The generic tools for proving "the check accepts this code for every parameter value": a small
Hoare-like calculus whose assertions are *lower bounds* on the checker's static state, one rule for
counted loops whose iterations are described by a family of lower bounds `T j` (the body checked
once for a symbolic iteration `j`), and the sequencing lemma for the check of `xs ++ ys`.

## Main definitions
* `Acc C fs S cs T`: from every static state above `S`, the check accepts the list `cs`, no run
  leaves, and the normal exit state (if any run gets there) is above `T`.
* `Acc1 C fs S x T`: the same for one statement.
* `OEqv`: equivalence of optional states (each below the other).
* `scopeK`, `scopeF`, `keepK`: the shapes lower bounds are written in.

## Main statements
* `checkL_index`: a successful list check does not depend on the starting index.
* `Acc1.of_check`, `Acc.of_check`: one exact evaluation from `S` gives the triple for every state
  above `S` (monotonicity, `Midfall.Proofs.Coverage.Mono`).
* `Acc.nil`, `Acc.cons`, `Acc.append`, `Acc.weaken`, `Acc1.weaken`, `Acc1.block`: composition.
* `Acc1.forN`: **the loop rule**.
* `Acc1.switch_sel`: a `switch` on a known value is its selected arm. `Acc1.codeCopy`: the key
  load.
* `checkL_append`: **the sequencing lemma** for the check of `xs ++ ys`, with `joinO_assoc`.
* `check_letE_ok`, `check_assign_ok`, …: the check of one statement as a rewrite rule.
* `Acc1.letE_le`, `Acc1.assign_le`, `Acc1.store_le`, `Acc1.callFlag_le`: **one rule per form of
  one-line statement**, into any bound below the state that the check computes.
* `look_keepK`, `look_scopeK`, `addr_succ`: reading lower bounds (the first two, with `botF`, are
  in the state simp set `st_simp`). Slot sets are compared with the
  propositional closed forms of `Midfall.Ir.Layout` (`DSet.has_write_iff`, …) and the tactic
  `slots`.

## Proof strategy
`Acc1.forN`: induction on the number of remaining iterations, following `loopChk` step by step; each
step uses the hypotheses at the current lower bound and monotonicity at the actual state.
`checkL_append`: induction on `xs`, re-bracketing the leave exits with `joinO_assoc`.

## Assumptions
None.

## References
SPEC §5.6, §5.8. Transcribed from prototype round 4b, `Proto/Code/LoopGen.lean`, adapted to the
five-field static state; the sequencing lemma and `Acc.append` are new.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- **Lower-bound acceptance triple for a list.** -/
def Acc (C : Ctx) (fs : Option (List String)) (S : SState) (cs : List ACode) (T : SState) : Prop :=
  ∀ S', SLe C.L S S' → ∃ R, checkL C fs S' 0 cs = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx

/-- **Lower-bound acceptance triple for one statement.** -/
def Acc1 (C : Ctx) (fs : Option (List String)) (S : SState) (x : ACode) (T : SState) : Prop :=
  ∀ S', SLe C.L S S' → ∃ R, x.check C fs S' = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx

/-! ### The bottom of the flag order

Lower bounds in coverage proofs usually say nothing about flags: they are "not clean, no flags", the
bottom of the flag order, which is below every state's flag information. -/

/-- `S` with no flag information: not clean, no flags. -/
@[st_simp] def botF (S : SState) : SState :=
  { ns := S.ns, K := S.K, D := S.D, clean := false, flags := [] }

/-- A state with no flag information is below every state on the flag side. -/
theorem FLe.of_bot {S S' : SState} (hc : S.clean = false) (hf : S.flags = []) : FLe S S' :=
  Or.inr ⟨hc, fun y hy => by rw [hf] at hy; cases hy⟩

/-- Forgetting the flag information gives a lower bound. -/
theorem SLe.botF (L : Layout) (S : SState) : SLe L (botF S) S :=
  ⟨rfl, KLe.refl _, DLe.refl _ _, FLe.of_bot rfl rfl⟩

/-- The skip path of an `if` knows at least as much as the state before it. -/
theorem SLe.skipS (L : Layout) (S : SState) (c : AExpr) : SLe L S (Midfall.Ir.skipS S c) := by
  unfold Midfall.Ir.skipS
  split
  · exact ⟨rfl, KLe.refl _, DLe.refl _ _, Or.inl rfl⟩
  · exact SLe.refl L S

/-- `bindE` of a success. -/
@[simp] theorem bindE_ok_eq {α β : Type} (a : α) (f : α → Except CErr β) : bindE (.ok a) f = f a :=
    rfl

/-- `atE` of a success. -/
@[simp] theorem atE_ok_eq {α : Type} (k : Nat) (a : α) : atE k (.ok a : Except CErr α) = .ok a :=
    rfl

/-- A successful list check gives the same result from any starting index (the index only labels
    errors). -/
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
theorem Acc1.of_check {C : Ctx} {fs : Option (List String)} {S T : SState}
    {x : ACode} (h : ∃ R, x.check C fs S = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx) :
    Acc1 C fs S x T := by
  obtain ⟨R, hR, hlv, hnx⟩ := h
  intro S' hS
  obtain ⟨R', hR', hle⟩ := check_mono C x fs S S' R hR hS
  refine ⟨R', hR', ?_, hnx.trans hle.1⟩
  have h2 := hle.2
  rw [hlv] at h2
  exact OLe.of_none h2

/-- **One exact evaluation gives the triple** (a list). -/
theorem Acc.of_check {C : Ctx} {fs : Option (List String)} {S T : SState}
    {cs : List ACode} (h : ∃ R, checkL C fs S 0 cs = .ok R ∧ R.lv = none ∧ OLe C.L (some T) R.nx) :
    Acc C fs S cs T := by
  obtain ⟨R, hR, hlv, hnx⟩ := h
  intro S' hS
  obtain ⟨R', hR', hle⟩ := checkL_mono C cs fs S S' 0 R hR hS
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
    {cs : List ACode} (h1 : Acc1 C fs S x T1) (h2 : Acc C fs T1 cs T2) : Acc C fs S (x :: cs) T2 :=
        by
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
    * `hcond`/`hlast`: at `T j` the condition passes the expression check and is statically non-zero
      for `j < n`, zero for `j = n`;
    * `hbody`: for each `j < n`, the body block goes from `T j` to above `U j`;
    * `hpost`: for each `j < n`, the post block goes from `U j` to above `T (j + 1)`;
    * `hexit`: leaving the loop's scope from `T n` gives `Tend`.

    The hypotheses are about the lower bounds `T j`, `U j` only, for a symbolic `j`: they are proved
    once, not per iteration. The actual states of the check, which differ from the lower bounds
    (they carry growing lists), are handled by monotonicity inside the `Acc1` hypotheses.

    What it does not say: anything about a loop with a `leave` (the rule requires none). -/
theorem Acc1.forN {C : Ctx} {fs : Option (List String)} {S Tend : SState} {n : Nat}
    {init : List ACode} {ce : AExpr} {post body : Nat → List ACode} (T U : Nat → SState)
    (herase : ∀ i, (stmtsBeq (emitL (body i)) (emitL (body 0)) &&
      stmtsBeq (emitL (post i)) (emitL (post 0))) = true)
    (hinit : Acc C fs S init (T 0))
    (hcond : ∀ j < n, ce.ok C.L (T j) = true ∧ ∃ v, ce.stat (T j).K = some v ∧ v ≠ 0)
    (hlast : ce.ok C.L (T n) = true ∧ ce.stat (T n).K = some 0)
    (hbody : ∀ j < n, Acc1 C fs (T j) (.block (body j)) (U j))
    (hpost : ∀ j < n, Acc1 C fs (U j) (.block (post j)) (T (j + 1)))
    (hexit : exitTo S.ns (T n) = .ok Tend) :
    Acc1 C fs S (.forN n init ce post body) Tend := by
  -- Strategy: see the module header.
  intro S' hS
  let chkB : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (body i))
      (exitBlock T.ns)
  let chkP : Nat → SState → Except CErr CRes := fun i T => bindE (checkL C fs T 0 (post i))
      (exitBlock T.ns)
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
        rw [ite_eq_left (by simp only [Bool.and_eq_true, decide_eq_true_eq]
                            exact ⟨AExpr.ok_mono hW ce hlast.1, AExpr.stat_mono hW.K ce 0 hlast.2⟩)]
        exact ⟨_, rfl, rfl, OLe.of_sle hW⟩
    | succ k ih =>
        intro j W hj hW
        have hjn : j < n := by omega
        obtain ⟨hok, v, hv, hv0⟩ := hcond j hjn
        simp only [loopChk]
        rw [ite_eq_left (AExpr.ok_mono hW ce hok), AExpr.stat_mono hW.K ce v hv]
        dsimp only
        rw [ite_eq_left hv0]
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
  rw [ite_eq_right (by simp only [Bool.not_eq_true', List.all_eq_false]; simp [herase])]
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
        (fun i T => bindE (checkL C fs T 0 (post i)) (exitBlock T.ns)) n 0 Si none = .ok RL from
            hRL]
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
    (he : e.ok C.L S = true) (hx : x ∉ S.ns) (hf : C.L.varFree x = true) :
    (ACode.letE x e).check C fs S = .ok
      ⟨some
        { ns := x :: S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
          flags := setFlag S x (isFlagE S e) }, none⟩ := by
  simp only [ACode.check]
  rw [ite_eq_left (by simp [he, hx, hf])]

/-- `x := e` from any state where it is accepted. -/
theorem check_assign_ok {C : Ctx} {fs : Option (List String)} {S : SState} {x : String} {e : AExpr}
    (he : e.ok C.L S = true) (hx : x ∈ S.ns) (hf : C.L.varFree x = true) :
    (ACode.assign x e).check C fs S = .ok
      ⟨some
        { ns := S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
          flags := setFlag S x (isFlagE S e) }, none⟩ := by
  simp only [ACode.check]
  rw [ite_eq_left (by simp [he, hx, hf])]

/-- `calldatacopy(dst, src, 32 w)` into `r[i…]` from any state where it is accepted. -/
theorem check_copyCd_ok {C : Ctx} {fs : Option (List String)} {S : SState} {dst src : AExpr}
    {r : RegionName} {i w : Nat} (hd : dst.ok C.L S = true) (hs : src.ok C.L S = true)
    (hw : i + w ≤ (C.L.region r).words) (hro : C.L.isRom r = false)
    (ha : dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i))) :
    (ACode.copyCd dst r i src w).check C fs S = .ok
      ⟨some { ns := S.ns, K := S.K, D := S.D.write C.L r i w, clean := S.clean, flags := S.flags },
        none⟩ := by
  simp only [ACode.check]
  rw [ite_eq_right (by simp [hd, hs]), ite_eq_right (by simp [hw, hro]), ite_eq_left ha]

/-- `if c { revert(0, 0) }` with `c` unknown at check time: both paths are possible; the body never
    ends normally, so the state after is the skip path's (`skipS`, which is `S` or `S` made clean).
-/
theorem check_guard_unknown {C : Ctx} {fs : Option (List String)} {S : SState} {c : AExpr}
    (hc : c.ok C.L S = true) (hs : c.stat S.K = none) :
    (ACode.guard c).check C fs S = .ok ⟨some (skipS S c), none⟩ := by
  simp only [ACode.check, checkL, atE, bindE, exitBlock, joinO]
  rw [ite_eq_right (by simp [hc]), hs]

/-- `mstore` into `r[i]` from any state where it is accepted: the slot becomes meaningful. -/
theorem check_store_ok {C : Ctx} {fs : Option (List String)} {S : SState} {a e : AExpr}
    {r : RegionName} {i : Nat} (ha : a.ok C.L S = true) (he : e.ok C.L S = true)
    (hs : slotOk C.L r i = true) (hro : C.L.isRom r = false)
    (hv : a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i))) :
    (ACode.store a r i e).check C fs S = .ok ⟨some { S with D := S.D.write C.L r i 1 }, none⟩ := by
  simp [ACode.check, ha, he, hs, hro, hv]

/-- A flag call `x := staticcall(…)` from a clean state where it is accepted: `x` is the only flag,
    its value is not known, and the output words become meaningful. -/
theorem check_callFlag_ok {C : Ctx} {fs : Option (List String)} {S : SState} {n : Nat} {x : String}
    {io : CallIO} (hc : S.clean = true) (hx : x ∈ S.ns) (hf : C.L.varFree x = true)
    (hio : ioOk C.L S io = true) :
    (ACode.callFlag n x io).check C fs S = .ok
      ⟨some
        { ns := S.ns, K := kset S.K x none, D := io.after C.L S.D, clean := false,
          flags := [x] }, none⟩ := by
  simp [ACode.check, hc, hx, hf, hio]

/-! ### One rule per form of one-line statement

Each rule says: the check accepts the statement from every state above `S`, and ends above every
bound `T` that is below the state that it computes from `S`. The rules of `Seq`, of
`Sections/Rules` and of the sections are corollaries: each writes `T` in the shape its proofs use,
and proves the one comparison `hT`. -/

/-- **The rule for `let x := e`.** In words: if `e` passes the check at `S`, `x` is a new name and
    not the key's address variable, then from every state above `S` the check accepts `let x := e`,
    and ends above every `T` below the state that it computes. -/
theorem Acc1.letE_le {C : Ctx} {fs : Option (List String)} {S T : SState} {x : String}
    {e : AExpr} (he : e.ok C.L S = true) (hx : x ∉ S.ns) (hf : C.L.varFree x = true)
    (hT : SLe C.L T
      { ns := x :: S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
        flags := setFlag S x (isFlagE S e) }) : Acc1 C fs S (.letE x e) T :=
  Acc1.of_check ⟨_, check_letE_ok he hx hf, rfl, hT⟩

/-- **The rule for `x := e`**, as `Acc1.letE_le`, for a name `x` in scope. -/
theorem Acc1.assign_le {C : Ctx} {fs : Option (List String)} {S T : SState} {x : String}
    {e : AExpr} (he : e.ok C.L S = true) (hx : x ∈ S.ns) (hf : C.L.varFree x = true)
    (hT : SLe C.L T
      { ns := S.ns, K := kset S.K x (e.stat S.K), D := S.D, clean := S.clean,
        flags := setFlag S x (isFlagE S e) }) : Acc1 C fs S (.assign x e) T :=
  Acc1.of_check ⟨_, check_assign_ok he hx hf, rfl, hT⟩

/-- **The rule for `mstore`** into `r[i]`. In words: if the address and the value pass the check
    at `S`, the address is statically that of `r[i]`, and `r[i]` is a slot of a region that code
    may write, then from every state above `S` the check accepts the store, and ends above every
    `T` below `S` with the slot made meaningful. -/
theorem Acc1.store_le {C : Ctx} {fs : Option (List String)} {S T : SState} {a e : AExpr}
    {r : RegionName} {i : Nat} (ha : a.ok C.L S = true) (he : e.ok C.L S = true)
    (hs : slotOk C.L r i = true) (hro : C.L.isRom r = false)
    (hv : a.stat S.K = some (BitVec.ofNat 256 (C.L.addr r i)))
    (hT : SLe C.L T { S with D := S.D.write C.L r i 1 }) : Acc1 C fs S (.store a r i e) T :=
  Acc1.of_check ⟨_, check_store_ok ha he hs hro hv, rfl, hT⟩

/-- **The rule for a flag call** `x := staticcall(…)`. In words: from a clean state in which `x`
    is in scope and the call's memory passes (`ioOk`), the check accepts the call from every state
    above, and ends above every `T` below the state with the one flag `x`. -/
theorem Acc1.callFlag_le {C : Ctx} {fs : Option (List String)} {S T : SState} {n : Nat}
    {x : String} {io : CallIO} (hc : S.clean = true) (hx : x ∈ S.ns) (hf : C.L.varFree x = true)
    (hio : ioOk C.L S io = true)
    (hT : SLe C.L T
      { ns := S.ns, K := kset S.K x none, D := io.after C.L S.D, clean := false,
        flags := [x] }) : Acc1 C fs S (.callFlag n x io) T :=
  Acc1.of_check ⟨_, check_callFlag_ok hc hx hf hio, rfl, hT⟩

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
@[st_simp] theorem look_scopeK (ns : List String) (K : List (String × U256)) (x : String) :
    look (scopeK ns K) x = if x ∈ ns then look K x else none :=
  look_filter_names K ns x

/-- Flags restricted to a scope (what `exitTo` computes). -/
def scopeF (ns : List String) (F : List String) : List String :=
  F.filter (fun y => decide (y ∈ ns))

/-- Leaving a scope whose names are a suffix. -/
theorem exitTo_cons {ns : List String} {S : SState} {xs : List String} (h : S.ns = xs ++ ns) :
    exitTo ns S = .ok
      { ns := ns, K := scopeK ns S.K, D := S.D, clean := S.clean, flags := scopeF ns S.flags } := by
  simp only [exitTo]
  rw [ite_eq_left (by rw [h]; simp)]
  rfl

/-- Leaving to the same scope. -/
theorem exitTo_same {ns : List String} {S : SState} (h : S.ns = ns) :
    exitTo ns S = .ok
      { ns := ns, K := scopeK ns S.K, D := S.D, clean := S.clean, flags := scopeF ns S.flags } :=
  exitTo_cons (xs := []) (by simpa using h)

/-- Leaving to the same scope (a state given by its fields). -/
theorem exitTo_mk (ns : List String) (K : List (String × U256)) (D : DSet) (cl : Bool)
    (F : List String) : exitTo ns { ns := ns, K := K, D := D, clean := cl, flags := F } = .ok
      { ns := ns, K := scopeK ns K, D := D, clean := cl, flags := scopeF ns F } :=
  exitTo_same rfl

/-- Lookup in the empty list. -/
@[simp] theorem look_nil (x : String) : look [] x = none := rfl

/-- Known values a block keeps: those of names in scope that it does not change (`N`). The frame
    part of a lower bound. -/
def keepK (N : List String) (S : SState) : List (String × U256) :=
  S.K.filter fun p => decide (p.1 ∉ N) && decide (p.1 ∈ S.ns)

/-- Lookup in `keepK`. -/
@[st_simp] theorem look_keepK (N : List String) (S : SState) (y : String) :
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

/-! ### Sequencing: the check of `xs ++ ys`

Joins of static states are computed on lists (`kjoin`, `DSet.join`, `fjoin`), so they are
associative only up to the order in both directions ("equivalence"). The sequencing lemma is
therefore stated with an equivalence on the leave exit; the normal exit is exact. -/

/-- `a` and `b` are equivalent: each is below the other. -/
def OEqv (L : Layout) (a b : Option SState) : Prop := OLe L a b ∧ OLe L b a

/-- A state below both sides of a successful join is below the join. -/
theorem joinS_glb {L : Layout} {A B J X : SState} (h : joinS L A B = .ok J) (ha : SLe L X A)
    (hb : SLe L X B) : SLe L X J := by
  -- Strategy: (1) the scopes agree; known values and slots: a value or slot below both sides is in
  -- the join
  -- (`look_kjoin_iff`, `DSet.has_join`);
  -- (2) flags: the join is clean only if both are; otherwise every flag below is a flag on each
  -- unclean side (`mem_fjoin`).
  simp only [joinS] at h
  split at h
  · cases h
    refine ⟨ha.ns, fun x v hx => look_kjoin_iff.mpr ⟨ha.K x v hx, hb.K x v hx⟩,
      fun r i hi => by rw [DSet.has_join, ha.D r i hi, hb.D r i hi]; rfl, ?_⟩
    -- the flag part: the join is clean only when both are; otherwise every flag of `X` is a
    -- flag on each side that is not clean
    cases hc : (A.clean && B.clean)
    · have hn : ¬ (A.clean = true ∧ B.clean = true) := by
        intro h; rw [h.1, h.2] at hc; cases hc
      have hX : X.clean = false := by
        cases hA : A.clean
        · rcases ha.fl with h | ⟨h, _⟩
          · rw [hA] at h; cases h
          · exact h
        · cases hB : B.clean
          · rcases hb.fl with h | ⟨h, _⟩
            · rw [hB] at h; cases h
            · exact h
          · exact absurd ⟨hA, hB⟩ hn
      refine Or.inr ⟨hX, fun y hy => ?_⟩
      show y ∈ fjoin A B
      rw [mem_fjoin hn]
      have side : ∀ {Y : SState}, FLe X Y → (Y.clean = true ∨ y ∈ Y.flags) := by
        intro Y hY
        rcases hY with hY | ⟨_, hY⟩
        · exact Or.inl hY
        · exact Or.inr (hY y hy)
      exact ⟨side ha.fl, side hb.fl⟩
    · exact Or.inl rfl
  · exact absurd h fail_ne

/-- A successful join has the scope of its left side. -/
theorem joinS_ns {L : Layout} {A B J : SState} (h : joinS L A B = .ok J) : J.ns = A.ns ∧ B.ns =
    A.ns := by
  simp only [joinS] at h
  split at h
  · cases h; rename_i hns; exact ⟨rfl, hns.symm⟩
  · exact absurd h fail_ne

/-- A join of states with the same scope succeeds. -/
theorem joinS_ok {L : Layout} {A B : SState} (h : A.ns = B.ns) : ∃ J, joinS L A B = .ok J := by
  simp only [joinS, ite_eq_left h]
  exact ⟨_, rfl⟩

/-- **Joins are associative up to equivalence.** If `(a ⊔ b) ⊔ c` succeeds, so does `a ⊔ (b ⊔ c)`,
    with an equivalent result. -/
theorem joinO_assoc {L : Layout} {a b c ab abc : Option SState} (h1 : joinO L a b = .ok ab)
    (h2 : joinO L ab c = .ok abc) :
    ∃ bc abc', joinO L b c = .ok bc ∧ joinO L a bc = .ok abc' ∧ OEqv L abc abc' := by
  -- Strategy: when one side is `none` both bracketings are the same join; otherwise the scopes
  -- agree, so every join succeeds, and each result is below the three states, hence (by
  -- `joinS_glb`, twice) below the other result.
  cases a with
  | none =>
      simp only [joinO] at h1; cases h1
      exact ⟨abc, abc, h2, by cases abc <;> rfl, OLe.refl _ _, OLe.refl _ _⟩
  | some A =>
      cases b with
      | none =>
          simp only [joinO] at h1; cases h1
          refine ⟨c, abc, by cases c <;> rfl, h2, OLe.refl _ _, OLe.refl _ _⟩
      | some B =>
          cases c with
          | none =>
              cases ab with
              | none => simp [joinO, Except.map] at h1; split at h1 <;> simp_all
              | some AB =>
                  simp only [joinO] at h2; cases h2
                  exact ⟨some B, some AB, rfl, h1, OLe.refl _ _, OLe.refl _ _⟩
          | some Cc =>
              simp only [joinO] at h1
              cases hJ1 : joinS L A B with
              | error e => rw [hJ1] at h1; cases h1
              | ok AB =>
                  rw [hJ1] at h1; cases h1
                  simp only [joinO] at h2
                  cases hJ2 : joinS L AB Cc with
                  | error e => rw [hJ2] at h2; cases h2
                  | ok ABC =>
                      rw [hJ2] at h2; cases h2
                      obtain ⟨n1, n2⟩ := joinS_ns hJ1
                      obtain ⟨n3, n4⟩ := joinS_ns hJ2
                      obtain ⟨BC, hBC⟩ := joinS_ok (L := L) (A := B) (B := Cc) (by rw [n2, n4, n1])
                      obtain ⟨n5, _⟩ := joinS_ns hBC
                      obtain ⟨ABC', hABC'⟩ := joinS_ok (L := L) (A := A) (B := BC) (by rw [n5, n2])
                      refine ⟨some BC, some ABC', by simp [joinO, hBC, Except.map],
                        by simp [joinO, hABC', Except.map], ?_, ?_⟩
                      · -- `(A ⊔ B) ⊔ C ≤ A ⊔ (B ⊔ C)`
                        have hab := joinS_le_left hJ2
                        exact joinS_glb hABC' (hab.trans (joinS_le_left hJ1))
                          (joinS_glb hBC (hab.trans (joinS_le_right hJ1)) (joinS_le_right hJ2))
                      · -- `A ⊔ (B ⊔ C) ≤ (A ⊔ B) ⊔ C`
                        have hbc := joinS_le_right hABC'
                        exact joinS_glb hJ2
                          (joinS_glb hJ1 (joinS_le_left hABC') (hbc.trans (joinS_le_left hBC)))
                          (hbc.trans (joinS_le_right hBC))

/-- A join with an equivalent right side succeeds with an equivalent result. -/
theorem joinO_eqv_right {L : Layout} {a b b' o : Option SState} (h : joinO L a b = .ok o)
    (hb : OEqv L b b') : ∃ o', joinO L a b' = .ok o' ∧ OEqv L o o' := by
  obtain ⟨o', h', hle⟩ := joinO_mono h (OLe.refl L a) hb.1
  obtain ⟨o'', h'', hle'⟩ := joinO_mono h' (OLe.refl L a) hb.2
  rw [h] at h''; cases h''
  exact ⟨o', h', hle, hle'⟩

/-- Equivalence is transitive. -/
theorem OEqv.trans {L : Layout} {a b c : Option SState} (h1 : OEqv L a b) (h2 : OEqv L b c) :
    OEqv L a c := ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩

/-- **Sequencing lemma.** In words: let the check accept `xs` from `S` with result `R1`.

    * If no run ends `xs` normally (`R1.nx = none`, e.g. `xs` ends in `leave` or `revert`), then the
      check of `xs ++ ys` is exactly `R1`: `ys` is dead code and not checked.
    * Otherwise, if `ys` is accepted from the normal exit `S1` with result `R2`, and the leave exits
      of the two parts join (to `lv`), then `xs ++ ys` is accepted, with the normal exit of `ys`
      exactly and a leave exit equivalent to `lv`.

    Hypotheses: `h` the check of `xs`; in the second case `h2` the check of `ys` (from index
    `k + xs.length`, the index the list check reaches; by `checkL_index` any index will do) and `hj`
    the join of the leave exits (it fails only when they have different scopes).

    What it does not say: the converse (that acceptance of `xs ++ ys` gives acceptance of the
    parts); the leave exit is equal only up to equivalence, because joins are computed on lists.

    Used by `Acc.append`. -/
theorem checkL_append (C : Ctx) (fs : Option (List String)) (ys : List ACode) :
    ∀ (xs : List ACode) (S : SState) (k : Nat) (R1 : CRes), checkL C fs S k xs = .ok R1 →
      (R1.nx = none → checkL C fs S k (xs ++ ys) = .ok ⟨none, R1.lv⟩) ∧
      (∀ S1, R1.nx = some S1 → ∀ R2, checkL C fs S1 (k + xs.length) ys = .ok R2 →
        ∀ lv, joinO C.L R1.lv R2.lv = .ok lv →
        ∃ R, checkL C fs S k (xs ++ ys) = .ok R ∧ R.nx = R2.nx ∧ OEqv C.L lv R.lv)
  -- Strategy: induction on `xs`. For `x :: xs`, the first statement's result `Rx` is the same
  -- on both sides; if it has no normal exit both lists stop there; otherwise the induction
  -- hypothesis handles `xs ++ ys` from `Rx`'s exit, and `joinO_assoc` re-brackets the leave
  -- exits `Rx.lv ⊔ (Rxs.lv ⊔ R2.lv)` against `(Rx.lv ⊔ Rxs.lv) ⊔ R2.lv`.
  | [], S, k, R1, h => by
      simp only [checkL] at h; cases h
      refine ⟨fun h => (by cases h), fun S1 hS1 R2 h2 lv hj => ?_⟩
      cases hS1
      simp only [joinO] at hj; cases hj
      exact ⟨R2, by simpa using h2, rfl, OLe.refl _ _, OLe.refl _ _⟩
  | x :: xs, S, k, R1, h => by
      simp only [checkL] at h
      obtain ⟨Rx, hRx, h⟩ := bindE_ok h
      simp only [List.cons_append, checkL, hRx, bindE_ok_eq]
      split at h
      · -- `x` has no normal exit
        rename_i hn
        cases h
        exact ⟨fun _ => rfl, fun S1 hS1 => by simp at hS1⟩
      · rename_i Sx hn
        obtain ⟨Rxs, hRxs, h⟩ := bindE_ok h
        obtain ⟨lv1, hlv1, h⟩ := bindE_ok h
        cases h
        obtain ⟨ih1, ih2⟩ := checkL_append C fs ys xs Sx (k + 1) Rxs hRxs
        refine ⟨fun hnx => ?_, fun S1 hS1 R2 h2 lv hj => ?_⟩
        · -- `xs` has no normal exit
          rw [ih1 hnx, bindE_ok_eq]
          simp only [hlv1, bindE_ok_eq]
        · -- both parts may end normally
          dsimp only at hS1 hj
          have h2' : checkL C fs S1 (k + 1 + xs.length) ys = .ok R2 := by
            rw [show k + 1 + xs.length = k + (x :: xs).length by simp; omega]; exact h2
          obtain ⟨bc, abc', hbc, habc', heq⟩ := joinO_assoc hlv1 hj
          obtain ⟨R, hR, hRnx, hRe⟩ := ih2 S1 hS1 R2 h2' bc hbc
          obtain ⟨o, ho, hoe⟩ := joinO_eqv_right habc' hRe
          refine ⟨⟨R.nx, o⟩, ?_, hRnx, heq.trans hoe⟩
          simp only [hR, bindE_ok_eq, ho]

/-- **Sequencing of triples.** If `xs` goes from `S` to above `T1` and `ys` from `T1` to above `T2`
    (neither leaving), then `xs ++ ys` goes from `S` to above `T2`.

    Hypotheses: the two triples. What it does not say: anything about code with a `leave` (an `Acc`
    triple has none). Used to compose the sections of the main block (`main_accepted`). -/
theorem Acc.append {C : Ctx} {fs : Option (List String)} {S T1 T2 : SState} :
    ∀ {xs ys : List ACode}, Acc C fs S xs T1 → Acc C fs T1 ys T2 → Acc C fs S (xs ++ ys) T2
  -- Strategy: induction on `xs` with `Acc.cons`; the head's triple is read off the list's.
  | [], ys, h1, h2 => by
      intro S' hS
      obtain ⟨R, hR, _, hnx⟩ := h1 S' hS
      simp only [checkL] at hR; cases hR
      exact h2 S' hnx
  | x :: xs, ys, h1, h2 => by
      intro S' hS
      obtain ⟨R1, hR1, hlv1, hnx1⟩ := h1 S' hS
      obtain ⟨h1a, h1b⟩ := checkL_append C fs ys (x :: xs) S' 0 R1 hR1
      cases hn : R1.nx with
      | none => exact ⟨_, h1a hn, hlv1, trivial⟩
      | some S1 =>
          rw [hn] at hnx1
          obtain ⟨R2, hR2, hlv2, hnx2⟩ := h2 S1 hnx1
          obtain ⟨R, hR, hRnx, hRe⟩ := h1b S1 hn R2 (checkL_index C fs ys S1 0 _ R2 hR2) none
            (by rw [hlv1, hlv2]; rfl)
          refine ⟨R, hR, OLe.of_none hRe.1, ?_⟩
          rw [hRnx]; exact hnx2

/-! ### The read-only region and `switch` -/

/-- **A `switch` on a value known at the lower bound** (SPEC §7.1): its triple is the triple of
    the arm the value selects, as a block. Hypotheses: the scrutinee passes the expression check
    and is statically `v` at `S` (both survive a larger state); the selected arm goes from `S` to
    above `T`; leaving the arm's scope from `T` gives `T'`. -/
theorem Acc1.switch_sel {C : Ctx} {fs : Option (List String)} {S T T' : SState} {e : AExpr}
    {n : Nat} {key : Nat → Nat} {arm : Nat → List ACode} {v : U256}
    (hok : e.ok C.L S = true) (hv : e.stat S.K = some v) (h : Acc C fs S (arm (selSw n key v)) T)
    (he : exitTo S.ns T = .ok T') : Acc1 C fs S (.switch e n key arm) T' := by
  intro S' hS
  have hb := Acc1.block (b := arm (selSw n key v)) h he S' hS
  simp only [ACode.check]
  rw [ite_eq_right (by simp [AExpr.ok_mono hS e hok]), AExpr.stat_mono hS.K e v hv]
  rw [check_block_eq] at hb
  exact hb

/-- **The key load** from the key's address variable (in scope) to a statically known
    destination: the read-only words become meaningful. -/
theorem Acc1.codeCopy {C : Ctx} {fs : Option (List String)} {S : SState}
    {a dst : AExpr} {ro : Rom} (hro : C.L.rom = some ro) (ha : a.ok C.L S = true)
    (hd : dst.ok C.L S = true) (hsa : a = .var ro.var)
    (hsd : dst.stat S.K = some (BitVec.ofNat 256 (C.L.addr ro.name 0)))
    (hlen : ro.bytes.length = 32 * (C.L.region ro.name).words)
    (hnt : C.L.isTab ro.name = false) :
    Acc1 C fs S (.codeCopy a dst (C.L.region ro.name).words)
      { S with D := S.D.write C.L ro.name 0 (C.L.region ro.name).words } :=
  Acc1.of_check ⟨⟨some { S with D := S.D.write C.L ro.name 0 (C.L.region ro.name).words },
    none⟩, by subst hsa; simp [ACode.check, hro, ha, hd, hsd, hlen, hnt, Rom.size_eq], rfl,
    SLe.refl _ _⟩

end Midfall.Proofs.Coverage
