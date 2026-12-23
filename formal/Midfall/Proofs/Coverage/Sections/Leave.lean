import Midfall.Proofs.Coverage.Helpers
import Midfall.Proofs.Coverage.Flags

/-!
# Midfall.Proofs.Coverage.Sections.Leave: triples for code that may leave, and the call rule (T0)

## Purpose
A triple `Acc C fs S cs T` says that no run of `cs` leaves. The bodies of `batch_invert`,
`ec_pairing` and the like have an early `leave`, so they have no such triple. This file adds a
second bound: `AccV C fs S cs T V` says that the check accepts `cs` from every state above `S`,
that a normal end is above `T`, and that every `leave` is above `V`. The call rule `Acc1.call` turns
such a triple of a helper's body into a triple of the call. Layer: coverage (SPEC §3, §11).

## Main definitions
* `AccV`, `Acc1V`: the triples with a bound for the normal end and one for `leave`.
* `callPost`: the lower bound after a helper call, a function of the caller's bound and the bound at
  the helper's exit.

## Main statements
* `joinO_above`: two exits above the same bound join, and the join is above it.
* `Acc.toV`, `Acc1.toV`: code that never leaves has any bound for its leave exit.
* `Acc1V.of_check`, `AccV.nil`, `AccV.cons`, `AccV.strengthen`: as for `Acc`.
* `Acc1V.leave`: the statement that leaves. `Acc1.ifNZ`, `Acc1.ifNZ_zero`: an `if` whose body never
  leaves.
* `Acc1.call`: **the call rule.**

## Proof strategy
As in `Triples`: the rules for one statement are one exact evaluation at the bound, lifted by
`check_mono`. Joins of leave exits succeed because both sides are above the same bound `V`, hence
have the same scope; the join is above `V` by `joinS_glb`.

## Assumptions
None.

## Not covered
A loop with a `leave` in its body (no helper of the contract has one). An `if` whose body
always leaves: `Acc1V.ifLeave` (`Rules.lean`).

## References
`Midfall/Ir/Check.lean` (`leave`, `call`); `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- **The triple with a second bound** (a list): from every state above `S` the check accepts `cs`,
    a normal end is above `T`, and a `leave` is above `V`. -/
def AccV (C : Ctx) (fs : Option (List String)) (S : SState) (cs : List ACode) (T V : SState) :
    Prop :=
  ∀ S', SLe C.L S S' → ∃ R, checkL C fs S' 0 cs = .ok R ∧ OLe C.L (some T) R.nx ∧
    OLe C.L (some V) R.lv

/-- **The triple with a second bound** (one statement), as `AccV`. -/
def Acc1V (C : Ctx) (fs : Option (List String)) (S : SState) (x : ACode) (T V : SState) : Prop :=
  ∀ S', SLe C.L S S' → ∃ R, x.check C fs S' = .ok R ∧ OLe C.L (some T) R.nx ∧ OLe C.L (some V) R.lv

variable {C : Ctx} {fs : Option (List String)}

/-- **Two exits above the same bound join, and the join is above it.** -/
theorem joinO_above {L : Layout} {V : SState} {a b : Option SState} (ha : OLe L (some V) a)
    (hb : OLe L (some V) b) : ∃ o, joinO L a b = .ok o ∧ OLe L (some V) o := by
  cases a with
  | none => exact ⟨b, rfl, hb⟩
  | some A =>
      cases b with
      | none => exact ⟨some A, rfl, ha⟩
      | some B =>
          have ha : SLe L V A := ha
          have hb : SLe L V B := hb
          obtain ⟨J, hJ⟩ := joinS_ok (L := L) (A := A) (B := B) (by rw [ha.ns, hb.ns])
          exact ⟨some J, by simp [joinO, hJ, Except.map], joinS_glb hJ ha hb⟩

/-! ### From and to the triples of `Triples` -/

/-- Code that never leaves has any bound for its leave exit (one statement). -/
theorem Acc1.toV {S T : SState} {x : ACode} (h : Acc1 C fs S x T) (V : SState) :
    Acc1V C fs S x T V := by
  intro S' hS
  obtain ⟨R, h1, h2, h3⟩ := h S' hS
  exact ⟨R, h1, h3, by rw [h2]; exact OLe.top _ _⟩

/-- Code that never leaves has any bound for its leave exit (a list). -/
theorem Acc.toV {S T : SState} {cs : List ACode} (h : Acc C fs S cs T) (V : SState) :
    AccV C fs S cs T V := by
  intro S' hS
  obtain ⟨R, h1, h2, h3⟩ := h S' hS
  exact ⟨R, h1, h3, by rw [h2]; exact OLe.top _ _⟩

/-- **One exact evaluation gives the triple** (one statement). -/
theorem Acc1V.of_check {S T V : SState} {x : ACode} (h : ∃ R, x.check C fs S = .ok R ∧
    OLe C.L (some T) R.nx ∧ OLe C.L (some V) R.lv) : Acc1V C fs S x T V := by
  obtain ⟨R, hR, hnx, hlv⟩ := h
  intro S' hS
  obtain ⟨R', hR', hle⟩ := check_mono C x fs S S' R hR hS
  exact ⟨R', hR', hnx.trans hle.1, hlv.trans hle.2⟩

/-- A stronger pre-state (a list). -/
theorem AccV.strengthen {S S0 T V : SState} {cs : List ACode} (h : AccV C fs S0 cs T V)
    (hS : SLe C.L S0 S) : AccV C fs S cs T V :=
  fun S' hS' => h S' (hS.trans hS')

/-! ### Sequencing -/

/-- The empty list. -/
theorem AccV.nil {S T V : SState} (h : SLe C.L T S) : AccV C fs S [] T V :=
  (Acc.nil h).toV V

/-- **Sequencing**: the leaves of the first statement and those of the rest have one bound. -/
theorem AccV.cons {S T1 T2 V : SState} {x : ACode} {cs : List ACode} (h1 : Acc1V C fs S x T1 V)
    (h2 : AccV C fs T1 cs T2 V) : AccV C fs S (x :: cs) T2 V := by
  intro S' hS
  obtain ⟨R1, hR1, hnx1, hlv1⟩ := h1 S' hS
  simp only [checkL]
  rw [atE_ok_iff.mpr hR1, bindE_ok_eq]
  cases hn : R1.nx with
  | none => exact ⟨_, rfl, trivial, hlv1⟩
  | some S1 =>
      rw [hn] at hnx1
      obtain ⟨R2, hR2, hnx2, hlv2⟩ := h2 S1 hnx1
      obtain ⟨o, ho, hle⟩ := joinO_above hlv1 hlv2
      dsimp only
      rw [checkL_index C fs cs S1 0 (0 + 1) R2 hR2]
      simp only [bindE_ok_eq, ho]
      exact ⟨_, rfl, hnx2, hle⟩

/-- A statement that never leaves, then a list that may. -/
theorem AccV.cons' {S T1 T2 V : SState} {x : ACode} {cs : List ACode} (h1 : Acc1 C fs S x T1)
    (h2 : AccV C fs T1 cs T2 V) : AccV C fs S (x :: cs) T2 V :=
  AccV.cons (h1.toV V) h2

/-! ### `leave`, and an `if` whose body never leaves -/

/-- **`leave`**: no normal end, so any bound `T` follows; the state restricted to the function's
    scope `fns` is above `V`. Hypothesis `hn`: the scope extends the function's. -/
theorem Acc1V.leave {S T V : SState} {fns xs : List String} (hn : S.ns = xs ++ fns)
    (hV : SLe C.L V
        { ns := fns, K := scopeK fns S.K, D := S.D, clean := S.clean, flags := scopeF fns S.flags })
      :
    Acc1V C (some fns) S .leave T V :=
  Acc1V.of_check
    ⟨⟨none, some
      { ns := fns, K := scopeK fns S.K, D := S.D, clean := S.clean, flags := scopeF fns S.flags }⟩,
      by
    simp only [ACode.check]
    rw [ite_eq_left (by rw [hn]; simp)]
    rfl, trivial, hV⟩

/-- **`if c { b }` whose body never leaves.** Whatever is known of `c`: the body, from the state in
    which `c ≠ 0`, ends above `Tb`; `T` is below what is left of `Tb` after the body's scope and
    below the state in which `c = 0`. For a body that never ends normally any `Tb` will do. -/
theorem Acc1.ifNZ {S Tb Tb' T : SState} {c : AExpr} {b : List ACode} (hc : c.ok C.L S = true)
    (hb : Acc C fs (bodyS S c) b Tb) (he : exitTo S.ns Tb = .ok Tb') (h1 : SLe C.L T Tb')
    (h2 : SLe C.L T (skipS S c)) : Acc1 C fs S (.ifNZ c b) T := by
  have hns : (bodyS S c).ns = S.ns := by unfold bodyS; split <;> rfl
  obtain ⟨R, hR, hlv, hnx⟩ := Acc1.block hb (by rw [hns]; exact he) _ (SLe.refl _ _)
  rw [check_block_eq, hns] at hR
  have hnx : OLe C.L (some T) R.nx := (OLe.of_sle h1).trans hnx
  refine Acc1.of_check ?_
  simp only [ACode.check]
  rw [ite_eq_right (by simp [hc])]
  cases hs : c.stat S.K with
  | none =>
      obtain ⟨o, ho, hle⟩ := joinO_above (OLe.of_sle h2) hnx
      obtain ⟨R1, h3, h4⟩ := bindE_ok hR
      simp only [h3, bindE_ok_eq, h4, ho]
      exact ⟨_, rfl, hlv, hle⟩
  | some v =>
      dsimp only
      split
      · exact ⟨R, hR, hlv, hnx⟩
      · exact ⟨_, rfl, rfl, h2⟩

/-- **`if c { b }` with `c` known to be 0**: the body is not checked. -/
theorem Acc1.ifNZ_zero {S : SState} {c : AExpr} {b : List ACode} (hc : c.ok C.L S = true)
    (hs : c.stat S.K = some 0) : Acc1 C fs S (.ifNZ c b) (skipS S c) :=
  Acc1.of_check ⟨⟨some (skipS S c), none⟩, by
    simp only [ACode.check]
    rw [ite_eq_right (by simp [hc]), hs]
    rfl, rfl, SLe.refl _ _⟩

/-! ### The call rule -/

/-- **The lower bound after a helper call** `[let] rets := f(…)`: `S` is the caller's bound before
    the call, `V` the bound at the helper's exit, `srets` the helper's result names, `inst` its
    annotated body. The slots are those of `V`; a result is known if `V` knows it; clean and flags
    as `callClean` and `callFlags` say. -/
def callPost (decl : Bool) (rets srets : List String) (inst : List ACode) (S V : SState) : SState :=
  { ns := if decl then rets ++ S.ns else S.ns
    K := if decl then known (rets.zip (srets.map (look V.K))) ++
          S.K.filter (fun p => decide (p.1 ∉ rets))
        else ksetMany S.K rets (srets.map (look V.K))
    D := V.D
    clean := callClean inst S V
    flags := callFlags inst S V rets srets }

/-- **The call rule.** In words: the check accepts the call `rets := f(args)` (with `let` if `decl`)
    from every state above `S` and ends above `callPost`, if the annotated body has a triple whose
    two exits are above one bound `V`.

    Hypotheses: `hl` the helper is in the table; `ha`, `hn`, `hnd`, `hvf` the conditions on the
    arguments and the names of the signature; `he` the instance erases to the table's body
    (`stmtsBeq_refl`); `hr`, `hrn`, `hrs` the results: as many as the helper has, distinct, new
    names exactly when `decl`; `hS0` the bound `S0` is below the state the helper starts in; `hb`
    the body's triple from `S0`; `hT` what the scope exit leaves of its normal end is above `V`.

    A body that never leaves: use `Acc.toV`. A body that never ends normally: take `T := V`.

    What it does not say: anything about a call of a helper that needs more of the caller than
    `fnStart` passes on (scope and known values do not cross a call). -/
theorem Acc1.call {S S0 T T' V : SState} {decl : Bool} {rets : List String} {f : String}
    {args : List AExpr} {inst : List ACode} {sig : FnSig} (hl : C.F.lookup f = some sig)
    (ha : args.all (AExpr.ok C.L S) = true) (hn : args.length = sig.params.length)
    (hnd : (sig.params ++ sig.rets).Nodup)
    (hvf : (sig.params ++ sig.rets ++ rets).all C.L.varFree = true)
    (he : SyntaxEq.stmtsBeq (emitL inst) sig.body = true)
    (hr : rets.length = sig.rets.length) (hrn : rets.Nodup)
    (hrs : ∀ x ∈ rets, x ∈ S.ns ↔ decl = false)
    (hS0 : SLe C.L S0 (fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean
      (paramFlags S sig.params args)))
    (hb : AccV C (some (sig.params ++ sig.rets)) S0 inst T V)
    (hT : exitTo (sig.params ++ sig.rets) T = .ok T') (hV : SLe C.L V T') :
    Acc1 C fs S (.call decl rets f args inst) (callPost decl rets sig.rets inst S V) := by
  -- Strategy: one evaluation at `S`. (1) the body's check from the helper's start state, its scope
  -- exit, and the join of the two exits, all above `V`; (2) the three shapes of the result, each
  -- compared with `callPost` field by field, as in `mono_call`.
  -- (1)
  have hSf : (fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean
    (paramFlags S sig.params args)).ns = sig.params ++ sig.rets := rfl
  obtain ⟨R, hR, hnx, hlv⟩ := hb _ hS0
  have hB : ∃ R', exitBlock (sig.params ++ sig.rets) R = .ok R' ∧ OLe C.L (some V) R'.nx ∧
      R'.lv = R.lv := by
    simp only [exitBlock]
    cases hn : R.nx with
    | none => exact ⟨_, rfl, trivial, rfl⟩
    | some Sn =>
        rw [hn] at hnx
        obtain ⟨T'', he', hle⟩ := exitTo_mono hT hnx
        dsimp only
        rw [he']
        exact ⟨_, rfl, hV.trans hle, rfl⟩
  obtain ⟨R', hR', hnx', hlv'⟩ := hB
  obtain ⟨o, ho, hle⟩ := joinO_above hnx' (hlv'.symm ▸ hlv)
  refine Acc1.of_check ?_
  simp only [ACode.check, hl]
  rw [ite_eq_right (by simp [ha]), ite_eq_right (by simp only [Bool.not_eq_true',
    Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hn, hnd⟩, hvf⟩),
    ite_eq_right (by simp [he]), hR, atE_ok_eq, bindE_ok_eq, hSf, hR', bindE_ok_eq, ho, bindE_ok_eq]
  -- (2)
  cases o with
  | none => exact ⟨_, rfl, rfl, trivial⟩
  | some Sr =>
      have hle : SLe C.L V Sr := hle
      dsimp only
      cases decl with
      | true =>
          simp only [↓reduceIte]
          rw [ite_eq_left (by
            simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
            exact ⟨⟨hr, hrn⟩, fun x hx h => by cases (hrs x hx).mp h⟩)]
          refine ⟨_, rfl, rfl, rfl, ?_, hle.D,
            FLe.call inst rets sig.rets (FLe.refl S) hle.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩
          refine known_mono _ _ hle.K rets sig.rets _ _ hrn (fun x hx => ?_) (KLe.refl _)
          rw [look_filter_pred (q := fun x => decide (x ∉ rets))]
          simp [hx]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          split
          · rename_i h0
            subst h0
            have hs0 : sig.rets = [] := List.length_eq_zero_iff.mp hr.symm
            rw [ite_eq_left hs0]
            refine ⟨_, rfl, rfl, rfl, ?_, hle.D, ?_⟩
            · rw [hs0]; exact KLe.refl _
            · rw [hs0]
              exact FLe.call inst [] [] (FLe.refl S) hle.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          · rw [ite_eq_left (by
              simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
              exact ⟨⟨hr, hrn⟩, fun x hx => (hrs x hx).mpr rfl⟩)]
            exact ⟨_, rfl, rfl, rfl, ksetMany_mono _ _ hle.K rets sig.rets _ _ (KLe.refl _), hle.D,
              FLe.call inst rets sig.rets (FLe.refl S) hle.fl ⟨rfl, rfl⟩ ⟨rfl, rfl⟩⟩

end Midfall.Proofs.Coverage
