import Midfall.Proofs.Coverage.Triples

/-!
# Midfall.Proofs.Coverage.Frame: the check keeps what it knows of names the code does not assign

## Purpose
The frame lemma of the coverage calculus. A coverage proof for a loop describes the static state at
each iteration by a lower bound: a few entries for the names the loop changes, and "every other name
keeps its value" for the rest. Without a frame lemma, every obligation re-proves the second part
name by name (round 4b: 185 to 240 lines per loop). With it, the second part is proved once, here,
from a syntactic list of the names the code may assign (`ACode.assigns`).

## Main definitions
* `Frame N S S'`: `S'` has every name of `S` in scope, and knows every name of `S`'s scope that is
  not in `N` exactly as `S` does.
* `Frame1`, `FrameL`: the check's normal exit is a frame of its start for `assigns`.
* `OFrame`: the hand-proved blocks keep every name (an obligation, vacuous for an empty table).

## Main statements
* `check_frame`, `checkL_frame`: **the frame lemma**.
* `look_append_of_some`, `look_frameK`: lookup in a lower bound written as entries `E` followed by
  what a state `S0` knows of names outside `N` (`E ++ keepK N S0`), the shape of
  `Midfall.Proofs.Coverage.cursorQ`.

## Proof strategy
Structural recursion on `ACode`, one lemma per constructor, as for `check_mono`: each statement form
either leaves the known values alone, sets one name (`kset`), or sets its call results; a block's
scope exit restricts to the outer scope, which keeps the outer names; a join keeps a value both
sides agree on; the loop part is an induction over `loopChk`.

## Assumptions
`OFrame C.OT` (hand-proved blocks).

## References
SPEC §5.6, §5.8; SPEC §18.5 (the frame lemma was estimated to bring a loop to about 60 lines). New
in the production merge.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul Midfall.Proofs.Lowering

/-- **`S'` is a frame of `S` outside `N`**: every name in scope at `S` is in scope at `S'`, and
    every name in scope at `S` that is not in `N` has the same known value (or none) at `S'`. -/
def Frame (N : List String) (S S' : SState) : Prop :=
  (∀ y ∈ S.ns, y ∈ S'.ns) ∧ ∀ y, y ∉ N → y ∈ S.ns → look S'.K y = look S.K y

/-- Reflexivity. -/
theorem Frame.refl (N : List String) (S : SState) : Frame N S S := ⟨fun _ h => h, fun _ _ _ => rfl⟩

/-- A larger set of names. -/
theorem Frame.mono {N N' : List String} {S S' : SState} (h : Frame N S S')
    (hN : ∀ y ∈ N, y ∈ N') : Frame N' S S' :=
  ⟨h.1, fun y hy hs => h.2 y (fun hm => hy (hN y hm)) hs⟩

/-- Transitivity. -/
theorem Frame.trans {N : List String} {A B C : SState} (h1 : Frame N A B) (h2 : Frame N B C) :
    Frame N A C :=
  ⟨fun y hy => h2.1 y (h1.1 y hy), fun y hy hs => (h2.2 y hy (h1.1 y hs)).trans (h1.2 y hy hs)⟩

/-- Same scope and same known values. -/
theorem Frame.of_eq {N : List String} {S S' : SState} (hns : S'.ns = S.ns) (hK : S'.K = S.K) :
    Frame N S S' :=
  ⟨fun y hy => hns ▸ hy, fun y _ _ => by rw [hK]⟩

/-- One name of `N` set (`let`, `:=`, a flag call). -/
theorem Frame.kset {N : List String} {S S' : SState} {x : String} {o : Option U256}
    (hns : ∀ y ∈ S.ns, y ∈ S'.ns) (hK : S'.K = Midfall.Ir.kset S.K x o) (hx : x ∈ N) :
    Frame N S S' := by
  refine ⟨hns, fun y hy _ => ?_⟩
  rw [hK, look_kset, ite_eq_right (fun (h : x = y) => hy (h ▸ hx))]

/-- The check's view of a state with the same names and known values. -/
theorem Frame.congr_left {N : List String} {S T S' : SState} (h : Frame N T S') (hns : T.ns = S.ns)
    (hK : T.K = S.K) : Frame N S S' :=
  ⟨fun y hy => h.1 y (hns ▸ hy), fun y hy hs => (h.2 y hy (hns ▸ hs)).trans (by rw [hK])⟩

/-- Leaving a block opened at `S`. -/
theorem Frame.exitTo {N : List String} {S S1 S2 : SState} (h : Frame N S S1)
    (he : Midfall.Ir.exitTo S.ns S1 = .ok S2) : Frame N S S2 := by
  simp only [Midfall.Ir.exitTo] at he
  split at he
  · cases he
    refine ⟨fun y hy => hy, fun y hy hs => ?_⟩
    show look (S1.K.filter fun p => decide (p.1 ∈ S.ns)) y = _
    rw [look_filter_names, ite_eq_left hs]
    exact h.2 y hy hs
  · exact absurd he fail_ne

/-- Leaving a block opened at `S`, on check results. -/
theorem Frame.exitBlock {N : List String} {S : SState} {R R' : CRes}
    (h : ∀ S1, R.nx = some S1 → Frame N S S1) (he : Midfall.Ir.exitBlock S.ns R = .ok R') :
    ∀ S2, R'.nx = some S2 → Frame N S S2 := by
  intro S2 h2
  simp only [Midfall.Ir.exitBlock] at he
  split at he
  · cases he; cases h2
  · rename_i S1 hn
    cases hx : Midfall.Ir.exitTo S.ns S1 with
    | error e => rw [hx] at he; cases he
    | ok S3 =>
        rw [hx] at he; cases he; cases h2
        exact (h S1 hn).exitTo hx

/-- A value both sides of a join agree on is kept. -/
theorem look_kjoin_same {K K1 K2 : List (String × U256)} {y : String} (h1 : look K1 y = look K y)
    (h2 : look K2 y = look K y) : look (kjoin K1 K2) y = look K y := by
  cases hk : look K y with
  | none =>
      cases hj : look (kjoin K1 K2) y with
      | none => rfl
      | some w => have := (look_kjoin hj).1; rw [h1, hk] at this; cases this
  | some v => exact look_kjoin_iff.mpr ⟨h1.trans hk, h2.trans hk⟩

/-- A join of two frames is a frame. -/
theorem Frame.joinS {N : List String} {L : Layout} {S A B J : SState} (ha : Frame N S A)
    (hb : Frame N S B) (hj : Midfall.Ir.joinS L A B = .ok J) : Frame N S J := by
  simp only [Midfall.Ir.joinS] at hj
  split at hj
  · cases hj
    exact ⟨ha.1, fun y hy hs => look_kjoin_same (ha.2 y hy hs) (hb.2 y hy hs)⟩
  · exact absurd hj fail_ne

/-- A join of optional frames is a frame. -/
theorem Frame.joinO {N : List String} {L : Layout} {S : SState} {a b o : Option SState}
    (ha : ∀ A, a = some A → Frame N S A) (hb : ∀ B, b = some B → Frame N S B)
    (hj : Midfall.Ir.joinO L a b = .ok o) : ∀ J, o = some J → Frame N S J := by
  intro J hJ
  cases a with
  | none => simp only [Midfall.Ir.joinO] at hj; cases hj; exact hb J hJ
  | some A =>
      cases b with
      | none => simp only [Midfall.Ir.joinO] at hj; cases hj; exact ha J hJ
      | some B =>
          simp only [Midfall.Ir.joinO] at hj
          cases hk : Midfall.Ir.joinS L A B with
          | error e => rw [hk] at hj; cases hj
          | ok J' =>
              rw [hk] at hj; cases hj; cases hJ
              exact (ha A rfl).joinS (hb B rfl) hk

/-! ### The frame lemma, one statement form at a time -/

/-- The frame property of one statement. -/
def Frame1 (C : Ctx) (x : ACode) : Prop :=
  ∀ fs S R, x.check C fs S = .ok R → ∀ S', R.nx = some S' → Frame x.assigns S S'

/-- The frame property of a list. -/
def FrameL (C : Ctx) (cs : List ACode) : Prop :=
  ∀ fs S k R, checkL C fs S k cs = .ok R → ∀ S', R.nx = some S' → Frame (assignsL cs) S S'

/-- **The hand-proved blocks keep every name** in scope and its known value. -/
def OFrame (OT : OTable) : Prop :=
  ∀ id e, OT id = some e → ∀ S, e.pre S = true → Frame [] S (e.post S)

/-- An empty table keeps every name. -/
theorem OFrame.empty : OFrame (fun _ => none) := fun _ _ h => by cases h

/-- `let x := e`. -/
theorem frame_letE (C : Ctx) (x : String) (e : AExpr) : Frame1 C (.letE x e) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  split at h
  · cases h; cases hS'
    exact Frame.kset (fun y hy => List.mem_cons_of_mem _ hy) rfl (List.mem_singleton_self x)
  · split at h <;> (try split at h) <;> exact absurd h fail_ne

/-- `x := e`. -/
theorem frame_assign (C : Ctx) (x : String) (e : AExpr) : Frame1 C (.assign x e) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  split at h
  · cases h; cases hS'
    exact Frame.kset (fun y hy => hy) rfl (List.mem_singleton_self x)
  · split at h <;> (try split at h) <;> exact absurd h fail_ne

/-- The statements that change only memory or end the run: `mstore`, `calldatacopy`, `mcopy`,
    `revert`, a reverting call, `return`. -/
theorem frame_mem (C : Ctx) (x : ACode)
    (hx : (∃ a r i e, x = .store a r i e) ∨ (∃ d r i s w, x = .copyCd d r i s w) ∨
      (∃ d r i s r' i' w, x = .copyM d r i s r' i' w) ∨ x = .revert0 ∨
      (∃ s io, x = .callRevert s io) ∨ (∃ a r i, x = .ret a r i)) : Frame1 C x := by
  intro fs S R h S' hS'
  rcases hx with ⟨a, r, i, e, rfl⟩ | ⟨d, r, i, s, w, rfl⟩ | ⟨d, r, i, s, r', i', w, rfl⟩ | rfl |
    ⟨s, io, rfl⟩ | ⟨a, r, i, rfl⟩ <;>
  simp only [ACode.check] at h <;>
  repeat' (split at h)
  all_goals first
    | exact absurd h fail_ne
    | (cases h; cases hS'; done)
    | (cases h; cases hS'; exact Frame.of_eq rfl rfl)

/-- A flag call `x := staticcall(…)`. -/
theorem frame_callFlag (C : Ctx) (s : Nat) (x : String) (io : CallIO) :
    Frame1 C (.callFlag s x io) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  repeat' (split at h)
  all_goals first
    | exact absurd h fail_ne
    | (cases h; cases hS'
       exact Frame.kset (o := none) (fun y hy => hy) rfl (List.mem_singleton_self x))

/-- `leave`. -/
theorem frame_leave (C : Ctx) : Frame1 C .leave := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  repeat' (split at h)
  all_goals first
    | exact absurd h fail_ne
    | (cases h; cases hS'; done)

/-- A hand-proved block. -/
theorem frame_opaque (C : Ctx) (hO : OFrame C.OT) (id : Nat) : Frame1 C (.opaque id) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i e he
  split at h
  · rename_i hp
    cases h; cases hS'
    exact hO id e he S hp
  · exact absurd h fail_ne

/-- `{ b }`. -/
theorem frame_block (C : Ctx) (b : List ACode) (hb : FrameL C b) : Frame1 C (.block b) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  obtain ⟨Rb, hRb, h⟩ := bindE_ok h
  exact Frame.exitBlock (hb fs S 0 Rb hRb) h S' hS'

/-- `switch` on a known value: the frame of the selected arm, widened to all arms' names. -/
theorem frame_switch (C : Ctx) (e : AExpr) (n : Nat) (key : Nat → Nat) (arm : Nat → List ACode)
    (harm : ∀ j, FrameL C (arm j)) : Frame1 C (.switch e n key arm) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  split at h
  · rename_i v _
    obtain ⟨Rb, hRb, h⟩ := bindE_ok h
    exact (Frame.exitBlock (harm _ fs S 0 Rb hRb) h S' hS').mono (fun y hy => by
      simp only [ACode.assigns, List.mem_flatMap, List.mem_range]
      exact ⟨_, by have := selSw_le n key v; omega, hy⟩)
  · exact absurd h fail_ne

/-- The key load changes only memory. -/
theorem frame_codeCopy (C : Ctx) (a d : AExpr) (w : Nat) : Frame1 C (.codeCopy a d w) := by
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  repeat' (split at h)
  all_goals first
    | exact absurd h fail_ne
    | (cases h; cases hS'; exact Frame.of_eq rfl rfl)

/-- `bodyS` and `skipS` keep the scope and the known values. -/
theorem bodyS_K (S : SState) (c : AExpr) : (bodyS S c).K = S.K := by
  unfold bodyS; split <;> rfl

/-- See `bodyS_K`. -/
theorem skipS_K (S : SState) (c : AExpr) : (skipS S c).K = S.K := by
  unfold skipS; split <;> rfl

/-- `if c { b }`. -/
theorem frame_ifNZ (C : Ctx) (ce : AExpr) (b : List ACode) (hb : FrameL C b) :
    Frame1 C (.ifNZ ce b) := by
  -- Strategy: the body is checked from `bodyS`, which has `S`'s names and values; its exit is
  -- restricted to `S`'s scope; the skip path is `skipS`, also with `S`'s names and values; when
  -- the condition is unknown the two are joined.
  intro fs S R h S' hS'
  have hbody : ∀ Rb, checkL C fs (bodyS S ce) 0 b = .ok Rb → ∀ S1, Rb.nx = some S1 →
      Frame (assignsL b) S S1 :=
    fun Rb hRb S1 h1 => (hb fs _ 0 Rb hRb S1 h1).congr_left (bodyS_ns S ce) (bodyS_K S ce)
  have hskip : Frame (assignsL b) S (skipS S ce) := Frame.of_eq (skipS_ns S ce) (skipS_K S ce)
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  split at h
  · split at h
    · obtain ⟨Rb, hRb, h⟩ := bindE_ok h
      exact Frame.exitBlock (hbody Rb hRb) h S' hS'
    · cases h; cases hS'; exact hskip
  · obtain ⟨Rb, hRb, h⟩ := bindE_ok h
    obtain ⟨Rb2, hRb2, h⟩ := bindE_ok h
    obtain ⟨nx, hnx, h⟩ := bindE_ok h
    cases h
    exact Frame.joinO (fun A hA => by cases hA; exact hskip)
      (Frame.exitBlock (hbody Rb hRb) hRb2) hnx S' hS'

/-- The loop part keeps a frame, for body and post checks that do. -/
theorem loopChk_frame (L : Layout) (ce : AExpr) (chkB chkP : Nat → SState → Except CErr CRes)
    (N : List String) (S0 : SState) (n : Nat)
    (hB : ∀ i, i < n → ∀ T R, chkB i T = .ok R → Frame N S0 T → ∀ T', R.nx = some T' →
      Frame N S0 T')
    (hP : ∀ i, i < n → ∀ T R, chkP i T = .ok R → Frame N S0 T → ∀ T', R.nx = some T' →
      Frame N S0 T') :
    ∀ k i T acc RL, i + k ≤ n → loopChk L ce chkB chkP k i T acc = .ok RL → Frame N S0 T →
      ∀ S', RL.nx = some S' → Frame N S0 S' := by
  -- Strategy: induction on the remaining iterations, following `loopChk`; each iteration is a
  -- body check then a post check, each keeping the frame from `S0`.
  intro k
  induction k with
  | zero =>
      intro i T acc RL _ h hT S' hS'
      simp only [loopChk] at h
      split at h
      · cases h; cases hS'; exact hT
      · exact absurd (atE_ok h) fail_ne
  | succ k ih =>
      intro i T acc RL hk h hT S' hS'
      have hi : i < n := by omega
      simp only [loopChk] at h
      split at h
      · split at h
        · split at h
          · obtain ⟨Rb, hRb, h⟩ := bindE_ok h
            obtain ⟨acc', _, h⟩ := bindE_ok h
            split at h
            · cases h; cases hS'
            · rename_i Sb hSb
              obtain ⟨Rp, hRp, h⟩ := bindE_ok h
              split at h
              · exact absurd (atE_ok h) fail_ne
              · split at h
                · cases h; cases hS'
                · rename_i Sp hSp
                  exact ih _ _ _ _ (by omega) h (hP i hi Sb Rp (atE_ok hRp)
                    (hB i hi T Rb (atE_ok hRb) hT Sb hSb) Sp hSp) S' hS'
          · exact absurd (atE_ok h) fail_ne
        · exact absurd (atE_ok h) fail_ne
      · exact absurd (atE_ok h) fail_ne

/-- `for { init } c { post } { body }`. -/
theorem frame_forN (C : Ctx) (n : Nat) (init : List ACode) (ce : AExpr)
    (post body : Nat → List ACode) (hinit : FrameL C init) (hpost : ∀ i, FrameL C (post i))
    (hbody : ∀ i, FrameL C (body i)) : Frame1 C (.forN n init ce post body) := by
  -- Strategy: `init` from `S`, then `loopChk_frame` from the state after `init` with every
  -- iteration's names, then the scope exit; each part's names are among the loop's.
  intro fs S R h S' hS'
  have hsub : ∀ i, i < n → ∀ y, y ∈ assignsL (body i) ++ assignsL (post i) →
      y ∈ (ACode.forN n init ce post body).assigns := by
    intro i hi y hy
    simp only [ACode.assigns, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inr ⟨i, hi, by simpa using hy⟩
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i herase
  obtain ⟨Ri, hRi, h⟩ := bindE_ok h
  split at h
  · exact absurd h fail_ne
  split at h
  · cases h; cases hS'
  rename_i Si hSi
  obtain ⟨RL, hRL, h⟩ := bindE_ok h
  have hfi : Frame (ACode.forN n init ce post body).assigns S Si :=
    (hinit fs S 0 Ri hRi Si hSi).mono (fun y hy => by
      simp only [ACode.assigns, List.mem_append]; exact Or.inl hy)
  refine Frame.exitBlock (fun S1 h1 => ?_) h S' hS'
  -- The loop part, iterations `0 … n-1`, from `Si`: one block check keeps the frame from `S`.
  have hblk : ∀ (cs : List ACode), FrameL C cs → (∀ y ∈ assignsL cs,
      y ∈ (ACode.forN n init ce post body).assigns) → ∀ T R,
      bindE (checkL C fs T 0 cs) (exitBlock T.ns) = .ok R →
      Frame (ACode.forN n init ce post body).assigns S T → ∀ T', R.nx = some T' →
      Frame (ACode.forN n init ce post body).assigns S T' := by
    intro cs hcs hN T R hR hT T' hT'
    obtain ⟨Rb, hRb, hR⟩ := bindE_ok hR
    exact hT.trans ((Frame.exitBlock (hcs fs T 0 Rb hRb) hR T' hT').mono hN)
  exact loopChk_frame C.L ce _ _ _ S n
    (fun i hi => hblk (body i) (hbody i) (fun y hy => hsub i hi y (List.mem_append_left _ hy)))
    (fun i hi => hblk (post i) (hpost i) (fun y hy => hsub i hi y (List.mem_append_right _ hy)))
    n 0 Si none RL (by omega) hRL hfi S1 h1

/-- A lookup that misses the front part reads the back part. -/
theorem look_append_of_none {A B : List (String × U256)} {y : String} (h : look A y = none) :
    look (A ++ B) y = look B y := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      obtain ⟨x, v⟩ := p
      rw [look_cons] at h
      rw [List.cons_append, look_cons]
      split at h
      · cases h
      · rw [ite_eq_right (by assumption)]; exact ih h

/-- Setting other names leaves a name's known value. -/
theorem look_ksetMany_not_mem {y : String} :
    ∀ (xs : List String) (os : List (Option U256)) (K : List (String × U256)), y ∉ xs →
      look (ksetMany K xs os) y = look K y
  | [], _, K, _ => by cases ‹List (Option U256)› <;> rfl
  | x :: xs, [], K, _ => rfl
  | x :: xs, o :: os, K, hy => by
      simp only [ksetMany]
      rw [look_ksetMany_not_mem xs os _ (fun h => hy (List.mem_cons_of_mem _ h)), look_kset,
        ite_eq_right (fun (h : x = y) => hy (h ▸ List.mem_cons_self))]

/-- `[let] rets := f(args)`: only the results change in the caller's scope. -/
theorem frame_call (C : Ctx) (decl : Bool) (rets : List String) (f : String) (args : List AExpr)
    (inst : List ACode) : Frame1 C (.call decl rets f args inst) := by
  -- Strategy: (1) invert the call's conditions and the helper body's check (its states are the
  -- helper's,
  -- not the caller's);
  -- (2) the three result shapes: a declaration adds the results in front and drops their old
  -- values; a statement call changes nothing; an assignment sets only the results
  -- (`look_ksetMany_not_mem`).
  intro fs S R h S' hS'
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  split at h
  · exact absurd h fail_ne
  split at h
  · exact absurd h fail_ne
  split at h
  · exact absurd h fail_ne
  obtain ⟨Rf, _, h⟩ := bindE_ok h
  obtain ⟨Rf', _, h⟩ := bindE_ok h
  obtain ⟨Sr?, _, h⟩ := bindE_ok h
  split at h
  · cases h; cases hS'
  rename_i Sr
  cases decl with
  | true =>
      simp only [↓reduceIte] at h
      split at h
      · cases h; cases hS'
        refine ⟨fun y hy => List.mem_append_right _ hy, fun y hy _ => ?_⟩
        simp only [ACode.assigns] at hy
        show look (known (rets.zip _) ++ S.K.filter fun p => decide (p.1 ∉ rets)) y = _
        rw [look_append_of_none (look_known_not_mem _ _ hy),
          look_filter_pred (q := fun x => decide (x ∉ rets))]
        simp [hy]
      · exact absurd h fail_ne
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · split at h
        · cases h; cases hS'; exact Frame.of_eq rfl rfl
        · exact absurd h fail_ne
      · split at h
        · cases h; cases hS'
          refine ⟨fun y hy => hy, fun y hy _ => ?_⟩
          simp only [ACode.assigns] at hy
          exact look_ksetMany_not_mem rets _ S.K hy
        · exact absurd h fail_ne

/-- The empty list. -/
theorem frameL_nil (C : Ctx) : FrameL C [] := by
  intro fs S k R h S' hS'
  simp only [checkL] at h
  cases h; cases hS'
  exact Frame.refl _ _

/-- A statement followed by a list. -/
theorem frameL_cons (C : Ctx) (x : ACode) (cs : List ACode) (h1 : Frame1 C x) (h2 : FrameL C cs) :
    FrameL C (x :: cs) := by
  intro fs S k R h S' hS'
  simp only [checkL] at h
  obtain ⟨R1, hR1, h⟩ := bindE_ok h
  split at h
  · cases h; cases hS'
  rename_i S1 hn
  obtain ⟨R2, hR2, h⟩ := bindE_ok h
  obtain ⟨lv, _, h⟩ := bindE_ok h
  cases h
  have f1 := (h1 fs S R1 (atE_ok hR1) S1 hn).mono (N' := assignsL (x :: cs))
    (fun y hy => by simp only [assignsL, List.mem_append]; exact Or.inl hy)
  have f2 := (h2 fs S1 (k + 1) R2 hR2 S' hS').mono (N' := assignsL (x :: cs))
    (fun y hy => by simp only [assignsL, List.mem_append]; exact Or.inr hy)
  exact f1.trans f2

mutual
/-- **The frame lemma** (one statement).

    In words: if the check accepts `x` from static state `S` and its normal exit is `S'`, then every
    name in scope at `S` is in scope at `S'`, and every name in scope at `S` that `x` does not
    assign (`ACode.assigns`: names it declares or assigns, call results, in nested blocks and every
    loop iteration) is known at `S'` exactly as at `S` (with the same value, or unknown at both).

    Hypotheses: `hO`, the hand-proved blocks keep every name (vacuous for an empty table,
    `OFrame.empty`).

    What it does not say: anything about the leave exit, the meaningful slots or the flags; it is
    about known values only.

    Used by: the cursor-loop rule `Acc1.forCursorPost` (`Midfall.Proofs.Coverage.Cursor`), hence
    the loop proofs of `Midfall.Examples.ParamInst` and `Midfall.Examples.ParamAdv`. -/
theorem check_frame (C : Ctx) (hO : OFrame C.OT) : (x : ACode) → Frame1 C x
  | .letE x e => frame_letE C x e
  | .assign x e => frame_assign C x e
  | .store a r i e => frame_mem C _ (Or.inl ⟨a, r, i, e, rfl⟩)
  | .copyCd d r i s w => frame_mem C _ (Or.inr (Or.inl ⟨d, r, i, s, w, rfl⟩))
  | .copyM d r i s r' i' w => frame_mem C _ (Or.inr (Or.inr (Or.inl ⟨d, r, i, s, r', i', w, rfl⟩)))
  | .revert0 => frame_mem C _ (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  | .callRevert s io => frame_mem C _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s, io, rfl⟩)))))
  | .ret a r i => frame_mem C _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, r, i, rfl⟩)))))
  | .block b => frame_block C b (checkL_frame C hO b)
  | .ifNZ ce b => frame_ifNZ C ce b (checkL_frame C hO b)
  | .forN n init ce post body => frame_forN C n init ce post body (checkL_frame C hO init)
      (fun i => checkL_frame C hO (post i)) (fun i => checkL_frame C hO (body i))
  | .call decl rets f args inst => frame_call C decl rets f args inst
  | .leave => frame_leave C
  | .opaque id => frame_opaque C hO id
  | .callFlag s x io => frame_callFlag C s x io
  | .switch e n key arm => frame_switch C e n key arm (fun j => checkL_frame C hO (arm j))
  | .codeCopy a d w => frame_codeCopy C a d w

/-- **The frame lemma** (a list, from any index). See `check_frame`. -/
theorem checkL_frame (C : Ctx) (hO : OFrame C.OT) : (cs : List ACode) → FrameL C cs
  | [] => frameL_nil C
  | x :: cs => frameL_cons C x cs (check_frame C hO x) (checkL_frame C hO cs)
end

/-! ### Lookup in frame lower bounds -/

/-- A lookup that hits the front part reads it. -/
theorem look_append_of_some {A B : List (String × U256)} {y : String} {w : U256}
    (h : look A y = some w) : look (A ++ B) y = some w := by
  induction A with
  | nil => cases h
  | cons p A ih =>
      obtain ⟨x, v⟩ := p
      rw [look_cons] at h
      rw [List.cons_append, look_cons]
      split at h
      · rw [ite_eq_left (by assumption)]; exact h
      · rw [ite_eq_right (by assumption)]; exact ih h

/-- Lookup in `E ++ keepK N S0` for a name outside `N`, when `E` lists only names of `N`. -/
theorem look_frameK {E : List (String × U256)} {N : List String} {S0 : SState} {y : String}
    (hE : ∀ p ∈ E, p.1 ∈ N) (hy : y ∉ N) : look (E ++ keepK N S0) y = look (keepK N S0) y := by
  refine look_append_of_none ?_
  cases h : look E y with
  | none => rfl
  | some v => exact absurd (hE _ (look_mem h)) hy

end Midfall.Proofs.Coverage
