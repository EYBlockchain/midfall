import Proto.Code.Code
import Proto.Kernel.StraightHolds

/-!
# Proto.Code.Basic: the invariant, the post-condition, and the static-state lemmas

## Purpose
What the soundness theorem of the annotated-code kernel says, and the lemmas about static states
it needs: the representation invariant `Inv`, the post-condition `Post` dictated by the meaning,
the hypotheses on the function environment (`FunsOk`) and on hand-proved blocks (`OpaqueOk`),
and how `Inv` survives leaving a scope, joining two paths, and the check combinators.

## Main definitions
* `Inv L env S σ V st`: names of `V` are `S.ns` (no duplicates), the known values are true, memory
  holds `σ` on `S.D`, not halted, call environment `env`.
* `Post L env fs n0 r R`: the post-condition the meaning's result `r` and the check's result `R`
  dictate (normal end, `leave`, or exact rejection).
* `FsOk`, `FunsOk`, `OpaqueOk`, `Sound1`, `SoundL`.

## Main statements
* `Inv.same`, `Inv.eok`, `Inv.aok`: the invariant ignores `activeWords`; checked expressions
  evaluate to their meaning.
* `Inv.exit`, `exitTo_inv`, `restore_drop`: leaving a scope.
* `joinS_left/right`, `joinO_left/right`: joining paths.
* `hoist_emitL`, `FunsOk.cons_nil`, `FunsOk.cenv`: the function environment.

## Proof strategy
List and lookup lemmas; no machine reasoning.

## Assumptions
None.

## References
SPEC §5.2–§5.3 (`Rep`, block contract shape); round 1's `KInv`/`KPost` (`Proto.Kernel.Straight`).
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-! ### The invariant and the post-condition -/

/-- **Representation invariant at static state `S`.** -/
def Inv (L : Layout) (env : ExecEnv) (S : SState) (σ : Store) (V : Vars) (st : EvmState) : Prop :=
  V.map Prod.fst = S.ns ∧ S.ns.Nodup ∧ KOk S.K V ∧ DInv L S.D σ st.memory ∧ st.halted = none ∧
    st.env = env

/-- **Post-condition** decided by the meaning `r` and the check's result `R`:
    * `next V σ`: normal end with variables `V`, at a static state `S'` that the check computed
      (whose scope is no smaller than `n0`), with the invariant;
    * `leave V σ`: `leave` with variables `V`; the check's leave state `S'` is the function scope
      `fs`, and the invariant holds of the innermost `|S'.ns|` bindings of `V` (the function's own
      variables, which is what the caller reads back);
    * `reject`: halted with revert and empty data. -/
def Post (L : Layout) (env : ExecEnv) (fs : Option (List String)) (n0 : Nat) (r : Res) (R : CRes)
    (V' : Vars) (st' : EvmState) (o : Outcome) : Prop :=
  match r with
  | .next V σ => o = .normal ∧ V' = V ∧ ∃ S', R.nx = some S' ∧ n0 ≤ S'.ns.length ∧ Inv L env S' σ V st'
  | .leave V σ => o = .leave ∧ V' = V ∧ ∃ S', R.lv = some S' ∧ fs = some S'.ns ∧
      S'.ns.length ≤ V.length ∧ Inv L env S' σ (V.drop (V.length - S'.ns.length)) st'
  | .reject => o = .halt ∧ Rejected st'

/-- The function scope (if any) is no larger than the current scope. -/
def FsOk (fs : Option (List String)) (S : SState) : Prop :=
  ∀ fns, fs = some fns → fns.length ≤ S.ns.length

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- The emitted declaration of a helper. -/
def FnSig.decl (sig : FnSig) : FDecl (DG c g) := ⟨sig.params, sig.rets, sig.body⟩

/-- **The function environment holds the helpers**: each resolves to its printed declaration, in
    a definition-site environment that resolves every name as `funs` does. -/
def FunsOk (F : Fns) (funs : FunEnv (DG c g)) : Prop :=
  ∀ f sig, F.lookup f = some sig →
    ∃ cenv, lookupFun funs f = some (sig.decl, cenv) ∧ ∀ h, lookupFun cenv h = lookupFun funs h

/-- An empty scope pushed by a block or loop changes no lookup. -/
theorem FunsOk.cons_nil {F : Fns} {funs : FunEnv (DG c g)} (h : FunsOk F funs) :
    FunsOk F ([] :: funs) := h

/-- The definition-site environment of a helper holds the helpers too. -/
theorem FunsOk.cenv {F : Fns} {funs cenv : FunEnv (DG c g)} (h : FunsOk F funs)
    (hc : ∀ x, lookupFun cenv x = lookupFun funs x) : FunsOk F cenv := by
  intro f sig hf
  obtain ⟨cenv', h1, h2⟩ := h f sig hf
  exact ⟨cenv', by rw [hc]; exact h1, fun x => by rw [h2, hc]⟩

/-- **Contract of the hand-proved blocks**: from any state satisfying the invariant at a static
    state meeting the entry's precondition, every run of its code ends as its meaning says, at
    the entry's post state, and such a run exists. -/
def OpaqueOk (L : Layout) (OT : OTable) : Prop :=
  ∀ id e, OT id = some e → ∀ (funs : FunEnv (DG c g)) env fs S σ V st, e.pre S = true →
    Inv L env S σ V st →
    TT funs V st (.stmts e.code) (Post L env fs S.ns.length (e.sem env V σ) ⟨some (e.post S), none⟩)

/-- Soundness of one statement (the shape of the main theorem). -/
def Sound1 (C : Ctx) (x : ACode) : Prop :=
  ∀ fs S R, x.check C fs S = .ok R → ∀ env (funs : FunEnv (DG c g)) V σ st,
    FsOk fs S → FunsOk C.F funs → Inv C.L env S σ V st →
    TT funs V st (.stmts (x.emit C.OT)) (Post C.L env fs S.ns.length (x.sem C env V σ) R)

/-- Soundness of a list. -/
def SoundL (C : Ctx) (cs : List ACode) : Prop :=
  ∀ fs S k R, checkL C fs S k cs = .ok R → ∀ env (funs : FunEnv (DG c g)) V σ st,
    FsOk fs S → FunsOk C.F funs → Inv C.L env S σ V st →
    TT funs V st (.stmts (emitL C.OT cs)) (Post C.L env fs S.ns.length (semL C env cs V σ) R)

end

/-! ### Basic facts -/

/-- The invariant ignores `activeWords`. -/
theorem Inv.same {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars}
    {st st' : EvmState} (h : Inv L env S σ V st) (hs : Same st st') : Inv L env S σ V st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, ?_, by rw [hs.2.2]; exact h5, by rw [hs.2.1]; exact h6⟩
  intro r i hi; rw [hs.1]; exact h4 r i hi

/-- Names in scope are bound. -/
theorem Inv.bound {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    (h : Inv L env S σ V st) : ∀ x ∈ S.ns, ∃ v, look V x = some v :=
  fun x hx => look_some_of_mem V x (h.1 ▸ hx)

/-- A checked expression evaluates to its meaning. -/
theorem Inv.eok {c : ExternalCalls} {g : ExternalGas} {L : Layout} {env : ExecEnv} {S : SState}
    {σ : Store} {V : Vars} {st : EvmState} (funs : FunEnv (DG c g)) (h : Inv L env S σ V st)
    {e : AExpr} (he : e.ok L S = true) : EOk funs V st e.toYul (e.eval env V σ) := by
  have := AExpr.eok L funs S V σ st h.bound h.2.2.1 h.2.2.2.1 e he
  rwa [h.2.2.2.2.2] at this

/-- A list of checked expressions evaluates to their meanings. -/
theorem Inv.aok {c : ExternalCalls} {g : ExternalGas} {L : Layout} {env : ExecEnv} {S : SState}
    {σ : Store} {V : Vars} {st : EvmState} (funs : FunEnv (DG c g)) (h : Inv L env S σ V st)
    {es : List AExpr} (he : es.all (AExpr.ok L S) = true) :
    AOk funs V st (es.map AExpr.toYul) (es.map (AExpr.eval env V σ)) := by
  have := AExpr.aok L funs S V σ st h.bound h.2.2.1 h.2.2.2.1 es he
  rwa [h.2.2.2.2.2] at this

/-- `fail` never succeeds. -/
theorem fail_ne {α : Type} {m : String} {a : α} : (fail m : Except CErr α) ≠ .ok a := by
  simp [fail]

/-- `atE` keeps successes. -/
theorem atE_ok {α : Type} {k : Nat} {x : Except CErr α} {a : α} (h : atE k x = .ok a) : x = .ok a := by
  cases x with
  | ok b => exact h
  | error e => cases h

/-- Inversion of `bindE`. -/
theorem bindE_ok {α β : Type} {x : Except CErr α} {f : α → Except CErr β} {b : β}
    (h : bindE x f = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | error e => cases h

/-- Lookup in a list filtered by names. -/
theorem look_filter_names (K : List (String × U256)) (ns : List String) (x : String) :
    look (K.filter fun p => decide (p.1 ∈ ns)) x = if x ∈ ns then look K x else none := by
  induction K with
  | nil => simp [look]
  | cons p K ih =>
      obtain ⟨y, w⟩ := p
      by_cases hy : y ∈ ns
      · simp only [List.filter_cons, hy, decide_true, ite_true, look_cons, ih]
        by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hyx]
      · simp only [List.filter_cons, hy, decide_false, Bool.false_eq_true, ite_false, ih,
          look_cons]
        by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hyx]

/-- Lookup in a suffix of a list without duplicate names. -/
theorem look_drop_of_mem {V : Vars} {n : Nat} {x : String} (hnd : (V.map Prod.fst).Nodup)
    (hx : x ∈ (V.drop n).map Prod.fst) : look (V.drop n) x = look V x := by
  conv => rhs; rw [← List.take_append_drop n V]
  rw [look_append_of_not_mem]
  intro hm
  rw [← List.take_append_drop n V, List.map_append] at hnd
  exact (List.nodup_append.mp hnd).2.2 x hm x hx rfl

/-- **Leaving to a sub-scope.** If the invariant holds at `S` and `ns` is the innermost-last
    suffix of `S.ns`, it holds at `S` restricted to `ns` for the corresponding suffix of `V`. -/
theorem Inv.exit {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    {ns : List String} (h : Inv L env S σ V st) (hs : S.ns.drop (S.ns.length - ns.length) = ns) :
    Inv L env ⟨ns, S.K.filter (fun p => decide (p.1 ∈ ns)), S.D⟩ σ (V.drop (V.length - ns.length)) st := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  have hlen : V.length = S.ns.length := by rw [← h1, List.length_map]
  have hnames : (V.drop (V.length - ns.length)).map Prod.fst = ns := by
    rw [List.map_drop, h1, hlen, hs]
  refine ⟨hnames, ?_, ?_, h4, h5, h6⟩
  · rw [← hs]; exact h2.sublist (List.drop_sublist _ _)
  · intro x v hx
    rw [look_filter_names] at hx
    split at hx
    · rename_i hxn
      rw [look_drop_of_mem (h1 ▸ h2) (by rw [hnames]; exact hxn)]
      exact h3 x v hx
    · cases hx

/-- The vendored `restore` is `restoreV`. -/
theorem restore_eq {c : ExternalCalls} {g : ExternalGas} (V V' : VEnv (DG c g)) :
    restore V V' = restoreV V V' := rfl

/-- **Leaving a block, normal exit.** -/
theorem exitTo_inv {L : Layout} {env : ExecEnv} {S' S'' : SState} {σ : Store} {V Vb : Vars}
    {st : EvmState} {ns : List String} (he : exitTo ns S' = .ok S'') (hV : V.map Prod.fst = ns)
    (h : Inv L env S' σ Vb st) : S''.ns = ns ∧ Inv L env S'' σ (restoreV V Vb) st := by
  simp only [exitTo] at he
  split at he
  · cases he
    have hl : V.length = ns.length := by rw [← hV, List.length_map]
    refine ⟨rfl, ?_⟩
    have := Inv.exit h (by assumption)
    simpa [restoreV, hl] using this
  · exact absurd he fail_ne

/-- Two nested restrictions to suffixes compose. -/
theorem restore_drop (V Vm : Vars) (m : Nat) (h1 : m ≤ Vm.length) (h2 : m ≤ V.length) :
    m ≤ (restoreV V Vm).length ∧
      (restoreV V Vm).drop ((restoreV V Vm).length - m) = Vm.drop (Vm.length - m) := by
  simp only [restoreV, List.length_drop, List.drop_drop]
  refine ⟨by omega, ?_⟩
  congr 1
  omega

/-! ### Joins -/

/-- A value known after the join is known on both paths. -/
theorem look_kjoin {K1 K2 : List (String × U256)} {x : String} {v : U256}
    (h : look (kjoin K1 K2) x = some v) : look K1 x = some v ∧ look K2 x = some v := by
  have hm := look_mem h
  simp only [kjoin, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hm
  exact hm.2

/-- The invariant at the left state implies it at the join. -/
theorem joinS_left {L : Layout} {env : ExecEnv} {S1 S2 S : SState} {σ : Store} {V : Vars}
    {st : EvmState} (hj : joinS L S1 S2 = .ok S) (h : Inv L env S1 σ V st) :
    S.ns = S1.ns ∧ Inv L env S σ V st := by
  simp only [joinS] at hj
  split at hj
  · cases hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨rfl, h1, h2, fun x v hx => h3 x v (look_kjoin hx).1, h4.join_left, h5, h6⟩
  · exact absurd hj fail_ne

/-- The invariant at the right state implies it at the join. -/
theorem joinS_right {L : Layout} {env : ExecEnv} {S1 S2 S : SState} {σ : Store} {V : Vars}
    {st : EvmState} (hj : joinS L S1 S2 = .ok S) (h : Inv L env S2 σ V st) :
    S.ns = S2.ns ∧ Inv L env S σ V st := by
  simp only [joinS] at hj
  split at hj
  · rename_i heq
    cases hj
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
    exact ⟨heq, heq ▸ h1, heq ▸ h2, fun x v hx => h3 x v (look_kjoin hx).2, h4.join_right, h5, h6⟩
  · exact absurd hj fail_ne

/-- Join of optional states, left present. -/
theorem joinO_left {L : Layout} {S1 : SState} {o2 o : Option SState}
    (hj : joinO L (some S1) o2 = .ok o) :
    ∃ S, o = some S ∧ S.ns = S1.ns ∧ ∀ env σ V st, Inv L env S1 σ V st → Inv L env S σ V st := by
  cases o2 with
  | none => cases hj; exact ⟨S1, rfl, rfl, fun _ _ _ _ h => h⟩
  | some S2 =>
      simp only [joinO] at hj
      cases hS : joinS L S1 S2 with
      | error e => rw [hS] at hj; cases hj
      | ok S =>
          rw [hS] at hj; cases hj
          refine ⟨S, rfl, ?_, fun _ _ _ _ h => (joinS_left hS h).2⟩
          simp only [joinS] at hS; split at hS
          · cases hS; rfl
          · exact absurd hS fail_ne

/-- Join of optional states, right present. -/
theorem joinO_right {L : Layout} {S2 : SState} {o1 o : Option SState}
    (hj : joinO L o1 (some S2) = .ok o) :
    ∃ S, o = some S ∧ S.ns = S2.ns ∧ ∀ env σ V st, Inv L env S2 σ V st → Inv L env S σ V st := by
  cases o1 with
  | none => cases hj; exact ⟨S2, rfl, rfl, fun _ _ _ _ h => h⟩
  | some S1 =>
      simp only [joinO] at hj
      cases hS : joinS L S1 S2 with
      | error e => rw [hS] at hj; cases hj
      | ok S =>
          rw [hS] at hj; cases hj
          refine ⟨S, rfl, ?_, fun _ _ _ _ h => (joinS_right hS h).2⟩
          simp only [joinS] at hS; split at hS
          · rename_i heq; cases hS; exact heq
          · exact absurd hS fail_ne

/-! ### Hoisting -/

/-- Every emitted top-level statement is not a function definition. -/
theorem emitL_noFun (OT : OTable) : ∀ cs : List ACode, ∀ s ∈ emitL OT cs, notFunDef s = true := by
  intro cs
  induction cs with
  | nil => intro s hs; simp [emitL] at hs
  | cons x cs ih =>
      intro s hs
      simp only [emitL, List.mem_append] at hs
      rcases hs with hs | hs
      · cases x with
        | «opaque» id =>
            simp only [ACode.emit] at hs
            split at hs
            · rename_i e _
              exact List.all_eq_true.mp e.noFun s hs
            · simp at hs
        | call decl rets f args inst =>
            simp only [ACode.emit] at hs
            split at hs
            · simp at hs; subst hs; rfl
            · split at hs <;> (simp at hs; subst hs; rfl)
        | _ => simp [ACode.emit, revertYul] at hs <;> (subst hs; rfl)
      · exact ih s hs

/-- A list of non-definitions hoists nothing. -/
theorem hoist_nil_of {c : ExternalCalls} {g : ExternalGas} : ∀ ss : List (Stmt EVM.Op), (∀ s ∈ ss, notFunDef s = true) →
    hoist (DG c g) ss = [] := by
  intro ss
  induction ss with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro h
      have h1 := h s (by simp)
      have h2 := ih (fun t ht => h t (by simp [ht]))
      cases s with
      | funDef => simp [notFunDef] at h1
      | _ => exact h2

/-- **Emitted code hoists nothing.** -/
theorem hoist_emitL {c : ExternalCalls} {g : ExternalGas} (OT : OTable) (cs : List ACode) :
    hoist (DG c g) (emitL OT cs) = [] :=
  hoist_nil_of _ (emitL_noFun OT cs)

end Proto.AC
