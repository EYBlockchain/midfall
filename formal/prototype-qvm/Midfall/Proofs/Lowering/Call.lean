import Midfall.Proofs.Lowering.Loop

/-!
# Midfall.Proofs.Lowering.Call: soundness of helper calls

## Purpose
The `call` case of the soundness theorem: `[let] rets := f(args)` (or `f(args)`), where the IR
carries `inst`, the helper's body annotated for this call site. The check binds the parameters'
statically known values from the arguments' and checks `inst` in that state, so a helper with
pointer parameters is re-checked at each call site with that site's pointers. The Yul code looks the
helper up by name in the function environment; the hypothesis `FunsOk` says it finds the printed
declaration, and the check says `inst` erases to its body.

## Main definitions
None.

## Main statements
* `KOk_of_sub`, `mem_known_zip`, `KOk_letCall`, `ksetMany_ok`: known values across a call.
* `paramFlags_spec`, `fnStart_flagInv`: the flag invariant at a helper's entry.
* `sound_call`: the case of the main theorem.

## Proof strategy
`ERes.call` (the big-step call rule of `Midfall.Proofs.Yul.Run`) with the body as `block_tt` of
`inst` in the definition-site environment `cenv` (which holds the helpers too, `FunsOk.cenv`); the
normal and `leave` exits of the body are joined, and the result values are read off the body's final
environment. Then `TT.letCall` / `TT.assignCall` / `TT.exprCall`. The body's frame (`MemKeep`,
from a state `Same` as the caller's) is the call's.

## Assumptions
None; at every world. Restrictions checked by `check`: arity, distinct parameter/result names,
results of `let` fresh, results of an assignment in scope. Flags across a call: the callee starts
clean when the caller is, with the parameters whose argument is a flag expression and its results (0
at entry) as flags; after the call the caller is clean when the callee's exit is, and its only flag
is the receiving variable of a single result that is a flag at the callee's exit. The caller's other
flags are dropped: the callee may make a call that fails, after which they are no longer 0.

## References
SPEC §5.3 (helper calls); vendored `Step.callOk`. Transcribed from prototype round 4a,
`Proto/Code/Call.lean`, with round 4b's `KOk_filter_names` and the decided change on flags across
helper calls (`callFlagInv`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-! ### Known values across a call -/

/-- In a list without duplicate names, an entry is what lookup finds. -/
theorem look_of_mem_nodup {V : Vars} {x : String} {v : U256} (hnd : (V.map Prod.fst).Nodup)
    (hm : (x, v) ∈ V) : look V x = some v := by
  induction V with
  | nil => cases hm
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      simp only [List.map_cons, List.nodup_cons] at hnd
      rw [look_cons]
      rcases List.mem_cons.mp hm with h | h
      · cases h; simp
      · have hy : y ≠ x := by
          intro hyx; subst hyx; exact hnd.1 (List.mem_map.mpr ⟨_, h, rfl⟩)
        simp only [hy, ite_false]; exact ih hnd.2 h

/-- Known values that are entries of a duplicate-free environment are true of it. -/
theorem KOk_of_sub {K V : Vars} (hnd : (V.map Prod.fst).Nodup) (h : ∀ p ∈ K, p ∈ V) : KOk K V :=
  fun _ _ hx => look_of_mem_nodup hnd (h _ (look_mem hx))

/-- An entry of `known (xs.zip (as.map f))` is an entry of `xs.zip (as.map g)` when `g` agrees with
    `f` wherever `f` is known. -/
theorem mem_known_zip {α : Type} (f : α → Option U256) (g : α → U256)
    (hfg : ∀ a v, f a = some v → g a = v) :
    ∀ (xs : List String) (as : List α) (x : String) (v : U256),
      (x, v) ∈ known (xs.zip (as.map f)) → (x, v) ∈ xs.zip (as.map g) := by
  intro xs
  induction xs with
  | nil => intro as x v h; simp [known] at h
  | cons y xs ih =>
      intro as x v h
      cases as with
      | nil => simp [known] at h
      | cons a as =>
          simp only [List.map_cons, List.zip_cons_cons] at h ⊢
          cases hf : f a with
          | none => rw [hf] at h; simp only [known] at h; exact List.mem_cons_of_mem _ (ih as x v h)
          | some w =>
              rw [hf] at h
              simp only [known, List.mem_cons, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩ | h
              · rw [hfg a _ hf]; exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih as x v h)

/-- Lookup past a prefix that binds `x`. -/
theorem look_append_some {A B : Vars} {x : String} {w : U256} (h : look A x = some w) :
    look (A ++ B) x = some w := by
  induction A with
  | nil => simp [look] at h
  | cons p A ih =>
      obtain ⟨y, u⟩ := p
      rw [look_cons] at h
      rw [List.cons_append, look_cons]
      by_cases hy : y = x
      · simp only [hy, ite_true] at h ⊢; exact h
      · simp only [hy, ite_false] at h ⊢; exact ih h

/-- Lookup past a prefix that does not bind `x`. -/
theorem look_append_none {A B : Vars} {x : String} (h : look A x = none) :
    look (A ++ B) x = look B x := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      obtain ⟨y, u⟩ := p
      rw [look_cons] at h
      rw [List.cons_append, look_cons]
      by_cases hy : y = x
      · simp only [hy, ite_true] at h; cases h
      · simp only [hy, ite_false] at h ⊢; exact ih h

/-- **Known values after `let rets := f(…)`.** -/
theorem KOk_letCall {α : Type} (f : α → Option U256) (g : α → U256)
    (hfg : ∀ a v, f a = some v → g a = v) {rets : List String} {ys : List α} {K V : Vars}
    (hK : KOk K V) (hnd : ((rets.zip (ys.map g) ++ V).map Prod.fst).Nodup)
    (hfresh : ∀ x ∈ rets, x ∉ V.map Prod.fst) :
    KOk (known (rets.zip (ys.map f)) ++ K) (rets.zip (ys.map g) ++ V) := by
  intro x v hx
  cases hA : look (known (rets.zip (ys.map f))) x with
  | some w =>
      rw [look_append_some hA] at hx; cases hx
      exact look_of_mem_nodup hnd (List.mem_append_left _
        (mem_known_zip f g hfg rets ys x _ (look_mem hA)))
  | none =>
      rw [look_append_none hA] at hx
      have hV := hK x v hx
      have hxV : x ∈ V.map Prod.fst := by
        obtain ⟨u, hu⟩ : ∃ u, look V x = some u := ⟨v, hV⟩
        exact List.mem_map.mpr ⟨_, look_mem hu, rfl⟩
      rw [look_append_of_not_mem]
      · exact hV
      · intro hm
        have := (List.of_mem_zip (List.mem_map.mp hm).choose_spec.1).1
        rw [← (List.mem_map.mp hm).choose_spec.2] at hxV
        exact hfresh _ this hxV

/-- Lookup in a list filtered by a predicate on names: the entry is kept iff its name passes. -/
theorem look_filter_pred (K : List (String × U256)) (q : String → Bool) (x : String) :
    look (K.filter fun p => q p.1) x = if q x then look K x else none := by
  induction K with
  | nil => simp [look]
  | cons p K ih =>
      obtain ⟨y, w⟩ := p
      by_cases hy : q y = true
      · simp only [List.filter_cons, hy, ite_true, look_cons, ih]
        by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hyx]
      · simp only [List.filter_cons, hy, Bool.false_eq_true, ite_false, ih, look_cons]
        by_cases hyx : y = x
        · subst hyx; simp [hy]
        · simp [hyx]

/-- Dropping known values by name keeps the known values true. Used by the `let … := f(…)` case,
    whose static state forgets the old values of the declared names. -/
theorem KOk_filter_names {K V : Vars} {q : String → Bool} (h : KOk K V) :
    KOk (K.filter fun p => q p.1) V := by
  intro x v hx
  rw [look_filter_pred] at hx
  split at hx
  · exact h x v hx
  · cases hx

/-- `vsetMany` keeps the names. -/
theorem vsetMany_names : ∀ (V : Vars) (xs : List String) (vs : List U256),
    (vsetMany V xs vs).map Prod.fst = V.map Prod.fst := by
  intro V xs
  induction xs generalizing V with
  | nil => intro vs; rfl
  | cons x xs ih =>
      intro vs
      cases vs with
      | nil => rfl
      | cons v vs =>
          show (vsetMany (vset V x v) xs vs).map Prod.fst = _
          rw [ih, vset_names]

/-- The vendored `VEnv.setMany` is `vsetMany`. -/
theorem setMany_eq {c : ExternalCalls} {g : ExternalGas} (V : VEnv (DG c g)) (xs : List String)
    (vs : List U256) : VEnv.setMany V xs vs = vsetMany V xs vs := by
  simp only [VEnv.setMany, vsetMany, venv_set_eq]

/-- **Known values after `rets := f(…)`** (sequential updates on both sides). -/
theorem ksetMany_ok {α : Type} (f : α → Option U256) (g : α → U256)
    (hfg : ∀ a v, f a = some v → g a = v) :
    ∀ (xs : List String) (ys : List α) (K V : Vars), KOk K V → (∀ x ∈ xs, x ∈ V.map Prod.fst) →
      KOk (ksetMany K xs (ys.map f)) (vsetMany V xs (ys.map g)) := by
  intro xs
  induction xs with
  | nil => intro ys K V hK _; exact hK
  | cons x xs ih =>
      intro ys K V hK hx
      cases ys with
      | nil => exact hK
      | cons y ys =>
          show KOk (ksetMany (kset K x (f y)) xs (ys.map f)) (vsetMany (vset V x (g y)) xs (ys.map
              g))
          refine ih ys _ _ ?_ (fun z hz => by rw [vset_names]; exact hx z (by simp [hz]))
          exact kset_ok hK (fun w hw => (hfg y w hw).symm)
            (look_vset_same V x _ (hx x (by simp))) (fun z hxz => look_vset_ne V x z _ hxz)

/-- A block's leave result is no longer than the environment it was opened at. -/
theorem blockRes_leave_len {W Ve : Vars} {r : Res} {σ : Store} (h : blockRes W r = .leave Ve σ) :
    Ve.length ≤ W.length := by
  cases r with
  | next => cases h
  | reject => cases h
  | «leave» Vm σm =>
      simp only [blockRes, Res.leave.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [restoreV, List.length_drop]; omega
  | returned => cases h

/-- The vendored zero-initialised results are `fnEnv`'s. -/
theorem fnEnv_eq {c : ExternalCalls} {g : ExternalGas} (sig : FnSig) (vs : List U256) :
    (FnSig.decl (c := c) (g := g) sig).params.zip vs ++
      bindZeros (DG c g) (FnSig.decl (c := c) (g := g) sig).rets =
      fnEnv sig vs := rfl

/-- A parameter flagged by `paramFlags` is paired with a flag expression. -/
theorem paramFlags_spec (S : SState) (y : String) : ∀ (ps : List String) (as : List AExpr),
    y ∈ paramFlags S ps as → ∃ a, (y, a) ∈ ps.zip as ∧ isFlagE S a = true := by
  intro ps
  induction ps with
  | nil => intro as h; simp [paramFlags] at h
  | cons p ps ih =>
      intro as h
      cases as with
      | nil => simp [paramFlags] at h
      | cons a as =>
          simp only [paramFlags, List.mem_append] at h
          rcases h with h | h
          · split at h
            · rename_i hf
              simp only [List.mem_singleton] at h
              subst h
              exact ⟨a, by simp, hf⟩
            · cases h
          · obtain ⟨b, hb, hf⟩ := ih as h
            exact ⟨b, by simp [hb], hf⟩

/-- Pairs survive mapping the second components. -/
theorem mem_zip_map {α β : Type} {x : String} {a : α} (g : α → β) :
    ∀ (xs : List String) (as : List α), (x, a) ∈ xs.zip as → (x, g a) ∈ xs.zip (as.map g) := by
  intro xs
  induction xs with
  | nil => intro as h; simp at h
  | cons y xs ih =>
      intro as h
      cases as with
      | nil => simp at h
      | cons b as =>
          simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq, List.map_cons] at h ⊢
          rcases h with ⟨rfl, rfl⟩ | h
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr (ih as h)

/-- **The flag invariant at a helper's entry.** -/
theorem fnStart_flagInv {S : SState} {σ : Store} {V : Vars} {env : ExecEnv} (sig : FnSig)
    (args : List AExpr) (ks : List (Option U256)) (D : DSet) (hF : FlagInv S σ V)
    (hnd : ((fnEnv sig (args.map (AExpr.eval env V σ))).map Prod.fst).Nodup) :
    FlagInv (fnStart sig ks D S.clean (paramFlags S sig.params args)) σ
      (fnEnv sig (args.map (AExpr.eval env V σ))) := by
  refine ⟨hF.1, fun hg y hy => ?_⟩
  simp only [fnStart, List.mem_append] at hy
  rcases hy with hy | hy
  · obtain ⟨a, ha, hf⟩ := paramFlags_spec S y _ _ hy
    rw [look_of_mem_nodup hnd (List.mem_append_left _ (mem_zip_map _ _ _ ha))]
    exact isFlagE_zero hF hg env a hf
  · rw [look_of_mem_nodup hnd (List.mem_append_right _ (List.mem_map.mpr ⟨y, hy, rfl⟩))]
    rfl

/-- The flag invariant after a call: the receiving variable of a single flagged result. -/
theorem retFlags_flagInv {Sr : SState} {σ' : Store} {Ve : Vars} {rets srets : List String}
    {V' : Vars} (hF : FlagInv Sr σ' Ve)
    (hv : ∀ r q, rets = [r] → srets = [q] → look V' r = some ((look Ve q).getD 0)) :
    ∀ y ∈ retFlags Sr rets srets, σ' ghost ≠ 0 → (look V' y).getD 0 = 0 := by
  intro y hy hg
  unfold retFlags at hy
  split at hy
  · rename_i r q
    split at hy
    · rename_i hq
      simp only [List.mem_singleton] at hy
      subst hy
      rw [hv y q rfl rfl]
      exact hF.2 hg q hq
    · cases hy
  · cases hy

/-- Lookup after a multi-assignment, of a name not assigned. -/
theorem look_vsetMany_not_mem : ∀ (V : Vars) (xs : List String) (vs : List U256) (y : String),
    y ∉ xs → look (vsetMany V xs vs) y = look V y
  | _, [], _, _, _ => rfl
  | _, _ :: _, [], _, _ => rfl
  | V, x :: xs, v :: vs, y, h => by
      show look (vsetMany (vset V x v) xs vs) y = _
      rw [look_vsetMany_not_mem _ xs vs y (fun hm => h (List.mem_cons_of_mem _ hm)),
        look_vset_ne V x y v (fun e => h (e ▸ List.mem_cons_self))]

/-- **The flag invariant after a helper call** (the decision on flags across helper calls).
    * Statement: a state `S'` whose `clean` and `flags` are those the check gives after a call
      (`callClean`, `callFlags`) satisfies the flag invariant at the store `σ'` and variables `V'`
      after the call.
    * Hypotheses: `hF`, `hFr`: the flag invariant before the call (caller) and at the helper's exit;
      `hg`: if the instance makes no flag call, the ghost is unchanged by the call
      (`ghost_noFlagL`); `hv`: the receiving variable of a single result holds the helper's result;
      `hkeep`: the call changes no variable outside `rets`.
    * Does not say: anything about the other fields of `S'`.
    * Used in: the three result shapes of `sound_call`. -/
theorem callFlagInv {S Sr S' : SState} {inst : List ACode} {σ σ' : Store} {V Ve V' : Vars}
    {rets srets : List String}
    (hc : S'.clean = callClean inst S Sr) (hfl : S'.flags = callFlags inst S Sr rets srets)
    (hF : FlagInv S σ V) (hFr : FlagInv Sr σ' Ve)
    (hg : noFlagL inst = true → σ' ghost = σ ghost)
    (hv : ∀ r q, rets = [r] → srets = [q] → look V' r = some ((look Ve q).getD 0))
    (hkeep : ∀ y, y ∉ rets → look V' y = look V y) : FlagInv S' σ' V' := by
  -- Strategy: (1) clean: from the caller (ghost unchanged) or from the helper's exit;
  -- (2) a flag: the receiving variable (`retFlags_flagInv`) or a caller flag not assigned.
  refine ⟨fun hcl => ?_, fun hg' y hy => ?_⟩
  · -- (1)
    rw [hc] at hcl
    unfold callClean at hcl
    split at hcl
    · rename_i hn
      simp only [Bool.or_eq_true] at hcl
      rcases hcl with h1 | h1
      · rw [hg hn]; exact hF.1 h1
      · exact hFr.1 h1
    · exact hFr.1 hcl
  · -- (2)
    rw [hfl] at hy
    unfold callFlags at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact retFlags_flagInv hFr hv y hy hg'
    · split at hy
      · rename_i hn
        obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
        have hy2 : y ∉ rets := by simpa using hy2
        rw [hkeep y hy2]
        exact hF.2 (by rw [← hg hn]; exact hg') y hy1
      · cases hy

open YulSemantics.SyntaxEq in
/-- **Helper calls.** Soundness of `call decl rets f args inst` at the world `W`, given soundness of
    `inst`. The helper body's run ends at an admissible oracle keeping `ω` outside the instance's
    sites; that oracle is the call's. -/
theorem sound_call (W : World) (C : Ctx) (decl : Bool) (rets : List String) (f : String)
    (args : List AExpr) (inst : List ACode) (hinst : SoundL W C inst) :
    Sound1 W C (.call decl rets f args inst) := by
  -- Strategy: see the module header. (1) invert the check; (2) the call expression's results by
  -- `ERes.call`, the body by `block_tt` of `inst`; (3) the statement by `TT.letCall`,
  -- `TT.exprCall` or `TT.assignCall`, the static state after it from the joined exit state.
  intro fs S R lo hi h hsite env funs V σ st ω hω hfs hF hI
  simp only [ACode.sites] at hsite
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i sig hsig
  split at h
  · exact absurd h fail_ne
  rename_i hargs
  split at h
  · exact absurd h fail_ne
  rename_i har
  split at h
  · exact absurd h fail_ne
  rename_i herase
  obtain ⟨Rf, hRf, h⟩ := bindE_ok h
  obtain ⟨Rf', hRf', h⟩ := bindE_ok h
  obtain ⟨Sr?, hSr, h⟩ := bindE_ok h
  have hargs' : args.all (AExpr.ok C.L S) = true := by simpa using hargs
  have har2 := by simpa using har
  have har' : args.length = sig.params.length ∧ (sig.params ++ sig.rets).Nodup := har2.1
  -- None of the parameters, return names and result names is the key's address variable.
  have hfree : ∀ x ∈ sig.params ++ sig.rets ++ rets, C.L.varFree x = true := by
    intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact har2.2.1 x hx
    · exact har2.2.2.1 x hx
    · exact har2.2.2.2 x hx
  have hbody : emitL C.OT inst = sig.body := stmtsBeq_eq _ _ (by simpa using herase)
  obtain ⟨cenv, hl, hc⟩ := hF f sig hsig
  have hFc : FunsOk C.F cenv := hF.cenv hc
  have ha := hI.aok funs hargs'
  -- (2) the call expression
  let vs := args.map (AExpr.eval env V σ)
  let Vf := fnEnv sig vs
  let B : Oracle → Res := fun ω' => blockRes Vf (semL C env ω' inst Vf σ)
  let Sf := fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean (paramFlags S sig.params args)
  let Rv : List U256 → EvmState → Prop := fun rvs st2 => ∃ ω' Ve σ' Sr, W.Adm ω' ∧
    Keep lo hi ω ω' ∧ (B ω' = .next Ve σ' ∨ B ω' = .leave Ve σ') ∧
    rvs = sig.rets.map (fun x => (look Ve x).getD 0) ∧ Sr? = some Sr ∧ Inv C.L env Sr σ' Ve st2 ∧
    (noFlagL inst = true → σ' ghost = σ ghost) ∧ MemKeep C.L st.memory st2.memory
  let H : EvmState → Prop := fun st2 => (∃ ω', W.Adm ω' ∧ Keep lo hi ω ω' ∧
    ((B ω' = .reject ∧ Rejected st2) ∨
      ∃ w σr, B ω' = .returned w σr ∧ st2.halted = some (.ret, Bytes.wordBytes w) ∧ σr ghost = 0))
    ∧ MemKeep C.L st.memory st2.memory
  have hvs : vs.length = sig.params.length := by simp [vs, har'.1]
  have hfgS : ∀ (e : AExpr) v, AExpr.stat S.K e = some v → AExpr.eval env V σ e = v :=
    fun e v he => AExpr.stat_sound hI.2.2.1 env σ e v he
  have he : ERes funs V st (.call f (args.map AExpr.toYul)) Rv H := by
    refine ERes.call ha hl hvs (fun st1 hs => ?_)
    rw [fnEnv_eq]
    show TT cenv Vf st1 (.stmt (.block sig.body)) _
    rw [← hbody]
    have hI1 := hI.same hs
    have hnd : (Vf.map Prod.fst).Nodup := by
      simp only [Vf, fnEnv, List.map_append, List.map_map]
      rw [List.map_fst_zip (by omega)]
      simpa [Function.comp_def] using har'.2
    have hInvf : Inv C.L env Sf σ Vf st1 := by
      refine ⟨?_, har'.2, ?_, hI1.2.2.2.1, hI1.2.2.2.2.1, hI1.2.2.2.2.2.1,
        fnStart_flagInv sig args _ S.D hI1.2.2.2.2.2.2.1 hnd,
        RomVar.of_not_mem fun ro hr hm => varFree_ne (hfree ro.var
          (List.mem_append_left rets (hm : ro.var ∈ sig.params ++ sig.rets))) hr rfl⟩
      · simp only [Vf, fnEnv, Sf, fnStart, List.map_append, List.map_map]
        rw [List.map_fst_zip (by omega)]
        simp [Function.comp_def]
      · refine KOk_of_sub hnd fun p hp => ?_
        simp only [Sf, fnStart, List.mem_append] at hp
        rcases hp with hp | hp
        · exact List.mem_append_left _ (mem_known_zip _ _ hfgS _ _ _ _ hp)
        · exact List.mem_append_right _ hp
    have T := block_tt W C inst hinst (atE_ok hRf) hsite hRf' (fs := some (sig.params ++ sig.rets))
      hω (fun fns hf => by cases hf; exact Nat.le_refl _) hFc hInvf
    refine T.conseq ?_
    intro Vend st2 o ⟨⟨ω', hω', hk, hq⟩, hm⟩
    have hm' : MemKeep C.L st.memory st2.memory := (MemKeep.of_same hs).trans hm
    dsimp only at hq
    simp only [Post] at hq
    split at hq
    · rename_i Ve σ' hB
      obtain ⟨rfl, rfl, S', hS', _, hI'⟩ := hq
      rw [hS'] at hSr
      obtain ⟨Sr, rfl, _, hw⟩ := joinO_left hSr
      show Rv _ _
      refine ⟨ω', Vend, σ', Sr, hω', hk, Or.inl hB, rfl, rfl, hw _ _ _ _ hI', fun hn => ?_, hm'⟩
      have hgk : GhostKeep (σ ghost) (B ω') := (ghost_noFlagL C env ω' inst hn Vf σ).block
      simp only [B] at hgk
      rw [hB] at hgk
      exact hgk
    · rename_i Ve σ' hB
      obtain ⟨rfl, rfl, S', hS', hfs', hle, hI'⟩ := hq
      have hns : S'.ns = sig.params ++ sig.rets := (Option.some.inj hfs').symm
      rw [hns] at hle hI'
      have hlen : Vend.length = (sig.params ++ sig.rets).length := by
        have h1 := blockRes_leave_len hB
        have h2 : Vf.length = (sig.params ++ sig.rets).length := by
          rw [← List.length_map (f := Prod.fst), hInvf.1]; rfl
        omega
      rw [hlen, Nat.sub_self, List.drop_zero] at hI'
      rw [hS'] at hSr
      obtain ⟨Sr, rfl, _, hw⟩ := joinO_right hSr
      show Rv _ _
      refine ⟨ω', Vend, σ', Sr, hω', hk, Or.inr hB, rfl, rfl, hw _ _ _ _ hI', fun hn => ?_, hm'⟩
      have hgk : GhostKeep (σ ghost) (B ω') := (ghost_noFlagL C env ω' inst hn Vf σ).block
      simp only [B] at hgk
      rw [hB] at hgk
      exact hgk
    · rename_i hB
      obtain ⟨rfl, hr⟩ := hq
      exact ⟨⟨ω', hω', hk, Or.inl ⟨hB, hr⟩⟩, hm'⟩
    · rename_i w σr hB
      obtain ⟨rfl, hr⟩ := hq
      exact ⟨⟨ω', hω', hk, Or.inr ⟨w, σr, hB, hr⟩⟩, hm'⟩
  -- (3) the statement
  have hsem : ∀ ω' Ve σ', (B ω' = .next Ve σ' ∨ B ω' = .leave Ve σ') →
      (ACode.call decl rets f args inst).sem C env ω' V σ =
        .next (if decl then rets.zip (sig.rets.map fun x => (look Ve x).getD 0) ++ V
          else vsetMany V rets (sig.rets.map fun x => (look Ve x).getD 0)) σ' := by
    intro ω' Ve σ' hB
    simp only [ACode.sem, hsig]
    rcases hB with hB | hB <;> (simp only [B, Vf, vs] at hB; rw [hB])
  have hhalt : ∀ st', H st' → PostW W C.L env fs S.ns.length
      (fun ω' => (ACode.call decl rets f args inst).sem C env ω' V σ) R lo hi ω V st' .halt ∧
      MemKeep C.L st.memory st'.memory := by
    rintro st' ⟨⟨ω', hω', hk, hB | ⟨w, σr, hB, hr⟩⟩, hm⟩
    · refine ⟨⟨ω', hω', hk, ?_⟩, hm⟩
      dsimp only
      simp only [ACode.sem, hsig]
      have hB1 := hB.1
      simp only [B, Vf, vs] at hB1
      rw [hB1]
      exact ⟨rfl, hB.2⟩
    · refine ⟨⟨ω', hω', hk, ?_⟩, hm⟩
      dsimp only
      simp only [ACode.sem, hsig]
      simp only [B, Vf, vs] at hB
      rw [hB]
      exact ⟨rfl, hr⟩
  have hfgR : ∀ (Sr : SState) (Ve : Vars) σ' st2, Inv C.L env Sr σ' Ve st2 →
      ∀ x v, look Sr.K x = some v → (fun x => (look Ve x).getD 0) x = v :=
    fun Sr Ve σ' st2 hIr x v hx => by simp [hIr.2.2.1 x v hx]
  cases decl with
  | true =>
      simp only [ACode.emit, ite_true]
      refine TT.single (TT.letCall he (fun rvs st' hrv => ?_) hhalt)
      obtain ⟨ω', Ve, σ', Sr, hω', hk, hB, rfl, hSr', hIr, hgk, hm⟩ := hrv
      rw [hSr'] at h
      simp only [↓reduceIte] at h
      split at h
      · rename_i hcond
        cases h
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
        obtain ⟨⟨hlen, hnd⟩, hfr⟩ := hcond
        refine ⟨by simp [hlen], ⟨ω', hω', hk, ?_⟩, hm⟩
        dsimp only
        rw [hsem ω' Ve σ' hB]
        simp only [ite_true]
        have hnames : (rets.zip (sig.rets.map fun x => (look Ve x).getD 0) ++ V).map Prod.fst =
            rets ++ S.ns := by
          rw [List.map_append, List.map_fst_zip (by simp [hlen]), hI.1]
        have hnd' : (rets ++ S.ns).Nodup :=
          List.nodup_append.mpr ⟨hnd, hI.2.1, fun a ha b hb hab => by subst hab; exact hfr a ha hb⟩
        refine ⟨rfl, rfl, _, rfl, by simp, hnames, hnd', ?_, hIr.2.2.2.1, hIr.2.2.2.2.1,
          hIr.2.2.2.2.2.1, callFlagInv rfl rfl hI.2.2.2.2.2.2.1 hIr.2.2.2.2.2.2.1 hgk ?_ ?_,
          hI.2.2.2.2.2.2.2.frame fun ro hr hm => ?_⟩
        · exact KOk_letCall (look Sr.K) _ (hfgR Sr Ve σ' st' hIr)
            (KOk_filter_names (q := fun x => decide (x ∉ rets)) hI.2.2.1) (hnames ▸ hnd')
            (fun x hx => by rw [hI.1]; exact hfr x hx)
        · rintro r q rfl hq
          simp [look_cons, hq]
        · intro y hy
          exact look_append_of_not_mem (by rw [List.map_fst_zip (by simp [hlen])]; exact hy)
        · have hnr : ro.var ∉ rets := fun hx =>
            varFree_ne (hfree ro.var (by simp [hx])) hr rfl
          refine ⟨(List.mem_append.mp hm).resolve_left hnr, ?_⟩
          exact look_append_of_not_mem (by rw [List.map_fst_zip (by simp [hlen])]; exact hnr)
      · exact absurd h fail_ne
  | false =>
      simp only [ACode.emit, Bool.false_eq_true, ite_false]
      split
      · -- `f(args)` as a statement
        rename_i hr
        subst hr
        refine TT.single (TT.exprCall he (fun rvs st' hrv => ?_) hhalt)
        obtain ⟨ω', Ve, σ', Sr, hω', hk, hB, rfl, hSr', hIr, hgk, hm⟩ := hrv
        rw [hSr'] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h
        · rename_i hr0
          cases h
          refine ⟨by simp [hr0], ⟨ω', hω', hk, ?_⟩, hm⟩
          dsimp only
          rw [hsem ω' Ve σ' hB]
          exact ⟨rfl, rfl, _, rfl, Nat.le_refl _, hI.1, hI.2.1, hI.2.2.1, hIr.2.2.2.1,
            hIr.2.2.2.2.1, hIr.2.2.2.2.2.1, callFlagInv rfl rfl hI.2.2.2.2.2.2.1
              hIr.2.2.2.2.2.2.1 hgk (fun _ _ h _ => by cases h) (fun _ _ => rfl),
            hI.2.2.2.2.2.2.2⟩
        · exact absurd h fail_ne
      · -- `rets := f(args)`
        rename_i hr
        refine TT.single (TT.assignCall he (fun rvs st' hrv => ?_) hhalt)
        obtain ⟨ω', Ve, σ', Sr, hω', hk, hB, rfl, hSr', hIr, hgk, hm⟩ := hrv
        rw [hSr'] at h
        simp only [Bool.false_eq_true, ↓reduceIte, hr] at h
        split at h
        · rename_i hcond
          cases h
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcond
          obtain ⟨⟨hlen, _⟩, hin⟩ := hcond
          refine ⟨by simp [hlen], ⟨ω', hω', hk, ?_⟩, hm⟩
          dsimp only
          rw [hsem ω' Ve σ' hB, setMany_eq]
          simp only [Bool.false_eq_true, ite_false]
          refine ⟨rfl, rfl, _, rfl, Nat.le_refl _, by rw [vsetMany_names, hI.1], hI.2.1, ?_,
            hIr.2.2.2.1, hIr.2.2.2.2.1, hIr.2.2.2.2.2.1,
            callFlagInv rfl rfl hI.2.2.2.2.2.2.1 hIr.2.2.2.2.2.2.1 hgk ?_
              (fun y hy => look_vsetMany_not_mem V rets _ y hy),
            hI.2.2.2.2.2.2.2.frame fun ro hr hm => ⟨hm, look_vsetMany_not_mem V rets _ _
              fun hx => varFree_ne (hfree ro.var (by simp [hx])) hr rfl⟩⟩
          · exact ksetMany_ok (look Sr.K) _ (hfgR Sr Ve σ' st' hIr) rets sig.rets S.K V hI.2.2.1
              (fun x hx => by rw [hI.1]; exact hin x hx)
          · rintro r q rfl hq
            simp only [hq]
            have hrV : r ∈ V.map Prod.fst := by rw [hI.1]; exact hin r (by simp)
            show look (vset V r _) r = _
            exact look_vset_same V r _ hrV
        · exact absurd h fail_ne

end Midfall.Proofs.Lowering
