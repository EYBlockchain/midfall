import Midfall.Proofs.Lowering.Call

/-!
# Midfall.Proofs.Lowering.WithCall: soundness of a helper call inside an expression

## Purpose
The `withCall` case of the soundness theorem: `[let] x := e`, where `e` contains one call `f(args)`,
as in the direct quotient's `e := addmod(e, sum_exprs(COEFF_RUN_0, VEC_0), r)`.

## Main definitions
* `PureRun`: the outcome of a helper body that only declares and assigns variables.

## Main statements
* `pureOk_run`: a body that passes `pureOk` always ends normally, with the variables its meaning
  gives and in a state `Same` as the start.
* `EOk.call`: so a call of such a helper is an expression with exactly one value.
* `sound_withCall`: the case of the main theorem.

## Proof strategy
Yul evaluates arguments right to left, so the parts of `e` to the right of the call are evaluated
before it and the parts to the left after it. A helper that wrote memory could change what the left
parts read. The check excludes this: `pureOk` accepts a body of `let`s and assignments only (and of
`if`s that statically never run). Such a call is then an expression like any other: one value, from
every state `Same` as the start, in a state `Same` as the start (`EOk`). `AExpr.eokAt`, the lemma on
expressions with an expression in the place of a variable, does the rest.

## Assumptions
None; at every world.

## References
SPEC §5.3 (helper calls); `Midfall.Proofs.Lowering.Call` for the call as a statement of its own;
`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-! ### Helper bodies that write nothing -/

/-- **What a run of the body `cs` from the variables `V` gives**: its meaning ends normally, at
    every oracle, in the variables `Vend` and the same store; the variables of `V` are still there,
    under the new ones; and the printed code ends normally with `Vend`, in a state `Same` as the
    start. -/
structure PureRun (C : Ctx) (env : ExecEnv) (cs : List ACode) (V : Vars) (σ : Store)
    (Vend : Vars) : Prop where
  /-- The meaning. -/
  sem : ∀ ω, semL C env ω cs V σ = .next Vend σ
  /-- The names of `V` are the last ones of `Vend`. -/
  names : ∃ new, Vend.map Prod.fst = new ++ V.map Prod.fst

/-- An assignment and a `let` forget what they know of nothing else: the flag rule for a variable
    whose new value is not a flag. -/
theorem FlagInv.forget {S : SState} {σ : Store} {V V' : Vars} {x : String} (hF : FlagInv S σ V)
    (hy : ∀ y, y ≠ x → look V' y = look V y) :
    FlagInv { S with flags := setFlag S x false } σ V' := by
  refine ⟨hF.1, fun hg y hy' => ?_⟩
  simp only [setFlag, Bool.false_eq_true, ite_false, List.mem_filter, decide_eq_true_eq] at hy'
  rw [hy y hy'.2]
  exact hF.2 hg y hy'.1

/-- **A body that passes `pureOk` ends normally and writes nothing.** Reading guide:
    * Statement: from variables `V`, a store `σ` and a machine state `st` that the static state `S`
      describes, the meaning of `cs` is `.next Vend σ` for some `Vend` (`PureRun`), and every run of
      the printed code ends normally with exactly these variables, in a state `Same` as `st`; such a
      run exists.
    * Does not say: which values `Vend` holds. The meaning says that.
    * Used in: `sound_withCall`. -/
theorem pureOk_run {c : ExternalCalls} {g : ExternalGas} (C : Ctx) (env : ExecEnv) (σ : Store)
    (funs : FunEnv (DG c g)) : ∀ (cs : List ACode) (S : SState) (V : Vars),
      pureOk C.L S cs = true → ∀ st, Inv C.L env S σ V st → ∃ Vend, PureRun C env cs V σ Vend ∧
        ∀ st1, Same st st1 → TT funs V st1 (.stmts (emitL cs))
          (fun V' st' o => o = .normal ∧ V' = Vend ∧ Same st st')
  -- Strategy: induction on the list; the invariant is carried along as in `sound_letE`,
  -- `sound_assign`; an `if` is skipped because its condition is statically 0.
  | [], S, V, _, st, _ =>
      ⟨V, ⟨fun _ => rfl, [], rfl⟩, fun st1 hs => TT.nil ⟨rfl, rfl, hs⟩⟩
  | .letE x e :: cs, S, V, h, st, hI => by
      simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨he, hx⟩, hf⟩, hcs⟩ := h
      have hI' : Inv C.L env (S.letS x e) σ ((x, e.eval env V σ) :: V) st := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
        refine ⟨by simp [SState.letS, h1], List.nodup_cons.mpr ⟨hx, h2⟩, ?_, h4, h5, h6, ?_,
          h8.cons hf⟩
        · exact kset_ok h3 (fun w hw => (AExpr.stat_sound h3 env σ e w hw).symm)
            (by simp [look_cons]) (fun y hxy => by simp [look_cons, hxy])
        · exact FlagInv.setVar (env := env) h7 (by simp [look_cons])
            (fun y hxy => by simp [look_cons, Ne.symm hxy])
      obtain ⟨Vend, ⟨hsem, new, hn⟩, hrun⟩ := pureOk_run C env σ funs cs _ _ hcs st hI'
      refine ⟨Vend, ⟨fun ω => ?_, new ++ [x], by simp [hn]⟩, fun st1 hs => ?_⟩
      · simp only [semL, ACode.sem]; exact hsem ω
      · simp only [emitL, ACode.emit]
        refine TT.append (R := fun V1 st' o => o = .normal ∧ V1 = (x, e.eval env V σ) :: V ∧
          Same st st') (TT.single (TT.letE ((hI.same hs).eok funs he)
            fun st' hs' => ⟨rfl, rfl, hs.trans hs'⟩)) ?_ ?_
        · rintro V1 st2 ⟨_, rfl, hs2⟩; exact hrun st2 hs2
        · rintro V1 st2 o ho ⟨h, _⟩; exact absurd h ho
  | .assign x e :: cs, S, V, h, st, hI => by
      simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨he, hx⟩, hf⟩, hcs⟩ := h
      have hI' : Inv C.L env (S.setS x e) σ (vset V x (e.eval env V σ)) st := by
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
        refine ⟨by simp [SState.setS, vset_names, h1], h2, ?_, h4, h5, h6, ?_, h8.set hf⟩
        · exact kset_ok h3 (fun w hw => (AExpr.stat_sound h3 env σ e w hw).symm)
            (look_vset_same V x _ (h1 ▸ hx)) (fun y hxy => look_vset_ne V x y _ hxy)
        · exact FlagInv.setVar (env := env) h7 (look_vset_same V x _ (h1 ▸ hx))
            (fun y hxy => look_vset_ne V x y _ (Ne.symm hxy))
      obtain ⟨Vend, ⟨hsem, new, hn⟩, hrun⟩ := pureOk_run C env σ funs cs _ _ hcs st hI'
      refine ⟨Vend, ⟨fun ω => ?_, new, by rw [hn, vset_names]⟩, fun st1 hs => ?_⟩
      · simp only [semL, ACode.sem]; exact hsem ω
      · simp only [emitL, ACode.emit]
        refine TT.append (R := fun V1 st' o => o = .normal ∧ V1 = vset V x (e.eval env V σ) ∧
          Same st st') (TT.single (TT.assign1 ((hI.same hs).eok funs he)
            fun st' hs' => ⟨rfl, rfl, hs.trans hs'⟩)) ?_ ?_
        · rintro V1 st2 ⟨_, rfl, hs2⟩; exact hrun st2 hs2
        · rintro V1 st2 o ho ⟨h, _⟩; exact absurd h ho
  | .ifNZ ce b :: cs, S, V, h, st, hI => by
      simp only [pureOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨he, h0⟩, hcs⟩ := h
      have hv : ce.eval env V σ = 0 := AExpr.stat_sound hI.2.2.1 env σ ce 0 h0
      obtain ⟨Vend, ⟨hsem, new, hn⟩, hrun⟩ := pureOk_run C env σ funs cs _ _ hcs st hI
      refine ⟨Vend, ⟨fun ω => ?_, new, hn⟩, fun st1 hs => ?_⟩
      · simp only [semL, ACode.sem, hv, ne_eq, not_true_eq_false, ite_false]; exact hsem ω
      · simp only [emitL, ACode.emit]
        refine TT.append (R := fun V1 st' o => o = .normal ∧ V1 = V ∧ Same st st')
          (TT.single (TT.cond ((hI.same hs).eok funs he) (fun hne => absurd hv hne)
            fun _ st' hs' => ⟨rfl, rfl, hs.trans hs'⟩)) ?_ ?_
        · rintro V1 st2 ⟨_, rfl, hs2⟩; exact hrun st2 hs2
        · rintro V1 st2 o ho ⟨h, _⟩; exact absurd h ho
  | .store .. :: _, _, _, h, _, _ | .copyCd .. :: _, _, _, h, _, _
  | .copyM .. :: _, _, _, h, _, _ | .revert0 :: _, _, _, h, _, _ | .block _ :: _, _, _, h, _, _
  | .forN .. :: _, _, _, h, _, _ | .call .. :: _, _, _, h, _, _
  | .withCall .. :: _, _, _, h, _, _ | .leave :: _, _, _, h, _, _
  | .callRevert .. :: _, _, _, h, _, _ | .callFlag .. :: _, _, _, h, _, _
  | .ret .. :: _, _, _, h, _, _ | .switch .. :: _, _, _, h, _, _
  | .codeCopy .. :: _, _, _, h, _, _ | .pop _ :: _, _, _, h, _, _
  | .let0 _ :: _, _, _, h, _, _ => by simp [pureOk] at h

/-- **A call of a helper that writes nothing is an expression with one value.** If the arguments
    have values `vs`, the name resolves to `decl`, and from every state `Same` as the anchor the
    body, run as a block, ends normally in a state `Same` as the anchor and with the result values
    `[v]`, then the call has exactly the value `v`. -/
theorem EOk.call {c : ExternalCalls} {g : ExternalGas} {funs : FunEnv (DG c g)}
    {V : VEnv (DG c g)} {st0 : EvmState} {f : String} {args : List (Expr EVM.Op)} {vs : List U256}
    {decl : FDecl (DG c g)} {cenv : FunEnv (DG c g)} {v : U256}
    (ha : AOk funs V st0 args vs) (hl : lookupFun funs f = some (decl, cenv))
    (hlen : vs.length = decl.params.length)
    (hb : ∀ st1, Same st0 st1 →
      TT cenv (decl.params.zip vs ++ bindZeros (DG c g) decl.rets) st1 (.stmt (.block decl.body))
        (fun Vend st2 o => o = .normal ∧ Same st0 st2 ∧
          decl.rets.map (fun r => (VEnv.get Vend r).getD (DG c g).zero) = [v])) :
    EOk funs V st0 (.call f args) v := by
  intro st hs
  have hER : ERes funs V st (.call f args) (fun rvs st2 => rvs = [v] ∧ Same st0 st2)
      (fun _ => False) := by
    refine ERes.call (fun st1 h1 => ?_) hl hlen fun st1 h1 => (hb st1 (hs.trans h1)).conseq ?_
    · obtain ⟨h2, h3⟩ := ha st1 (hs.trans h1)
      refine ⟨fun r hr => ?_, ?_⟩
      · obtain ⟨st', e, hs'⟩ := h2 r hr
        exact ⟨st', e, hs.symm.trans hs'⟩
      · obtain ⟨st', e, hs'⟩ := h3
        exact ⟨st', e, hs.symm.trans hs'⟩
    · rintro Vend st2 o ⟨rfl, h2, h3⟩; exact ⟨h3, h2⟩
  refine ⟨fun r hr => ?_, ?_⟩
  · have := hER.1 r hr
    cases r with
    | vals vs' st' => obtain ⟨rfl, h⟩ := this; exact ⟨st', rfl, h⟩
    | halt _ => exact this.elim
  · obtain ⟨r, hr, h⟩ := hER.2
    cases r with
    | vals vs' st' => obtain ⟨rfl, h⟩ := h; exact ⟨st', hr, h⟩
    | halt _ => exact h.elim

/-! ### The statement -/

/-- In a block that ends normally with more variables, the variables of the start are what is
    restored: they have the names of the start. -/
theorem restoreV_names {V Vend : Vars} {new : List String}
    (h : Vend.map Prod.fst = new ++ V.map Prod.fst) :
    (restoreV V Vend).map Prod.fst = V.map Prod.fst := by
  have hl : Vend.length = new.length + V.length := by
    simpa using congrArg List.length h
  rw [restoreV, List.map_drop, h, hl, Nat.add_sub_cancel, List.drop_left]

open YulSemantics.SyntaxEq in
/-- **A helper call inside an expression.** Soundness of `[let] x := e[h := f(args)]`, at every
    world. The helper's body is checked by `pureOk`, not by the general check, so no hypothesis on
    `inst` is needed. -/
theorem sound_withCall (W : World) (C : Ctx) (decl : Bool) (x h : String) (e : AExpr) (f : String)
    (args : List AExpr) (inst : List ACode) :
    Sound1 W C (.withCall decl x h e f args inst) := by
  -- Strategy: (1) invert the check; (2) the call has exactly one value `v`, by `pureOk_run` and
  -- `EOk.call`; (3) `e` around it has its value, by `AExpr.eokAt`; (4) the statement by `TT.letE`
  -- or `TT.assign1`.
  intro fs S R lo hi hck _ env funs V σ st ω hω _ hF hI
  refine TT.lift hω ?_
  -- (1)
  simp only [ACode.check] at hck
  split at hck
  · exact absurd hck fail_ne
  rename_i sig hsig
  split at hck
  · exact absurd hck fail_ne
  rename_i hargs
  split at hck
  · exact absurd hck fail_ne
  rename_i har
  split at hck
  · exact absurd hck fail_ne
  rename_i herase
  split at hck
  · exact absurd hck fail_ne
  rename_i hpure
  split at hck
  · exact absurd hck fail_ne
  rename_i hhole
  split at hck
  · exact absurd hck fail_ne
  rename_i hxf
  have hargs' : args.all (AExpr.ok C.L S) = true := by simpa using hargs
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at har
  obtain ⟨⟨⟨hal, hr1⟩, hnd⟩, hfree⟩ := har
  have hbody : emitL inst = sig.body := stmtsBeq_eq _ _ (by simpa using herase)
  have hpure' := by simpa using hpure
  simp only [Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at hhole
  obtain ⟨⟨hhn, hhf⟩, hek⟩ := hhole
  have hxf' : C.L.varFree x = true := by simpa using hxf
  obtain ⟨q, hq⟩ : ∃ q, sig.rets = [q] := by
    match hr : sig.rets, hr1 with
    | [q], _ => exact ⟨q, rfl⟩
  -- (2)
  obtain ⟨cenv, hl, hc⟩ := hF f sig hsig
  let vs := args.map (AExpr.eval env V σ)
  let Vf := fnEnv sig vs
  let Sf := fnStart sig (args.map (AExpr.stat S.K)) S.D S.clean (paramFlags S sig.params args)
  have hvs : vs.length = sig.params.length := by simp [vs, hal]
  have hVfn : Vf.map Prod.fst = sig.params ++ sig.rets := by
    simp only [Vf, fnEnv, List.map_append, List.map_map]
    rw [List.map_fst_zip (by omega)]
    simp [Function.comp_def]
  have hInvf : Inv C.L env Sf σ Vf st := by
    refine ⟨hVfn, hnd, ?_, hI.2.2.2.1, hI.2.2.2.2.1, hI.2.2.2.2.2.1,
      fnStart_flagInv sig args _ S.D hI.2.2.2.2.2.2.1 (hVfn ▸ hnd),
      RomVar.of_not_mem fun ro hr hm => varFree_ne (List.all_eq_true.mp hfree ro.var hm) hr rfl⟩
    refine KOk_of_sub (hVfn ▸ hnd) fun p hp => ?_
    simp only [Sf, fnStart, List.mem_append] at hp
    rcases hp with hp | hp
    · exact List.mem_append_left _ (mem_known_zip _ _
        (fun a v ha => AExpr.stat_sound hI.2.2.1 env σ a v ha) _ _ _ _ hp)
    · exact List.mem_append_right _ hp
  obtain ⟨Vend, ⟨hsem, new, hnew⟩, hrun⟩ :=
    pureOk_run C env σ (hoist (DG W.calls W.gas) (emitL inst) :: cenv) inst Sf Vf hpure' st hInvf
  let v : U256 := (look (restoreV Vf Vend) q).getD 0
  have hcall : EOk funs V st (.call f (args.map AExpr.toYul)) v := by
    refine EOk.call (hI.aok funs hargs') hl hvs fun st1 hs => ?_
    rw [fnEnv_eq]
    show TT cenv Vf st1 (.stmt (.block sig.body)) _
    rw [← hbody]
    refine TT.block ((hrun st1 hs).conseq ?_)
    rintro V' st' o ⟨rfl, rfl, hs'⟩
    refine ⟨rfl, hs', ?_⟩
    show sig.rets.map _ = [v]
    rw [hq]
    rfl
  -- (3)
  have hKh : KOk S.K ((h, v) :: V) := by
    intro y w hy
    have hyV := hI.2.2.1 y w hy
    have hne : h ≠ y := by
      rintro rfl
      exact hhn (hI.1 ▸ List.mem_map.mpr ⟨_, look_mem hyV, rfl⟩)
    rw [look_cons]; simp only [hne, ite_false]; exact hyV
  have heok : EOk funs V st (e.toYulAt h (.call f (args.map AExpr.toYul)))
      (e.eval env ((h, v) :: V) σ) := by
    have := AExpr.eokAt C.L funs { S with ns := h :: S.ns } h (.call f (args.map AExpr.toYul)) V
      ((h, v) :: V) σ st (fun y hy => ?_) hKh hI.2.2.2.1 e hek
    · rwa [hI.2.2.2.2.2.1] at this
    · by_cases hyh : y = h
      · subst hyh; simpa [look_cons] using hcall
      · have hyS : y ∈ S.ns := (List.mem_cons.mp hy).resolve_left hyh
        obtain ⟨w, hw⟩ := hI.bound y hyS
        rw [ite_eq_right hyh, look_cons]
        simp only [Ne.symm hyh, ite_false, hw, Option.getD_some]
        exact EOk.var funs st hw
  -- (4)
  have hmean : (ACode.withCall decl x h e f args inst).sem C env ω V σ =
      .next (if decl then (x, e.eval env ((h, v) :: V) σ) :: V
        else vset V x (e.eval env ((h, v) :: V) σ)) σ := by
    simp only [ACode.sem, hsig]
    have h1 := hsem ω
    simp only [Vf, vs] at h1
    rw [h1]
    simp only [blockRes, hq, List.headD_cons]
    rfl
  cases decl with
  | true =>
      simp only [↓reduceIte] at hck
      split at hck
      · rename_i hx
        cases hck
        simp only [ACode.emit, ite_true]
        refine TT.single (TT.letE heok fun st' hs => ⟨?_, MemKeep.of_same hs⟩)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.same hs
        rw [hmean]
        simp only [ite_true]
        refine ⟨rfl, rfl, _, rfl, by simp, by simp [h1], List.nodup_cons.mpr ⟨hx, h2⟩, ?_, h4, h5,
          h6, ?_, h8.cons hxf'⟩
        · exact kset_ok (o := none) h3 (fun w hw => nomatch hw)
            (v := e.eval env ((h, v) :: V) σ) (by simp [look_cons])
            (fun y hxy => by simp [look_cons, hxy])
        · exact FlagInv.forget h7 (fun y hxy => by simp [look_cons, Ne.symm hxy])
      · exact absurd hck fail_ne
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hck
      split at hck
      · rename_i hx
        cases hck
        simp only [ACode.emit, Bool.false_eq_true, ite_false]
        refine TT.single (TT.assign1 heok fun st' hs => ⟨?_, MemKeep.of_same hs⟩)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI.same hs
        rw [hmean]
        simp only [Bool.false_eq_true, ite_false]
        refine ⟨rfl, rfl, _, rfl, Nat.le_refl _, by simp [vset_names, h1], h2, ?_, h4, h5, h6, ?_,
          h8.set hxf'⟩
        · exact kset_ok (o := none) h3 (fun w hw => nomatch hw)
            (look_vset_same V x _ (h1 ▸ hx)) (fun y hxy => look_vset_ne V x y _ hxy)
        · exact FlagInv.forget h7 (fun y hxy => look_vset_ne V x y _ (Ne.symm hxy))
      · exact absurd hck fail_ne

end Midfall.Proofs.Lowering
