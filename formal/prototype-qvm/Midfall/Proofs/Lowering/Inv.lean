import Midfall.Ir.Check
import Midfall.Proofs.Yul.World
import Midfall.Proofs.Yul.Expr

/-!
# Midfall.Proofs.Lowering.Inv: the invariant, the post-condition, and the static-state lemmas

## Purpose
What the soundness theorem says, and the lemmas about static states its cases share: the invariant
`Inv` that ties a point of a run to the check's static state and the meaning's variables and store;
the post-condition `Post` the meaning's result dictates; the hypotheses on the function environment
(`FunsOk`) and on hand-proved blocks (`OpaqueOk`); how `Inv` survives leaving a scope, joining two
paths and the flag operations of the check; and the locality of the meaning in the oracle (only the
sites a statement owns matter).

## Main definitions
* `FlagInv S σ V`: on a clean path the ghost is 0; if the ghost is not 0, every flag is 0.
* `Inv L env S σ V st`: the names of `V` are `S.ns` (no duplicates), the known values are true,
  memory holds `σ` on `S.D`, not halted, call environment `env`, and `FlagInv`.
* `Post`, `PostW`: the post-condition the meaning's result and the check's result dictate, at one
  oracle and at a world.
* `MemKeep L m m'`: `m'` agrees with `m` outside the layout's footprint (the frame).
* `FsOk`, `FunsOk`, `OpaqueOk`, `Sound1`, `SoundL`: the shape of the soundness theorem.
* `AgreeOn`: two oracles agree on an interval of sites.

## Main statements
* `MemKeep.refl`, `MemKeep.trans`, `MemKeep.of_same`, `MemKeep.of_words`: the frame's algebra.
* `Inv.same`, `Inv.eok`, `Inv.aok`: the invariant ignores `activeWords`; checked expressions
  evaluate to their meaning. `Inv.look`: a statically known value is the variable's value.
* `Inv.exit`, `exitTo_inv`, `restore_drop`: leaving a scope.
* `joinS_left/right`, `joinO_left/right`: joining paths.
* `hoist_emitL`, `FunsOk.cons_nil`, `FunsOk.cenv`: the function environment.
* `isFlagE_zero`, `FlagInv.setVar`, `Inv.enterIf`, `Inv.skipIf`: the flag discipline.
* `ghost_noFlag`: code without flag calls and hand-proved blocks leaves the ghost unchanged.
* `sites_local`: the meaning of a statement depends on the oracle only at its own sites.

## Proof strategy
List and lookup lemmas; induction on the code for `ghost_noFlag` and `sites_local`. No machine
reasoning.

## Assumptions
None.

## References
SPEC §5.6 (the invariant), §3.3 (flags). Transcribed from prototype round 4a,
`Proto/Code/Basic.lean`, `Proto/Code/Flags.lean`, `Proto/Code/Local.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-! ### The invariant and the post-condition -/

/-- **The flag invariant** (the reading of `clean`/`flags`, Lemma B of the design): on a clean path
    the failure ghost is 0; if the ghost is not 0 (some call has failed), every flag is 0. It is
    about the meaning's variables and store only. -/
def FlagInv (S : SState) (σ : Store) (V : Vars) : Prop :=
  (S.clean = true → σ ghost = 0) ∧ (σ ghost ≠ 0 → ∀ x ∈ S.flags, (look V x).getD 0 = 0)

/-- **The key's variable holds the key's address** (SPEC §7.1, M2): when the read-only region's
    address variable is in scope, its value is an address whose code is one byte (the `INVALID`
    guard) followed by the payload. Vacuous out of its scope (helper bodies) and without a
    read-only region. The check never declares or assigns the variable (`Layout.varFree`), so the
    value is the one bound outside the block (`loadimmutable`), and `Linked`
    (`Midfall.Spec.Shell`) gives this clause for the deployed key. -/
def RomVar (L : Layout) (env : ExecEnv) (ns : List String) (V : Vars) : Prop :=
  ∀ ro, L.rom = some ro → ro.var ∈ ns →
    ∃ a, look V ro.var = some a ∧ (env.extCodeOf a).drop 1 = ro.bytes

/-- **Representation invariant at static state `S`.** -/
def Inv (L : Layout) (env : ExecEnv) (S : SState) (σ : Store) (V : Vars) (st : EvmState) : Prop :=
  V.map Prod.fst = S.ns ∧ S.ns.Nodup ∧ KOk S.K V ∧ DInv L S.D σ st.memory ∧ st.halted = none ∧
    st.env = env ∧ FlagInv S σ V ∧ RomVar L env S.ns V


/-- **Post-condition** decided by the meaning `r` and the check's result `R`:
    * `next V σ`: normal end with variables `V`, at a static state `S'` that the check computed
      (whose scope is no smaller than `n0`), with the invariant;
    * `leave V σ`: `leave` with variables `V`; the check's leave state `S'` is the function scope
      `fs`, and the invariant holds of the innermost `|S'.ns|` bindings of `V` (the function's own
      variables, which is what the caller reads back);
    * `reject`: halted with revert and empty data;
    * `returned w σ`: halted, returning the 32 bytes of `w`; the failure ghost of `σ` is 0 (the
      check only accepts `return` on a clean path). -/
def Post (L : Layout) (env : ExecEnv) (fs : Option (List String)) (n0 : Nat) (r : Res) (R : CRes)
    (V' : Vars) (st' : EvmState) (o : Outcome) : Prop :=
  match r with
  | .next V σ => o = .normal ∧ V' = V ∧ ∃ S',
      R.nx = some S' ∧ n0 ≤ S'.ns.length ∧ Inv L env S' σ V st'
  | .leave V σ => o = .leave ∧ V' = V ∧ ∃ S', R.lv = some S' ∧ fs = some S'.ns ∧
      S'.ns.length ≤ V.length ∧ Inv L env S' σ (V.drop (V.length - S'.ns.length)) st'
  | .reject => o = .halt ∧ Rejected st'
  | .returned w σ => o = .halt ∧ st'.halted = some (.ret, Bytes.wordBytes w) ∧ σ ghost = 0

/-- The function scope (if any) is no larger than the current scope. -/
def FsOk (fs : Option (List String)) (S : SState) : Prop :=
  ∀ fns, fs = some fns → fns.length ≤ S.ns.length

/-- **The post-condition at a world**: the run ends as `Post` says for the meaning at SOME
    admissible oracle `ω'` that agrees with the incoming oracle `ω` outside the sites `[lo, hi)` of
    the code. In the ordinary world the only admissible oracle is `Oracle.ordinary P`, so this is
    `Post` of the meaning at that oracle. -/
def PostW (W : World) (L : Layout) (env : ExecEnv) (fs : Option (List String)) (n0 : Nat)
    (m : Oracle → Res) (R : CRes) (lo hi : Nat) (ω : Oracle) (V' : Vars) (st' : EvmState)
    (o : Outcome) : Prop :=
  ∃ ω', W.Adm ω' ∧ Keep lo hi ω ω' ∧ Post L env fs n0 (m ω') R V' st' o

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- The emitted declaration of a helper. -/
def FnSig.decl (sig : FnSig) : FDecl (DG c g) := ⟨sig.params, sig.rets, sig.body⟩

/-- **The function environment holds the helpers**: each resolves to its printed declaration, in a
    definition-site environment that resolves every name as `funs` does. -/
def FunsOk (F : Fns) (funs : FunEnv (DG c g)) : Prop :=
  ∀ f sig, F.lookup f = some sig →
    ∃ cenv, lookupFun funs f = some (FnSig.decl sig, cenv) ∧ ∀ h,
        lookupFun cenv h = lookupFun funs h

/-- An empty scope pushed by a block or loop changes no lookup. -/
theorem FunsOk.cons_nil {F : Fns} {funs : FunEnv (DG c g)} (h : FunsOk F funs) :
    FunsOk F ([] :: funs) := h

/-- The definition-site environment of a helper holds the helpers too. -/
theorem FunsOk.cenv {F : Fns} {funs cenv : FunEnv (DG c g)} (h : FunsOk F funs)
    (hc : ∀ x, lookupFun cenv x = lookupFun funs x) : FunsOk F cenv := by
  intro f sig hf
  obtain ⟨cenv', h1, h2⟩ := h f sig hf
  exact ⟨cenv', by rw [hc]; exact h1, fun x => by rw [h2, hc]⟩

end

/-- **Memory outside the footprint is kept**: `m'` agrees with `m` at every byte outside the
    layout's footprint (`Layout.InFootprint`). The frame of the soundness theorem: a run of checked
    code ends with this relation between the memory it started with and the memory it ends with,
    whichever way it ends (SPEC §12.1: "memory outside the layout's slots is unchanged"). -/
def MemKeep (L : Layout) (m m' : Nat → UInt8) : Prop := ∀ a, ¬ L.InFootprint a → m' a = m a

/-- `MemKeep` is reflexive. -/
theorem MemKeep.refl (L : Layout) (m : Nat → UInt8) : MemKeep L m m := fun _ _ => rfl

/-- `MemKeep` is transitive (two consecutive pieces of code). -/
theorem MemKeep.trans {L : Layout} {m1 m2 m3 : Nat → UInt8} (h1 : MemKeep L m1 m2)
    (h2 : MemKeep L m2 m3) : MemKeep L m1 m3 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- Two states `Same` as each other have the same memory. -/
theorem MemKeep.of_same {L : Layout} {st st' : EvmState} (hs : Same st st') :
    MemKeep L st.memory st'.memory := fun a _ => congrFun hs.1 a

/-- A change of memory only inside the valid words `i … i+w-1` of region `r` keeps memory outside
    the footprint. Used by every statement that writes memory. -/
theorem MemKeep.of_words {L : Layout} {m m' : Nat → UInt8} {r : RegionName} {i w : Nat}
    (hw : i + w ≤ (L.region r).words)
    (h : ∀ a, ¬ (L.addr r i ≤ a ∧ a < L.addr r i + 32 * w) → m' a = m a) : MemKeep L m m' := by
  refine fun a ha => h a fun hin => ha ⟨r, ?_, ?_⟩
  · simp only [Layout.addr] at hin; omega
  · simp only [Layout.addr] at hin; omega

/-- **Contract of the hand-proved blocks** (call-free, so stated at one meaning): from any state
    satisfying the invariant at a static state meeting the entry's precondition, every run of its
    code in the world `W` ends as its meaning says, at the entry's post state, with memory outside
    the footprint as it was (`MemKeep`), and such a run exists. -/
def OpaqueOk (W : World) (L : Layout) (OT : OTable) : Prop :=
  ∀ id e, OT id = some e → ∀ (funs : FunEnv (DG W.calls W.gas)) env fs S σ V st, e.pre S = true →
    Inv L env S σ V st →
    TT funs V st (.stmts e.code) (fun V' st' o =>
      Post L env fs S.ns.length (e.sem env V σ) ⟨some (e.post S), none⟩ V' st' o ∧
        MemKeep L st.memory st'.memory)

/-- `x` free of the key's variable differs from it. -/
theorem varFree_ne {L : Layout} {x : String} (hx : L.varFree x = true) {ro : Rom}
    (hr : L.rom = some ro) : x ≠ ro.var := by
  simpa [Layout.varFree, hr] using hx

/-- Out of the key variable's scope the clause holds. -/
theorem RomVar.of_not_mem {L : Layout} {env : ExecEnv} {ns : List String} {V : Vars}
    (h : ∀ ro, L.rom = some ro → ro.var ∉ ns) : RomVar L env ns V :=
  fun ro hr hm => absurd hm (h ro hr)

/-- Declaring a name other than the key's variable keeps the clause. -/
theorem RomVar.cons {L : Layout} {env : ExecEnv} {ns : List String} {V : Vars} {x : String}
    {v : U256} (h : RomVar L env ns V) (hx : L.varFree x = true) :
    RomVar L env (x :: ns) ((x, v) :: V) := by
  intro ro hr hm
  have hne : x ≠ ro.var := varFree_ne hx hr
  have hm' : ro.var ∈ ns := by
    rcases List.mem_cons.mp hm with e | e
    · exact absurd e.symm hne
    · exact e
  obtain ⟨a, ha, hc⟩ := h ro hr hm'
  exact ⟨a, by simp [look_cons, hne, ha], hc⟩

/-- A list of declarations of names other than the key's variable keeps the clause. -/
theorem RomVar.append {L : Layout} {env : ExecEnv} {ns : List String} {V : Vars}
    (h : RomVar L env ns V) (W : Vars) (hx : (W.map Prod.fst).all L.varFree = true) :
    RomVar L env (W.map Prod.fst ++ ns) (W ++ V) := by
  induction W with
  | nil => simpa using h
  | cons p W ih =>
      simp only [List.map_cons, List.all_cons, Bool.and_eq_true] at hx
      exact RomVar.cons (ih hx.2) hx.1

/-- **Frame of the clause**: a new scope and variables in which the key's variable, when in scope,
    was in scope before and still looks up to the same value. -/
theorem RomVar.frame {L : Layout} {env : ExecEnv} {ns ns' : List String} {V V' : Vars}
    (h : RomVar L env ns V)
    (hf : ∀ ro, L.rom = some ro → ro.var ∈ ns' → ro.var ∈ ns ∧ look V' ro.var = look V ro.var) :
    RomVar L env ns' V' := by
  intro ro hr hm
  obtain ⟨h1, h2⟩ := hf ro hr hm
  rw [h2]; exact h ro hr h1

/-- Assigning a name other than the key's variable keeps the clause. -/
theorem RomVar.set {L : Layout} {env : ExecEnv} {ns : List String} {V : Vars} {x : String}
    {v : U256} (h : RomVar L env ns V) (hx : L.varFree x = true) :
    RomVar L env ns (vset V x v) :=
  h.frame fun _ hr hm => ⟨hm, look_vset_ne V x _ v (varFree_ne hx hr)⟩

/-- **Soundness of one statement** at the world `W` (the shape of the main theorem): if the check
    accepts `x` and its sites are `[lo, hi)`, then from every state the invariant describes and
    every admissible oracle `ω`, every run of the erasure ends as the meaning says at some
    admissible oracle that agrees with `ω` outside `[lo, hi)`, with memory outside the layout's
    footprint as it was at the start (`MemKeep`), and such a run exists. -/
def Sound1 (W : World) (C : Ctx) (x : ACode) : Prop :=
  ∀ fs S R lo hi, x.check C fs S = .ok R → x.sites lo = some hi →
    ∀ env (funs : FunEnv (DG W.calls W.gas)) V σ st ω, W.Adm ω →
    FsOk fs S → FunsOk C.F funs → Inv C.L env S σ V st →
    TT funs V st (.stmts (x.emit C.OT)) (fun V' st' o =>
      PostW W C.L env fs S.ns.length (fun ω' => x.sem C env ω' V σ) R lo hi ω V' st' o ∧
        MemKeep C.L st.memory st'.memory)

/-- Soundness of a list. -/
def SoundL (W : World) (C : Ctx) (cs : List ACode) : Prop :=
  ∀ fs S k R lo hi, checkL C fs S k cs = .ok R → sitesL cs lo = some hi →
    ∀ env (funs : FunEnv (DG W.calls W.gas)) V σ st ω, W.Adm ω →
    FsOk fs S → FunsOk C.F funs → Inv C.L env S σ V st →
    TT funs V st (.stmts (emitL C.OT cs)) (fun V' st' o =>
      PostW W C.L env fs S.ns.length (fun ω' => semL C env ω' cs V σ) R lo hi ω V' st' o ∧
        MemKeep C.L st.memory st'.memory)

/-- **A call-free result lifts to the world**: a triple whose post-condition is `Post` of the
    meaning at the incoming oracle (and a frame `K`) gives the world post-condition (the oracle is
    unchanged). -/
theorem TT.lift {W : World} {funs : FunEnv (DG W.calls W.gas)} {V : Vars} {st : EvmState}
    {k : YulSemantics.Code EVM.Op} {L : Layout} {env : ExecEnv} {fs : Option (List String)}
    {n0 : Nat} {m : Oracle → Res} {R : CRes} {lo hi : Nat} {ω : Oracle}
    {K : EvmState → Prop} (hω : W.Adm ω)
    (h : TT funs V st k (fun V' st' o => Post L env fs n0 (m ω) R V' st' o ∧ K st')) :
    TT funs V st k (fun V' st' o => PostW W L env fs n0 m R lo hi ω V' st' o ∧ K st') :=
  h.conseq fun _ _ _ hq => ⟨⟨ω, hω, Keep.refl _ _ _, hq.1⟩, hq.2⟩

/-! ### Basic facts -/

/-- The invariant ignores `activeWords`. -/
theorem Inv.same {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars}
    {st st' : EvmState} (h : Inv L env S σ V st) (hs : Same st st') : Inv L env S σ V st' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, ?_, by rw [hs.2.2]; exact h5, by rw [hs.2.1]; exact h6, h7, h8⟩
  rw [hs.1]; exact h4

/-- Names in scope are bound. -/
theorem Inv.bound {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    (h : Inv L env S σ V st) : ∀ x ∈ S.ns, ∃ v, look V x = some v :=
  fun x hx => look_some_of_mem V x (h.1 ▸ hx)

/-- A checked expression evaluates to its meaning. -/
theorem Inv.eok {c : ExternalCalls} {g : ExternalGas} {L : Layout} {env : ExecEnv} {S : SState}
    {σ : Store} {V : Vars} {st : EvmState} (funs : FunEnv (DG c g)) (h : Inv L env S σ V st)
    {e : AExpr} (he : e.ok L S = true) : EOk funs V st e.toYul (e.eval env V σ) := by
  have := AExpr.eok L funs S V σ st h.bound h.2.2.1 h.2.2.2.1 e he
  rwa [h.2.2.2.2.2.1] at this

/-- A list of checked expressions evaluates to their meanings. -/
theorem Inv.aok {c : ExternalCalls} {g : ExternalGas} {L : Layout} {env : ExecEnv} {S : SState}
    {σ : Store} {V : Vars} {st : EvmState} (funs : FunEnv (DG c g)) (h : Inv L env S σ V st)
    {es : List AExpr} (he : es.all (AExpr.ok L S) = true) :
    AOk funs V st (es.map AExpr.toYul) (es.map (AExpr.eval env V σ)) := by
  have := AExpr.aok L funs S V σ st h.bound h.2.2.1 h.2.2.2.1 es he
  rwa [h.2.2.2.2.2.1] at this

/-- `fail` never succeeds. -/
theorem fail_ne {α : Type} {m : String} {a : α} : (fail m : Except CErr α) ≠ .ok a := by
  simp [fail]

/-- `atE` keeps successes. -/
theorem atE_ok {α : Type} {k : Nat} {x : Except CErr α} {a : α} (h : atE k x = .ok a) : x = .ok
    a := by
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

/-- **Leaving to a sub-scope.** If the invariant holds at `S` and `ns` is the innermost-last suffix
    of `S.ns`, it holds at `S` restricted to `ns` for the corresponding suffix of `V`. -/
theorem Inv.exit {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    {ns : List String} (h : Inv L env S σ V st) (hs : S.ns.drop (S.ns.length - ns.length) = ns) :
    Inv L env ⟨ns, S.K.filter (fun p => decide (p.1 ∈ ns)), S.D, S.clean,
      S.flags.filter (fun y => decide (y ∈ ns))⟩ σ (V.drop (V.length - ns.length)) st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hlen : V.length = S.ns.length := by rw [← h1, List.length_map]
  have hnames : (V.drop (V.length - ns.length)).map Prod.fst = ns := by
    rw [List.map_drop, h1, hlen, hs]
  refine ⟨hnames, ?_, ?_, h4, h5, h6, ⟨h7.1, fun hg x hx => ?_⟩,
    h8.frame fun _ _ hm => ⟨by rw [← hs] at hm; exact List.mem_of_mem_drop hm,
      look_drop_of_mem (h1 ▸ h2) (by rw [hnames]; exact hm)⟩⟩
  · rw [← hs]; exact h2.sublist (List.drop_sublist _ _)
  · intro x v hx
    rw [look_filter_names] at hx
    split at hx
    · rename_i hxn
      rw [look_drop_of_mem (h1 ▸ h2) (by rw [hnames]; exact hxn)]
      exact h3 x v hx
    · cases hx
  · simp only [List.mem_filter, decide_eq_true_eq] at hx
    rw [look_drop_of_mem (h1 ▸ h2) (by rw [hnames]; exact hx.2)]
    exact h7.2 hg x hx.1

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
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨rfl, h1, h2, fun x v hx => h3 x v (look_kjoin hx).1, h4.join_left, h5, h6,
      ⟨fun hc => h7.1 (by simp at hc; exact hc.1), fun hg x hx => ?_⟩, h8⟩
    have hnc : S1.clean = false := by
      cases hc : S1.clean
      · rfl
      · exact absurd (h7.1 hc) hg
    simp only [fjoin, hnc, Bool.false_eq_true, ite_false] at hx
    split at hx
    · exact h7.2 hg x (by simpa using hx)
    · exact h7.2 hg x (List.mem_filter.mp hx).1
  · exact absurd hj fail_ne

/-- The invariant at the right state implies it at the join. -/
theorem joinS_right {L : Layout} {env : ExecEnv} {S1 S2 S : SState} {σ : Store} {V : Vars}
    {st : EvmState} (hj : joinS L S1 S2 = .ok S) (h : Inv L env S2 σ V st) :
    S.ns = S2.ns ∧ Inv L env S σ V st := by
  simp only [joinS] at hj
  split at hj
  · rename_i heq
    cases hj
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    refine ⟨heq, heq ▸ h1, heq ▸ h2, fun x v hx => h3 x v (look_kjoin hx).2, h4.join_right, h5, h6,
      ⟨fun hc => h7.1 (by simp at hc; exact hc.2), fun hg x hx => ?_⟩, heq ▸ h8⟩
    have hnc : S2.clean = false := by
      cases hc : S2.clean
      · rfl
      · exact absurd (h7.1 hc) hg
    simp only [fjoin, hnc, Bool.false_eq_true, ite_false] at hx
    split at hx
    · exact h7.2 hg x hx
    · exact h7.2 hg x (by simpa using (List.mem_filter.mp hx).2)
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
        | callRevert _ _ => simp [ACode.emit] at hs; rcases hs with rfl | rfl <;> rfl
        | callFlag _ _ _ => simp [ACode.emit] at hs; rcases hs with rfl | rfl <;> rfl
        | _ => simp [ACode.emit, revertYul] at hs <;> (subst hs; rfl)
      · exact ih s hs

/-- A list of non-definitions hoists nothing. -/
theorem hoist_nil_of {c : ExternalCalls} {g : ExternalGas} : ∀ ss : List (Stmt EVM.Op), (∀ s ∈ ss,
    notFunDef s = true) →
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

/-- **The rule for `if c`, entering the body**: when `c ≠ 0`, the body may start clean if `c` is a
    flag expression. -/
theorem FlagInv.enterIf {S : SState} {σ : Store} {V : Vars} {c : AExpr} {env : ExecEnv}
    (hF : FlagInv S σ V) (hc : c.eval env V σ ≠ 0) : FlagInv (bodyS S c) σ V := by
  simp only [bodyS]
  split
  · rename_i hfl
    refine ⟨fun _ => ?_, hF.2⟩
    exact Classical.byContradiction fun hg => hc (isFlagE_zero hF hg env c hfl)
  · exact hF

/-- **The rule for `if c`, skipping the body**: when `c = 0`, the path is clean if `c` is `iszero`
    of a flag expression. -/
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
    {c : AExpr} (h : Inv L env S σ V st) (hc : c.eval env V σ ≠ 0) : Inv L env (bodyS S c) σ V
        st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hF := h7.enterIf hc
  simp only [bodyS] at hF ⊢
  split
  · exact ⟨h1, h2, h3, h4, h5, h6, by simpa [*] using hF, h8⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The invariant at `S` gives it at `skipS S c` when `c = 0`. -/
theorem Inv.skipIf {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars} {st : EvmState}
    {c : AExpr} (h : Inv L env S σ V st) (hc : c.eval env V σ = 0) : Inv L env (skipS S c) σ V
        st := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hF := h7.skipIf hc
  simp only [skipS] at hF ⊢
  split
  · exact ⟨h1, h2, h3, h4, h5, h6, by simpa [*] using hF, h8⟩
  · exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The flag invariant ignores memory: it only reads `clean`, the flags, the ghost and `V`. -/
theorem FlagInv.ghost_eq {S S' : SState} {σ σ' : Store} {V : Vars} (h : FlagInv S σ V)
    (hc : S'.clean = S.clean) (hf : S'.flags = S.flags) (hg : σ' ghost = σ ghost) :
    FlagInv S' σ' V :=
  ⟨fun h1 => by rw [hg]; exact h.1 (hc ▸ h1), fun h2 x hx => h.2 (hg ▸ h2) x (hf ▸ hx)⟩

/-- Not clean with no flags: the flag invariant holds of every store and variables. -/
theorem FlagInv.none (S : SState) (σ : Store) (V : Vars) (hc : S.clean = false) (hf : S.flags = [])
    :
    FlagInv S σ V :=
  ⟨fun h => absurd (hc ▸ h) (by decide), fun _ x hx => absurd (hf ▸ hx) (List.not_mem_nil)⟩




/-- The two oracles agree at every site of `[lo, hi)`. -/
def AgreeOn (lo hi : Nat) (ω ω' : Oracle) : Prop := ∀ s, lo ≤ s → s < hi → ω s = ω' s

/-- Agreement on an interval gives agreement on a sub-interval. -/
theorem AgreeOn.sub {lo hi lo' hi' : Nat} {ω ω' : Oracle} (h : AgreeOn lo hi ω ω') (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : AgreeOn lo' hi' ω ω' := fun s a b => h s (by omega) (by omega)

/-- **The loop's iterations.** If the site pass of each body and post block is increasing and their
    meanings agree on their intervals, the same holds for the iterations. -/
theorem loop_local {ω ω' : Oracle} (fb fp : Nat → Nat → Option Nat)
    (bR bR' pR pR' : Nat → Vars → Store → Res)
    (hb : ∀ i n m, fb i n = some m → n ≤ m ∧ (AgreeOn n m ω ω' → ∀ V σ, bR i V σ = bR' i V σ))
    (hp : ∀ i n m, fp i n = some m → n ≤ m ∧ (AgreeOn n m ω ω' → ∀ V σ, pR i V σ = pR' i V σ)) :
    ∀ k i n m, loopSites fb fp k i n = some m → n ≤ m ∧ (AgreeOn n m ω ω' → ∀ V σ,
      forIter (iterStep bR pR) k i V σ = forIter (iterStep bR' pR') k i V σ) := by
  -- Strategy: induction on the number of iterations; one iteration is the body then the post
  -- block, each on its own sub-interval.
  intro k
  induction k with
  | zero => intro i n m h; cases h; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | succ k ih =>
      intro i n m h
      simp only [loopSites] at h
      split at h
      · cases h
      rename_i m1 h1
      split at h
      · cases h
      rename_i m2 h2
      obtain ⟨l1, e1⟩ := hb i n m1 h1
      obtain ⟨l2, e2⟩ := hp i m1 m2 h2
      obtain ⟨l3, e3⟩ := ih (i + 1) m2 m h
      refine ⟨by omega, fun hag V σ => ?_⟩
      simp only [forIter, iterStep]
      rw [e1 (hag.sub (Nat.le_refl _) (by omega))]
      cases bR' i V σ with
      | next Vb σb =>
          simp only
          rw [e2 (hag.sub l1 (by omega))]
          cases pR' i Vb σb with
          | next Vp σp => exact e3 (hag.sub (by omega) (Nat.le_refl _)) _ _
          | _ => rfl
      | _ => rfl

/-- The arm a switch selects is a case or the default. -/
theorem selSw_le (n : Nat) (key : Nat → Nat) (v : U256) : selSw n key v ≤ n := by
  unfold selSw
  cases h : (List.range n).find? (fun j => decide (BitVec.ofNat 256 (key j) = v)) with
  | none => exact Nat.le_refl _
  | some j =>
      have := List.mem_range.mp (List.mem_of_find?_eq_some h)
      simp only [Option.getD_some]; omega

/-- **The arms of a switch, in the site pass** (a loop pass with an empty post block): each arm
    `j` of the `k` from `i` has its own sub-interval of sites. -/
theorem loopSites_arm (fb : Nat → Nat → Option Nat) (hb : ∀ j a b, fb j a = some b → a ≤ b) :
    ∀ k i n m, loopSites fb (fun _ n => some n) k i n = some m →
      n ≤ m ∧ ∀ j, i ≤ j → j < i + k → ∃ a b, n ≤ a ∧ b ≤ m ∧ fb j a = some b := by
  intro k
  induction k with
  | zero => intro i n m h; cases h; exact ⟨Nat.le_refl _, fun j h1 h2 => by omega⟩
  | succ k ih =>
      intro i n m h
      simp only [loopSites] at h
      split at h
      · cases h
      rename_i m1 h1
      obtain ⟨l2, e2⟩ := ih (i + 1) m1 m h
      refine ⟨Nat.le_trans (hb i n m1 h1) l2, fun j hj1 hj2 => ?_⟩
      by_cases hj : j = i
      · subst hj; exact ⟨n, m1, Nat.le_refl _, l2, h1⟩
      · obtain ⟨a, b, ha, hb', he⟩ := e2 j (by omega) (by omega)
        exact ⟨a, b, Nat.le_trans (hb i n m1 h1) ha, hb', he⟩

mutual
/-- **Locality of one statement.** If the site pass takes `x` from counter `lo` to `hi`, then
    `lo ≤ hi`, and the meaning of `x` at two oracles agreeing on `[lo, hi)` is the same, for every
    context, call environment, variables and store.
    * No hypothesis on the check: the site pass visits dead code too.
    * Used in: sequencing and loops of the soundness theorem, and `Midfall.Proofs.Coverage.Mono`. -/
theorem sites_local (C : Ctx) : (x : ACode) → ∀ lo hi, x.sites lo = some hi →
    lo ≤ hi ∧ ∀ ω ω', AgreeOn lo hi ω ω' → ∀ env V σ, x.sem C env ω V σ = x.sem C env ω' V σ
  | .callRevert s io, lo, hi, h => by
      simp only [ACode.sites] at h
      split at h
      · cases h; rename_i hs; subst hs
        refine ⟨by omega, fun ω ω' hag env V σ => ?_⟩
        simp only [ACode.sem, hag s (Nat.le_refl _) (by omega)]
      · cases h
  | .callFlag s x io, lo, hi, h => by
      simp only [ACode.sites] at h
      split at h
      · cases h; rename_i hs; subst hs
        refine ⟨by omega, fun ω ω' hag env V σ => ?_⟩
        simp only [ACode.sem, hag s (Nat.le_refl _) (by omega)]
      · cases h
  | .block b, lo, hi, h => by
      obtain ⟨hl, he⟩ := sitesL_local C b lo hi h
      exact ⟨hl, fun ω ω' hag env V σ => by simp only [ACode.sem, he ω ω' hag env V σ]⟩
  | .ifNZ c b, lo, hi, h => by
      obtain ⟨hl, he⟩ := sitesL_local C b lo hi h
      exact ⟨hl, fun ω ω' hag env V σ => by simp only [ACode.sem, he ω ω' hag env V σ]⟩
  | .forN k init c post body, lo, hi, h => by
      simp only [ACode.sites] at h
      split at h
      · cases h
      rename_i m hm
      obtain ⟨l1, e1⟩ := sitesL_local C init lo m hm
      refine ⟨?_, fun ω ω' hag env V σ => ?_⟩
      · exact Nat.le_trans l1 (loop_local (ω := fun _ => fun _ _ => none) (ω' := fun _ => fun _
          _ => none) _ _
          (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ =>
              .reject)
          (fun i n m' h' => ⟨(sitesL_local C (body i) n m' h').1, fun _ _ _ => rfl⟩)
          (fun i n m' h' => ⟨(sitesL_local C (post i) n m' h').1, fun _ _ _ => rfl⟩) k 0 m hi h).1
      · have hL := loop_local (ω := ω) (ω' := ω') _ _
          (fun i W τ => blockRes W (semL C env ω (body i) W τ))
          (fun i W τ => blockRes W (semL C env ω' (body i) W τ))
          (fun i W τ => blockRes W (semL C env ω (post i) W τ))
          (fun i W τ => blockRes W (semL C env ω' (post i) W τ))
          (fun i n m' h' => ⟨(sitesL_local C (body i) n m' h').1, fun hag' W τ => by
            simp only [(sitesL_local C (body i) n m' h').2 ω ω' hag' env W τ]⟩)
          (fun i n m' h' => ⟨(sitesL_local C (post i) n m' h').1, fun hag' W τ => by
            simp only [(sitesL_local C (post i) n m' h').2 ω ω' hag' env W τ]⟩) k 0 m hi h
        simp only [ACode.sem]
        rw [e1 ω ω' (hag.sub (Nat.le_refl _) hL.1) env V σ]
        split
        · rw [hL.2 (hag.sub l1 (Nat.le_refl _))]
        · rfl
  | .call decl rets f args inst, lo, hi, h => by
      obtain ⟨hl, he⟩ := sitesL_local C inst lo hi h
      exact ⟨hl, fun ω ω' hag env V σ => by simp only [ACode.sem, he ω ω' hag env]⟩
  | .switch e k key arm, lo, hi, h => by
      simp only [ACode.sites] at h
      obtain ⟨hl, ha⟩ := loopSites_arm _ (fun j a b h' => (sitesL_local C (arm j) a b h').1)
        (k + 1) 0 lo hi h
      refine ⟨hl, fun ω ω' hag env V σ => ?_⟩
      obtain ⟨a, b, h1, h2, h3⟩ := ha (selSw k key (e.eval env V σ)) (Nat.zero_le _)
        (by have := selSw_le k key (e.eval env V σ); omega)
      simp only [ACode.sem]
      rw [(sitesL_local C (arm (selSw k key (e.eval env V σ))) a b h3).2 ω ω' (hag.sub h1 h2)]
  | .letE .., lo, hi, h | .assign .., lo, hi, h | .store .., lo, hi, h | .copyCd .., lo, hi, h
  | .copyM .., lo, hi, h | .revert0, lo, hi, h | .leave, lo, hi, h | .opaque _, lo, hi, h
  | .ret .., lo, hi, h | .codeCopy .., lo, hi, h => by
      simp only [ACode.sites, Option.some.injEq] at h
      exact ⟨h ▸ Nat.le_refl _, fun _ _ _ _ _ _ => rfl⟩
/-- **Locality of a list.** -/
theorem sitesL_local (C : Ctx) : (cs : List ACode) → ∀ lo hi, sitesL cs lo = some hi →
    lo ≤ hi ∧ ∀ ω ω', AgreeOn lo hi ω ω' → ∀ env V σ, semL C env ω cs V σ = semL C env ω' cs V σ
  | [], lo, hi, h => by
      simp only [sitesL, Option.some.injEq] at h
      exact ⟨h ▸ Nat.le_refl _, fun _ _ _ _ _ _ => rfl⟩
  | c :: cs, lo, hi, h => by
      simp only [sitesL] at h
      split at h
      · cases h
      rename_i m hm
      obtain ⟨l1, e1⟩ := sites_local C c lo m hm
      obtain ⟨l2, e2⟩ := sitesL_local C cs m hi h
      refine ⟨by omega, fun ω ω' hag env V σ => ?_⟩
      simp only [semL]
      rw [e1 ω ω' (hag.sub (Nat.le_refl _) l2) env V σ]
      split
      · exact e2 ω ω' (hag.sub l1 (Nat.le_refl _)) env _ _
      · rfl
end

/-- The site pass of a loop's iterations is increasing. -/
theorem loopSites_mono (C : Ctx) (body post : Nat → List ACode) (k i n m : Nat)
    (h : loopSites (fun i n => sitesL (body i) n) (fun i n => sitesL (post i) n) k i n = some m) :
    n ≤ m :=
  (loop_local (ω := fun _ => fun _ _ => none) (ω' := fun _ => fun _ _ => none) _ _
    (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject)
    (fun i n m' h' => ⟨(sitesL_local C (body i) n m' h').1, fun _ _ _ => rfl⟩)
    (fun i n m' h' => ⟨(sitesL_local C (post i) n m' h').1, fun _ _ _ => rfl⟩) k i n m h).1

/-- The site pass of a statement is increasing. -/
theorem sites_mono (C : Ctx) (x : ACode) {lo hi : Nat} (h : x.sites lo = some hi) : lo ≤ hi :=
  (sites_local C x lo hi h).1

/-- `Keep` on the later interval gives agreement on the earlier one. -/
theorem Keep.agree {lo mid hi : Nat} {ω1 ω2 : Oracle} (h : Keep mid hi ω1 ω2) :
    AgreeOn lo mid ω2 ω1 := fun s _ hs => h s (Or.inl hs)


/-! ### Code without flag calls keeps the ghost -/

/-- The result keeps the failure ghost at `g` on its normal and `leave` exits (a rejection or a
    return says nothing). -/
def GhostKeep (g : U256) : Res → Prop
  | .next _ σ | .leave _ σ => σ ghost = g
  | .reject | .returned .. => True

/-- `blockRes` keeps `GhostKeep`. -/
theorem GhostKeep.block {g : U256} {V : Vars} {r : Res} (h : GhostKeep g r) :
    GhostKeep g (blockRes V r) := by
  cases r <;> exact h

/-- Iterations that each keep the ghost keep it. -/
theorem GhostKeep.forIter (step : Nat → Vars → Store → Res) (g : U256) :
    ∀ k i V σ, σ ghost = g →
      (∀ j V σ, i ≤ j → j < i + k → σ ghost = g → GhostKeep g (step j V σ)) →
      GhostKeep g (forIter step k i V σ) := by
  intro k
  induction k with
  | zero => intro i V σ h _; exact h
  | succ k ih =>
      intro i V σ h hs
      simp only [Midfall.Ir.forIter]
      have := hs i V σ (Nat.le_refl _) (by omega) h
      cases he : step i V σ with
      | next V' σ' =>
          rw [he] at this
          exact ih _ _ _ this (fun j W τ h1 h2 h3 => hs j W τ (by omega) (by omega) h3)
      | _ => rw [he] at this; exact this

/-- One iteration (body then post) keeps the ghost when both parts do. -/
theorem GhostKeep.iterStep (b p : Nat → Vars → Store → Res) (g : U256) (i : Nat)
    (hb : ∀ V σ, σ ghost = g → GhostKeep g (b i V σ))
    (hp : ∀ V σ, σ ghost = g → GhostKeep g (p i V σ)) :
    ∀ V σ, σ ghost = g → GhostKeep g (iterStep b p i V σ) := by
  intro V σ h
  simp only [Midfall.Ir.iterStep]
  have := hb V σ h
  cases he : b i V σ with
  | next V' σ' => rw [he] at this; exact hp _ _ this
  | _ => rw [he] at this; exact this

mutual
/-- **Code without flag calls and hand-proved blocks keeps the ghost.** Reading guide:
    * Statement: if `x.noFlag`, every normal or `leave` exit of the meaning of `x` has the failure
      ghost the store had at entry, at every oracle.
    * Hypotheses: `noFlag` (only `callFlag` writes the ghost, and a hand-proved block's meaning is
      arbitrary).
    * Does not say: anything about rejections and returns.
    * Used in: the `call` case of soundness (`Midfall.Proofs.Lowering.Call`), for the decision that
      a helper call whose instance makes no flag call keeps the caller's flags. -/
theorem ghost_noFlag (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (x : ACode) → x.noFlag = true → ∀ V σ, GhostKeep (σ ghost) (x.sem C env ω V σ)
  -- Strategy: structural recursion on the code, as `sem`; each memory write misses the ghost
  -- (a `var` slot); loops by `GhostKeep.forIter` over the iterations that run.
  | .letE _ _, _, _, _ | .assign _ _, _, _, _ => rfl
  | .store _ r i _, _, _, σ => by
      show Store.set σ (.mem r i) _ ghost = σ ghost
      simp [Store.set, ghost]
  | .copyCd .., _, _, _ | .copyM .., _, _, _ => rfl
  | .revert0, _, _, _ => trivial
  | .block b, h, V, σ => (ghost_noFlagL C env ω b h V σ).block
  | .ifNZ c b, h, V, σ => by
      simp only [ACode.sem]
      split
      · exact (ghost_noFlagL C env ω b h V σ).block
      · rfl
  | .forN n init _ post body, h, V, σ => by
      simp only [ACode.noFlag, Bool.and_eq_true, List.all_eq_true, List.mem_range] at h
      simp only [ACode.sem]
      have hi := ghost_noFlagL C env ω init h.1 V σ
      split
      · rename_i Vi σi he
        rw [he] at hi
        refine (GhostKeep.forIter _ _ n 0 Vi σi hi (fun j W τ _ hj hτ => ?_)).block
        refine GhostKeep.iterStep _ _ _ j (fun W τ hτ => ?_) (fun W τ hτ => ?_) W τ hτ
        · have := (ghost_noFlagL C env ω (body j) (h.2 j (by omega)).1 W τ).block (V := W)
          rwa [hτ] at this
        · have := (ghost_noFlagL C env ω (post j) (h.2 j (by omega)).2 W τ).block (V := W)
          rwa [hτ] at this
      · rename_i r _
        exact hi.block
  | .call decl rets f args inst, h, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · rename_i sig _
        have hb := (ghost_noFlagL C env ω inst h (fnEnv sig (args.map (AExpr.eval env V σ)))
            σ).block
          (V := fnEnv sig (args.map (AExpr.eval env V σ)))
        split
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · trivial
        · trivial
  | .leave, _, _, _ => rfl
  | .opaque _, h, _, _ => by simp [ACode.noFlag] at h
  | .callRevert s io, _, V, σ => by
      simp only [ACode.sem]
      split
      · trivial
      · split
        · rfl
        · trivial
  | .callFlag .., h, _, _ => by simp [ACode.noFlag] at h
  | .ret .., _, _, _ => trivial
  | .switch e n key arm, h, V, σ => by
      simp only [ACode.noFlag, List.all_eq_true, List.mem_range] at h
      exact (ghost_noFlagL C env ω (arm (selSw n key (e.eval env V σ)))
        (h _ (by have := selSw_le n key (e.eval env V σ); omega)) V σ).block
  | .codeCopy .., _, V, σ => by
      simp only [ACode.sem]
      split <;> rfl
/-- Code without flag calls keeps the ghost (a list). -/
theorem ghost_noFlagL (C : Ctx) (env : ExecEnv) (ω : Oracle) :
    (cs : List ACode) → noFlagL cs = true → ∀ V σ, GhostKeep (σ ghost) (semL C env ω cs V σ)
  | [], _, _, _ => rfl
  | c :: cs, h, V, σ => by
      simp only [noFlagL, Bool.and_eq_true] at h
      simp only [semL]
      have hc := ghost_noFlag C env ω c h.1 V σ
      cases he : c.sem C env ω V σ with
      | next V' σ' =>
          rw [he] at hc
          have := ghost_noFlagL C env ω cs h.2 V' σ'
          rwa [hc] at this
      | _ => rw [he] at hc; exact hc
end

/-- **What the check knows statically is true of the variables** (the invariant's `KOk`): a value
    the static state knows of `x` is `x`'s value. Used to read a composition's start values off
    the invariant (`Midfall.Examples.slP_holds`). -/
theorem Inv.look {L : Layout} {env : ExecEnv} {S : SState} {σ : Store} {V : Vars}
    {st : EvmState} (hI : Inv L env S σ V st) {x : String} {v : U256}
    (h : Midfall.Ir.look S.K x = some v) : Midfall.Ir.look V x = some v := hI.2.2.1 x v h

end Midfall.Proofs.Lowering
