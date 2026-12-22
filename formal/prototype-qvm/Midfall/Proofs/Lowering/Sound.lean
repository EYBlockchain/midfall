import Midfall.Proofs.Lowering.Call
import Midfall.Proofs.Lowering.Precompile
import Midfall.Proofs.Lowering.Rom

/-!
# Midfall.Proofs.Lowering.Sound: the soundness theorem and its corollaries

## Purpose
One theorem for the whole IR, at any world (`Midfall.Proofs.Yul.World`): if the check accepts an
annotated program, every run of its erasure (the Yul the contract prints) ends as the IR's meaning
says at SOME admissible precompile oracle, and a run exists. Instantiated twice:
* the ordinary world (`World.ordinaryG P G hG`, at any gas oracle that always answers; the
  instances are `World.ordinary P gf` and `World.ordinaryAny P`): the only admissible oracle is
  `Oracle.ordinary P`, so both halves are round 3's theorem at the meaning
  `sem (Oracle.ordinary P)`;
* the may-fail world (`World.mayFail P`, round 2's `MF P`): every run ends as the meaning says for
  SOME choice of failing call sites (all-runs), and a run exists. Plus round 1's four statement
  forms as corollaries in the ordinary world.

## Main definitions
None.

## Main statements
* `sound` / `soundL`: the soundness theorem (one statement / a list), at any world.
* `holds_of_check`: the top-level reading, at the start of a function-free program.
* `holds_ordinaryG`, `holds_ordinary`, `holds_ordinaryAny`, `holds_mayFail`: the two worlds
  (the ordinary one at any gas oracle, at gas a function of the state, at gas any word).
* `allRuns`, `someRun`, `rejects_iff`, `ends_iff`: round 1's four statement forms (ordinary world).

## Proof strategy
Structural recursion on the nested inductive `ACode` (through `List ACode` and `Nat → List ACode`),
each constructor by its case lemma (`Midfall.Proofs.Lowering.Stmt`, `.Loop`, `.Call`); the
hand-proved blocks by their contract `OpaqueOk`.

## Assumptions
`OpaqueOk W C.L C.OT` at the world of the statement (only needed if the program uses `opaque`).
`FunsOk C.F funs`: the helpers are declared as the table says.

## References
SPEC §4, §5. Transcribed from prototype round 4a, `Proto/Code/Sound.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-- Hand-proved blocks are sound when their contract holds (they make no precompile call, so the
    oracle is unchanged). -/
theorem sound_opaque (W : World) (C : Ctx) (id : Nat) (hO : OpaqueOk W C.L C.OT) :
    Sound1 W C (.opaque id) := by
  intro fs S R lo hi h _ env funs V σ st ω hω _ _ hI
  refine TT.lift hω ?_
  simp only [ACode.check] at h
  split at h
  · exact absurd h fail_ne
  rename_i e he
  split at h
  · rename_i hp
    cases h
    simp only [ACode.emit, ACode.sem, he]
    exact hO id e he funs env fs S σ V st hp hI
  · exact absurd h fail_ne

mutual
/-- **Soundness of the annotated code type** (one statement), at any world `W`.

    In words: whenever the check accepts the statement `x` in static state `S` (inside a function
    with variables `fs`, if any) and the site pass gives its calls the sites `[lo, hi)`, then from
    any machine state `st` and variables `V` that the static state describes (the invariant `Inv`),
    any admissible oracle `ω`, and any function environment that declares the helpers as the table
    says, (a) every terminating run of the printed Yul ends as the meaning `x.sem ω'` says, for some
    admissible `ω'` that agrees with `ω` outside `[lo, hi)`: normally at a state the check computed,
    by `leave` at the function's scope, by `revert(0, 0)` exactly when the meaning rejects, or by
    `return` of the word the meaning returns, and in every case with each byte outside the
    layout's footprint as it was at the start (`MemKeep`); and (b) such a run exists.

    Hypotheses: `hO` is the contract of the hand-proved blocks (vacuous if the table is empty); the
    check's acceptance and the site pass carry everything else.

    What it does not say: anything about a statement the check rejects; anything about gas (gas is
    an oracle here); WHICH admissible oracle the run followed (in the ordinary world there is only
    one; in the may-fail world it is the choice of failing sites).

    Used by `holds_of_check` and the excerpts. -/
theorem sound (W : World) (C : Ctx) (hO : OpaqueOk W C.L C.OT) : (x : ACode) → Sound1 W C x
  | .letE x e => sound_letE W C x e
  | .assign x e => sound_assign W C x e
  | .store a r i e => sound_store W C a r i e
  | .copyCd d r i s w => sound_copyCd W C d r i s w
  | .copyM d r i s r' i' w => sound_copyM W C d r i s r' i' w
  | .revert0 => sound_revert0 W C
  | .block b => sound_block W C b (soundL W C hO b)
  | .ifNZ ce b => sound_ifNZ W C ce b (soundL W C hO b)
  | .forN n init ce post body =>
      sound_forN W C n init ce post body (soundL W C hO init) (fun i => soundL W C hO (post i))
        (fun i => soundL W C hO (body i))
  | .call decl rets f args inst => sound_call W C decl rets f args inst (soundL W C hO inst)
  | .leave => sound_leave W C
  | .opaque id => sound_opaque W C id hO
  | .callRevert s io => sound_callRevert W C s io
  | .callFlag s x io => sound_callFlag W C s x io
  | .ret a r i => sound_ret W C a r i
  | .switch e n key arm => sound_switch W C e n key arm (fun j => soundL W C hO (arm j))
  | .codeCopy a d w => sound_codeCopy W C a d w

/-- **Soundness of the annotated code type** (a list). -/
theorem soundL (W : World) (C : Ctx) (hO : OpaqueOk W C.L C.OT) : (cs : List ACode) → SoundL W C cs
  | [] => soundL_nil W C
  | x :: cs => soundL_cons W C x cs (sound W C hO x) (soundL W C hO cs)
end

/-- **The top-level reading**, at any world. If the check accepts the program `p` from static state
    `S` outside any function and the site pass numbers its calls `0 … n-1`, then from a state the
    invariant describes and an admissible oracle `ω`, every run of the printed Yul ends as `semL ω'`
    says for some admissible `ω'`, with every byte outside the layout's footprint as it was at the
    start (`MemKeep`), and such a run exists.

    Hypotheses as in `sound`. The program is outside any function, so the `leave` case cannot arise
    (`Post` at `fs = none` is false for `leave`). -/
theorem holds_of_check (W : World) (C : Ctx) (hO : OpaqueOk W C.L C.OT) (p : List ACode)
    (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n)
    (env : ExecEnv) (funs : FunEnv (DG W.calls W.gas)) (hF : FunsOk C.F funs)
        (V : Vars)
    (σ : Store) (st : EvmState) (ω : Oracle) (hω : W.Adm ω) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmts (emitL C.OT p)) (fun V' st' o =>
      PostW W C.L env none S.ns.length (fun ω' => semL C env ω' p V σ) R 0 n ω V' st' o ∧
        MemKeep C.L st.memory st'.memory) :=
  soundL W C hO p none S 0 R 0 n h hs env funs V σ st ω hω (fun _ h => by cases h) hF hI

/-- **The ordinary world, at any live gas oracle.** Reading guide:
    * Statement: in the dialect whose calls answer exactly as `P` and whose `gas()` reports what
      `G` allows, an accepted program's printed Yul ends, in every run, as the meaning at the
      oracle `Oracle.ordinary P` (every site answers as `P`) says, with every byte outside the
      layout's footprint as it was at the start, and such a run exists.
    * Hypotheses: as `holds_of_check`; `hG`: `gas()` has an answer in every state (without it a
      run reaching a call is stuck and the existence half fails); `hO` at this world.
    * Why `G` does not matter: the code reads `gas()` only as the gas argument of `staticcall`,
      and `ordinaryCalls` ignores the gas a call forwards (`World.ordinaryG`).
    * It does not say: anything about a world where calls may fail (`holds_mayFail`).
    * Used by `holds_ordinary`, `holds_ordinaryAny`, `failure_monotone_of_checkG`. -/
theorem holds_ordinaryG (P : Precompiles) (G : ExternalGas) (hG : ∀ st, ∃ w, G.Gas st w)
    (C : Ctx) (hO : OpaqueOk (World.ordinaryG P G hG) C.L C.OT) (p : List ACode) (S : SState)
    (R : CRes) (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n)
    (env : ExecEnv) (funs : FunEnv (DG (ordinaryCalls P) G))
    (hF : FunsOk C.F funs) (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmts (emitL C.OT p)) (fun V' st' o =>
      Post C.L env none S.ns.length (semL C env (Oracle.ordinary P) p V σ) R V' st' o ∧
        MemKeep C.L st.memory st'.memory) :=
  (holds_of_check (World.ordinaryG P G hG) C hO p S R h n hs env funs hF V σ st
    (Oracle.ordinary P) rfl hI).conseq fun _ _ _ ⟨⟨ω', hω', _, hq⟩, hm⟩ => by
      have hω'' : ω' = Oracle.ordinary P := hω'
      subst hω''; exact ⟨hq, hm⟩

/-- **The ordinary world.** Reading guide:
    * Statement: in the dialect whose calls answer exactly as `P` and whose `gas()` is `gf`, an
      accepted program's printed Yul ends, in every run, as the meaning at the oracle
      `Oracle.ordinary P` (every site answers as `P`) says, and such a run exists. This is round 3's
      theorem, both halves, with the calls added.
    * Hypotheses: as `holds_of_check`; `hO` at the ordinary world.
    * It does not say: anything about a world where calls may fail (`holds_mayFail`). -/
theorem holds_ordinary (P : Precompiles) (gf : EvmState → U256) (C : Ctx)
    (hO : OpaqueOk (World.ordinary P gf) C.L C.OT) (p : List ACode) (S : SState) (R : CRes)
    (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun gf)))
    (hF : FunsOk C.F funs) (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmts (emitL C.OT p))
      (Post C.L env none S.ns.length (semL C env (Oracle.ordinary P) p V σ) R) :=
  (holds_ordinaryG P _ _ C hO p S R h n hs env funs hF V σ st hI).conseq fun _ _ _ hq => hq.1

/-- **The ordinary world with any gas report**, the world of `Midfall.Spec.Contract.Accepts`.
    Reading guide:
    * Statement: in the dialect whose calls answer exactly as `P` and whose `gas()` may report any
      word, an accepted program's printed Yul ends, in every run, as the meaning at
      `Oracle.ordinary P` says, with every byte outside the layout's footprint as it was at the
      start, and such a run exists.
    * Hypotheses: as `holds_of_check`; `hO` at this world.
    * Why the gas report cannot matter: see `holds_ordinaryG`.
    * It does not say: anything about a world where calls may fail (`holds_mayFail`).
    * Used by `Midfall.Proofs.Lowering.Window`. -/
theorem holds_ordinaryAny (P : Precompiles) (C : Ctx)
    (hO : OpaqueOk (World.ordinaryAny P) C.L C.OT) (p : List ACode) (S : SState) (R : CRes)
    (h : checkL C none S 0 p = .ok R) (n : Nat) (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funs : FunEnv (evmWithExternal (ordinaryCalls P) ExternalCreates.none ExternalGas.any))
    (hF : FunsOk C.F funs) (V : Vars) (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmts (emitL C.OT p)) (fun V' st' o =>
      Post C.L env none S.ns.length (semL C env (Oracle.ordinary P) p V σ) R V' st' o ∧
        MemKeep C.L st.memory st'.memory) :=
  holds_ordinaryG P _ _ C hO p S R h n hs env funs hF V σ st hI

/-- **The may-fail world** (round 2's `MF P`). Reading guide:
    * Statement: in the dialect in which every call may fail (or answer as `P`) and `gas()` is any
      word, every run of an accepted program's printed Yul ends as the meaning says at
      `Oracle.chosen P c` for SOME choice `c` of failing sites, and some run exists (the one in
      which no call fails, among others).
    * Hypotheses: as `holds_of_check`; `hO` at the may-fail world.
    * It does not say: that the run's outcome is that of the ordinary world; for programs the check
      accepts, `Midfall.Proofs.Lowering.MayFail` shows that a run returning ends as in the ordinary
      world. -/
theorem holds_mayFail (P : Precompiles) (C : Ctx) (hO : OpaqueOk (World.mayFail P) C.L C.OT)
    (p : List ACode) (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R) (n : Nat)
    (hs : sitesL p 0 = some n) (env : ExecEnv)
    (funs : FunEnv (DG (Midfall.Ir.mayFail P) ExternalGas.any)) (hF : FunsOk C.F funs)
        (V : Vars)
    (σ : Store) (st : EvmState) (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmts (emitL C.OT p))
      (fun V' st' o => ∃ c, Post C.L env none S.ns.length (semL C env (Oracle.chosen P c) p V σ) R
        V' st' o) :=
  (holds_of_check (World.mayFail P) C hO p S R h n hs env funs hF V σ st
    (Oracle.chosen P fun _ => false) ⟨_, rfl⟩ hI).conseq fun _ _ _ ⟨⟨ω', hω', _, hq⟩, _⟩ => by
      obtain ⟨c, hc⟩ := hω'
      subst hc; exact ⟨c, hq⟩

section
variable {P : Precompiles} {gf : EvmState → U256}

/-- **Round 1's all-runs form** (ordinary world): every terminating run of an accepted program
    satisfies the post-condition. -/
theorem allRuns (C : Ctx) (hO : OpaqueOk (World.ordinary P gf) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {n : Nat} (hs : sitesL p 0 = some n)
    {env : ExecEnv} {funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun
        gf))}
    (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) {V' : Vars} {st' : EvmState} {o : Outcome}
    (hr : Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funs V st (.stmts (emitL C.OT p))
      (.sres V' st' o)) :
    Post C.L env none S.ns.length (semL C env (Oracle.ordinary P) p V σ) R V' st' o :=
  (holds_ordinary P gf C hO p S R h n hs env funs hF V σ st hI).1 V' st' o hr

/-- **Round 1's existence form** (ordinary world). -/
theorem someRun (C : Ctx) (hO : OpaqueOk (World.ordinary P gf) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {n : Nat} (hs : sitesL p 0 = some n)
    {env : ExecEnv} {funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun
        gf))}
    (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) :
    ∃ V' st' o, Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funs V st
      (.stmts (emitL C.OT p)) (.sres V' st' o) ∧
      Post C.L env none S.ns.length (semL C env (Oracle.ordinary P) p V σ) R V' st' o :=
  (holds_ordinary P gf C hO p S R h n hs env funs hF V σ st hI).2

/-- **Round 1's rejection form** (ordinary world): an accepted program reverts with empty data (some
    run) iff its meaning rejects. -/
theorem rejects_iff (C : Ctx) (hO : OpaqueOk (World.ordinary P gf) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {n : Nat} (hs : sitesL p 0 = some n)
    {env : ExecEnv} {funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun
        gf))}
    (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) :
    semL C env (Oracle.ordinary P) p V σ = .reject ↔
      ∃ V' st', Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funs V st
        (.stmts (emitL C.OT p)) (.sres V' st' .halt) ∧ Rejected st' := by
  constructor
  · intro hsm
    obtain ⟨V', st', o, hr, hp⟩ := someRun C hO p h hs hF hI
    rw [hsm] at hp
    obtain ⟨rfl, hrj⟩ := hp
    exact ⟨V', st', hr, hrj⟩
  · rintro ⟨V', st', hr, hrj⟩
    have hp := allRuns C hO p h hs hF hI hr
    revert hp
    cases semL C env (Oracle.ordinary P) p V σ with
    | next => rintro ⟨h, _⟩; cases h
    | «leave» => rintro ⟨h, _⟩; cases h
    | reject => intro _; rfl
    | returned => rintro ⟨_, h, _⟩; rw [hrj] at h; cases h

/-- **Round 1's normal-end form** (ordinary world): when the meaning ends normally at `(V₁, σ₁)`,
    every run ends normally with variables `V₁`, at a static state the check computed and with the
    invariant. -/
theorem ends_iff (C : Ctx) (hO : OpaqueOk (World.ordinary P gf) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {n : Nat} (hs : sitesL p 0 = some n)
    {env : ExecEnv} {funs : FunEnv (DG (ordinaryCalls P) (ExternalGas.ofFun
        gf))}
    (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) {V₁ : Vars} {σ₁ : Store}
    (hsm : semL C env (Oracle.ordinary P) p V σ = .next V₁ σ₁) {V' : Vars} {st' : EvmState}
    {o : Outcome}
    (hr : Step (DG (ordinaryCalls P) (ExternalGas.ofFun gf)) funs V st (.stmts (emitL C.OT p))
      (.sres V' st' o)) :
    o = .normal ∧ V' = V₁ ∧ ∃ S', R.nx = some S' ∧ Inv C.L env S' σ₁ V₁ st' := by
  have hp := allRuns C hO p h hs hF hI hr
  rw [hsm] at hp
  obtain ⟨h1, h2, S', h3, _, h4⟩ := hp
  exact ⟨h1, h2, S', h3, h4⟩

end

/-- An accepted check has a result. -/
theorem accepts_ok {r : Except CErr CRes} (h : accepts r = true) : ∃ R, r = .ok R := by
  cases r with
  | ok R => exact ⟨R, rfl⟩
  | error _ => cases h

end Midfall.Proofs.Lowering
