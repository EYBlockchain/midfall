import Proto.Code.Call

/-!
# Proto.Code.Sound: the soundness theorem of the annotated code type

## Purpose
One theorem for the whole IR: if the check accepts an annotated program, every run of its erasure
(the Yul the contract prints) ends as the IR's meaning says, and such a run exists; this for
every call relation and gas oracle. Plus the four statement forms of round 1 as corollaries.

## Main definitions
None.

## Main statements
* `sound` / `soundL`: the soundness theorem (one statement / a list).
* `holds_of_check`: the top-level reading, at the start of a function-free program.
* `allRuns`, `someRun`, `rejects_iff`, `ends_iff`: round 1's four statement forms.

## Proof strategy
Structural recursion on the nested inductive `ACode` (through `List ACode` and
`Nat → List ACode`), each constructor by its case lemma (`Proto.Code.Stmt`, `.Loop`, `.Call`);
the hand-proved blocks by their contract `OpaqueOk`.

## Assumptions
`OpaqueOk C.L C.OT` at the call relation and gas oracle of the statement (only needed if the
program uses `opaque`). `FunsOk C.F funs`: the helpers are declared as the table says.

## References
SPEC §4, §5.
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- Hand-proved blocks are sound when their contract holds. -/
theorem sound_opaque (C : Ctx) (id : Nat) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) :
    Sound1 (c := c) (g := g) C (.opaque id) := by
  intro fs S R h env funs V σ st _ _ hI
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
/-- **Soundness of the annotated code type** (one statement).

    In words: whenever the check accepts the statement `x` in static state `S` (inside a function
    with variables `fs`, if any), then from any machine state `st` and variables `V` that the
    static state describes (the invariant `Inv`), and any function environment that declares the
    helpers as the table says, (a) every terminating run of the printed Yul ends as the meaning
    `x.sem` says: normally at a state the check computed, by `leave` at the function's scope, or
    by `revert(0, 0)` exactly when the meaning rejects, and (b) such a run exists.

    Hypotheses: `hO` is the contract of the hand-proved blocks (vacuous if the table is empty);
    the check's acceptance carries everything else.

    What it does not say: anything about a statement the check rejects; anything about gas
    (gas is an oracle here, any value accepted); that the run terminates for every oracle in
    general (it does here: the code has no unbounded loop, and existence is part (b)).

    Used by `holds_of_check` and the excerpt. -/
theorem sound (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) :
    (x : ACode) → Sound1 (c := c) (g := g) C x
  | .letE x e => sound_letE C x e
  | .assign x e => sound_assign C x e
  | .store a r i e => sound_store C a r i e
  | .copyCd d r i s w => sound_copyCd C d r i s w
  | .copyM d r i s r' i' w => sound_copyM C d r i s r' i' w
  | .revert0 => sound_revert0 C
  | .block b => sound_block C b (soundL C hO b)
  | .ifNZ ce b => sound_ifNZ C ce b (soundL C hO b)
  | .forN n init ce post body =>
      sound_forN C n init ce post body (soundL C hO init) (fun i => soundL C hO (post i))
        (fun i => soundL C hO (body i))
  | .call decl rets f args inst => sound_call C decl rets f args inst (soundL C hO inst)
  | .leave => sound_leave C
  | .opaque id => sound_opaque C id hO

/-- **Soundness of the annotated code type** (a list). -/
theorem soundL (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) :
    (cs : List ACode) → SoundL (c := c) (g := g) C cs
  | [] => soundL_nil C
  | x :: cs => soundL_cons C x cs (sound C hO x) (soundL C hO cs)
end

/-- **The top-level reading.** If the check accepts the program `p` from static state `S` outside
    any function, then from a state the invariant describes, the printed Yul, run as a list of
    statements, ends as `semL` says (normally, at the check's result state; or by revert exactly
    when `semL` rejects), and such a run exists.

    Hypotheses as in `sound`. The program is outside any function, so the `leave` case cannot
    arise (`Post` at `fs = none` is false for `leave`). -/
theorem holds_of_check (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) (p : List ACode)
    (S : SState) (R : CRes) (h : checkL C none S 0 p = .ok R) (env : ExecEnv)
    (funs : FunEnv (DG c g)) (hF : FunsOk C.F funs) (V : Vars) (σ : Store) (st : EvmState)
    (hI : Inv C.L env S σ V st) :
    TT funs V st (.stmts (emitL C.OT p)) (Post C.L env none S.ns.length (semL C env p V σ) R) :=
  soundL C hO p none S 0 R h env funs V σ st (fun _ h => by cases h) hF hI

/-- **Round 1's all-runs form**: every terminating run of an accepted program satisfies the
    post-condition. -/
theorem allRuns (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {env : ExecEnv}
    {funs : FunEnv (DG c g)} (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) {V' : VEnv (DG c g)} {st' : EvmState} {o : Outcome}
    (hr : Step (DG c g) funs V st (.stmts (emitL C.OT p)) (.sres V' st' o)) :
    Post C.L env none S.ns.length (semL C env p V σ) R V' st' o :=
  (holds_of_check C hO p S R h env funs hF V σ st hI).1 V' st' o hr

/-- **Round 1's existence form**: an accepted program has a run satisfying the post-condition. -/
theorem someRun (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {env : ExecEnv}
    {funs : FunEnv (DG c g)} (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) :
    ∃ V' st' o, Step (DG c g) funs V st (.stmts (emitL C.OT p)) (.sres V' st' o) ∧
      Post C.L env none S.ns.length (semL C env p V σ) R V' st' o :=
  (holds_of_check C hO p S R h env funs hF V σ st hI).2

/-- **Round 1's rejection form**: an accepted program reverts (some run halts) iff its meaning
    rejects; every run then halts with revert and empty data. -/
theorem rejects_iff (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {env : ExecEnv}
    {funs : FunEnv (DG c g)} (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) :
    semL C env p V σ = .reject ↔
      ∃ V' st', Step (DG c g) funs V st (.stmts (emitL C.OT p)) (.sres V' st' .halt) := by
  constructor
  · intro hs
    obtain ⟨V', st', o, hr, hp⟩ := someRun C hO p h hF hI
    rw [hs] at hp
    obtain ⟨rfl, _⟩ := hp
    exact ⟨V', st', hr⟩
  · rintro ⟨V', st', hr⟩
    have hp := allRuns C hO p h hF hI hr
    revert hp
    cases semL C env p V σ with
    | next => rintro ⟨h, _⟩; cases h
    | «leave» => rintro ⟨h, _⟩; cases h
    | reject => intro _; rfl

/-- **Round 1's normal-end form**: when the meaning ends normally at `(V₁, σ₁)`, every run ends
    normally with variables `V₁`, at a static state the check computed and with the invariant. -/
theorem ends_iff (C : Ctx) (hO : OpaqueOk (c := c) (g := g) C.L C.OT) (p : List ACode)
    {S : SState} {R : CRes} (h : checkL C none S 0 p = .ok R) {env : ExecEnv}
    {funs : FunEnv (DG c g)} (hF : FunsOk C.F funs) {V : Vars} {σ : Store} {st : EvmState}
    (hI : Inv C.L env S σ V st) {V₁ : Vars} {σ₁ : Store} (hs : semL C env p V σ = .next V₁ σ₁)
    {V' : VEnv (DG c g)} {st' : EvmState} {o : Outcome}
    (hr : Step (DG c g) funs V st (.stmts (emitL C.OT p)) (.sres V' st' o)) :
    o = .normal ∧ V' = V₁ ∧ ∃ S', R.nx = some S' ∧ Inv C.L env S' σ₁ V₁ st' := by
  have hp := allRuns C hO p h hF hI hr
  rw [hs] at hp
  obtain ⟨h1, h2, S', h3, _, h4⟩ := hp
  exact ⟨h1, h2, S', h3, h4⟩

end

/-- The check accepted (a Boolean, so a closed instance is decided by evaluation). -/
def accepts : Except CErr CRes → Bool
  | .ok _ => true
  | .error _ => false

/-- An accepted check has a result. -/
theorem accepts_ok {r : Except CErr CRes} (h : accepts r = true) : ∃ R, r = .ok R := by
  cases r with
  | ok R => exact ⟨R, rfl⟩
  | error _ => cases h

end Proto.AC
