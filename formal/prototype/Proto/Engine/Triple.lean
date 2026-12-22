import Proto.Engine.WpX
import Proto.Engine.WpTac
import Proto.Engine.LoopRule

/-!
# Proto.Engine.Triple: the judgement `Triple` and its rules

## Purpose
SPEC §4: precompiles and gas as functions (`Oracles`), the combined judgement `Triple` (every run
ends in `Q`, and a run exists that ends in `Q`), and the composition rules block proofs use.
Layer: Yul engine. Written for the prototype (not copied).

## Main definitions
* `Oracles`, `YD`, `BO`, `C0`: the dialect at a pair of oracle functions, its functional built-in
  transformer, and "no call summaries".
* `Triple O funs V st code Q`.

## Main statements
* `Triple.of_wp`: one `wp` proof gives both halves.
* `Triple.conseq`, `Triple.nil`, `Triple.cons_wp`, `Triple.block_cons`, `Triple.append`.
* `loop_exists`, `Triple.for_cons`: the counted loop rule with its existence twin.

## Proof strategy
The all-runs halves come from the engine's soundness (`wp_sound`), the existence halves from its
liveness (`wp_exists`) at the functional transformer `BO` (live by `Bfun_live`). Composition
rules invert the big-step judgement. `loop_exists` is strong induction on `N - i`.

## Assumptions
None. The oracles are functions: that is the modelling choice of SPEC §2.4, not an axiom.

## References
SPEC §4. Uses `Proto.Engine.Wp`, `WpX`, `WpBridge`, `LoopRule` (copied engine).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.Wp Proto.WpBridge Proto.WpX Proto.WpTac Proto.LoopRule

/-- Precompiles (every external call) and gas, as functions. -/
structure Oracles where
  /-- The response of an external call (precompile) to a request in a state; `none`: no response. -/
  call : EVM.CallRequest → EvmState → Option CallResponse
  /-- The value `gas()` returns in a state. -/
  gas  : EvmState → U256

/-- The call relation that is the graph of `O.call`. -/
def Oracles.calls (O : Oracles) : ExternalCalls := ⟨fun req st resp => O.call req st = some resp⟩

/-- The Yul dialect of the prototype: the open Bridge dialect at the graphs of the two functions. -/
abbrev YD (O : Oracles) : Dialect := Bridge.Dialect O.calls (ExternalGas.ofFun O.gas)

/-- The functional built-in transformer at `O`. -/
abbrev BO (O : Oracles) : BT (YD O) := Bfun O.calls (ExternalGas.ofFun O.gas) O.call O.gas

/-- No call summaries. -/
abbrev C0 (O : Oracles) : CT (YD O) := Cnone (YD O)

/-- The functional transformer is sound. -/
theorem BO_sound (O : Oracles) : BSound (YD O) (BO O) :=
  Bfun_sound (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

/-- The functional transformer is live (a result exists). -/
theorem BO_live (O : Oracles) : BLive (YD O) (BO O) :=
  Bfun_live (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl)

section
variable {O : Oracles}

/-- **SPEC §4.** Every run ends in `Q`, and a run exists that ends in `Q`. -/
def Triple (O : Oracles) (funs : FunEnv (YD O)) (V : VEnv (YD O)) (st : EvmState)
    (code : Block Op) (Q : VEnv (YD O) → EvmState → Outcome → Prop) : Prop :=
  (∀ V' st' o, ExecStmts (YD O) funs V st code V' st' o → Q V' st' o) ∧
  (∃ V' st' o, ExecStmts (YD O) funs V st code V' st' o ∧ Q V' st' o)

/-! ### Projections of the two engine theorems at `BO`/`C0` -/

/-- "No summaries" is trivially live. -/
theorem C0_live : ∀ (funs : FunEnv (YD O)) fn argvals st1 T, C0 O funs fn argvals st1 = some T → ∀ Q, T Q →
    ∃ decl cenv, lookupFun funs fn = some (decl, cenv) ∧
      argvals.length = decl.params.length ∧
      ∃ Vend st2 o,
        Step (YD O) cenv (decl.params.zip argvals ++ bindZeros (YD O) decl.rets) st1
          (.stmt (.block decl.body)) (.sres Vend st2 o) ∧
        (((o = .normal ∨ o = .leave) ∧
            Q (.vals (decl.rets.map fun r => (VEnv.get Vend r).getD (YD O).zero) st2)) ∨
          (o = .halt ∧ Q (.halt st2))) := by
  intro funs fn argvals st1 T h; cases h

/-- Existence half of `wpE` at `BO`/`C0`. -/
theorem wpE_ex {n funs V st e Q} (h : wpE (YD O) (BO O) (C0 O) n funs V st e Q) :
    ∃ r, EvalExpr (YD O) funs V st e r ∧ Q r :=
  (wp_exists (YD O) (BO O) (C0 O) (BO_live O) C0_live n).1 funs V st e Q h

/-- Existence half of `wpS`. -/
theorem wpS_ex {n funs V st s Q} (h : wpS (YD O) (BO O) (C0 O) n funs V st s Q) :
    ∃ V' st' o, ExecStmt (YD O) funs V st s V' st' o ∧ Q V' st' o :=
  (wp_exists (YD O) (BO O) (C0 O) (BO_live O) C0_live n).2.2.1 funs V st s Q h

/-- Existence half of `wpSS`. -/
theorem wpSS_ex {n funs V st ss Q} (h : wpSS (YD O) (BO O) (C0 O) n funs V st ss Q) :
    ∃ V' st' o, ExecStmts (YD O) funs V st ss V' st' o ∧ Q V' st' o :=
  (wp_exists (YD O) (BO O) (C0 O) (BO_live O) C0_live n).2.2.2.1 funs V st ss Q h

/-- All-runs half of `wpS`. -/
theorem wpS_all {n funs V st s Q} (h : wpS (YD O) (BO O) (C0 O) n funs V st s Q) :
    ∀ V' st' o, ExecStmt (YD O) funs V st s V' st' o → Q V' st' o :=
  wpS_sound (YD O) (BO O) (C0 O) (BO_sound O) (Cnone_sound _) h

/-- All-runs half of `wpSS`. -/
theorem wpSS_all {n funs V st ss Q} (h : wpSS (YD O) (BO O) (C0 O) n funs V st ss Q) :
    ∀ V' st' o, ExecStmts (YD O) funs V st ss V' st' o → Q V' st' o :=
  wpSS_sound (YD O) (BO O) (C0 O) (BO_sound O) (Cnone_sound _) h

/-! ### Rules -/

/-- **SPEC §4 `Triple.of_wp`.** Reading guide:
    * Statement: a proof of `wpSS … n … code Q` at the functional transformer and no summaries
      gives `Triple … code Q`: every run ends in `Q` and one does.
    * Hypotheses: the `wp` at any fuel `n`.
    * Does not say: anything with call summaries (`C0` only); with summaries, the existence half
      needs each summary to be live.
    * Used in: blocks 1 and 2, the loop `init`. -/
theorem Triple.of_wp (n : Nat) {funs V st code Q}
    (h : wpSS (YD O) (BO O) (C0 O) n funs V st code Q) : Triple O funs V st code Q :=
  ⟨wpSS_all h, wpSS_ex h⟩

/-- Weaken the post-condition. -/
theorem Triple.conseq {funs V st code} {Q Q' : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : Triple O funs V st code Q) (hQ : ∀ V' st' o, Q V' st' o → Q' V' st' o) :
    Triple O funs V st code Q' :=
  ⟨fun V' st' o hr => hQ _ _ _ (h.1 _ _ _ hr),
   let ⟨V', st', o, hr, hq⟩ := h.2; ⟨V', st', o, hr, hQ _ _ _ hq⟩⟩

/-- The empty list ends normally where it started. -/
theorem Triple.nil {funs V st Q} (h : Q V st .normal) : Triple O funs V st [] Q :=
  ⟨fun V' st' o hr => by cases hr; exact h, ⟨V, st, .normal, Step.seqNil, h⟩⟩

/-- One statement by `wp`; the continuation after a normal outcome is a `Triple` of the rest,
    wrapped in `Hold` so that `wp_run` stops there. -/
theorem Triple.cons_wp (n : Nat) {funs V st s rest} {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : wpS (YD O) (BO O) (C0 O) n funs V st s fun V1 st1 o1 =>
      match o1 with
      | .normal => Hold (Triple O funs V1 st1 rest Q)
      | _ => Q V1 st1 o1) :
    Triple O funs V st (s :: rest) Q := by
  refine ⟨?_, ?_⟩
  · intro V' st' o hrun
    cases hrun with
    | seqCons h1 h2 => exact (wpS_all h _ _ _ h1).elim.1 _ _ _ h2
    | seqStop h1 hne =>
        have h3 := wpS_all h _ _ _ h1
        cases o <;> first | exact absurd rfl hne | exact h3
  · obtain ⟨V1, st1, o1, h1, hm⟩ := wpS_ex h
    cases o1 with
    | normal =>
        obtain ⟨V', st', o, h2, hq⟩ := hm.elim.2
        exact ⟨V', st', o, Step.seqCons h1 h2, hq⟩
    | «break» => exact ⟨V1, st1, _, Step.seqStop h1 (by decide), hm⟩
    | «continue» => exact ⟨V1, st1, _, Step.seqStop h1 (by decide), hm⟩
    | «leave» => exact ⟨V1, st1, _, Step.seqStop h1 (by decide), hm⟩
    | halt => exact ⟨V1, st1, _, Step.seqStop h1 (by decide), hm⟩

/-- A Yul block statement followed by `rest`: the body is a `Triple` in the hoisted scope, and the
    caller sees the restored environment. -/
theorem Triple.block_cons {funs V st body rest} {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : Triple O (hoist (YD O) body :: funs) V st body fun Vb stb o =>
      match o with
      | .normal => Triple O funs (restore V Vb) stb rest Q
      | _ => Q (restore V Vb) stb o) :
    Triple O funs V st (.block body :: rest) Q := by
  refine ⟨?_, ?_⟩
  · intro V' st' o hrun
    cases hrun with
    | seqCons h1 h2 =>
        cases h1 with
        | block hb => exact (h.1 _ _ _ hb).1 _ _ _ h2
    | seqStop h1 hne =>
        cases h1 with
        | block hb =>
            have h3 := h.1 _ _ _ hb
            cases o <;> first | exact absurd rfl hne | exact h3
  · obtain ⟨Vb, stb, ob, hb, hm⟩ := h.2
    cases ob with
    | normal =>
        obtain ⟨V', st', o, h2, hq⟩ := hm.2
        exact ⟨V', st', o, Step.seqCons (Step.block hb) h2, hq⟩
    | «break» => exact ⟨_, _, _, Step.seqStop (Step.block hb) (by decide), hm⟩
    | «continue» => exact ⟨_, _, _, Step.seqStop (Step.block hb) (by decide), hm⟩
    | «leave» => exact ⟨_, _, _, Step.seqStop (Step.block hb) (by decide), hm⟩
    | halt => exact ⟨_, _, _, Step.seqStop (Step.block hb) (by decide), hm⟩

/-! ### Sequencing of statement lists -/

/-- A run of `c1 ++ c2` splits into a run of `c1` and (if it ended normally) a run of `c2`. -/
theorem execStmts_append_inv {funs : FunEnv (YD O)} :
    ∀ (c1 c2 : Block Op) (V : VEnv (YD O)) st V' st' o,
      ExecStmts (YD O) funs V st (c1 ++ c2) V' st' o →
      (∃ V1 st1, ExecStmts (YD O) funs V st c1 V1 st1 .normal ∧
          ExecStmts (YD O) funs V1 st1 c2 V' st' o) ∨
      (ExecStmts (YD O) funs V st c1 V' st' o ∧ o ≠ .normal) := by
  intro c1
  induction c1 with
  | nil => intro c2 V st V' st' o h; exact Or.inl ⟨V, st, Step.seqNil, h⟩
  | cons s rest ih =>
      intro c2 V st V' st' o h
      cases h with
      | seqCons h1 h2 =>
          rcases ih c2 _ _ _ _ _ h2 with ⟨V1, st1, ha, hb⟩ | ⟨ha, hne⟩
          · exact Or.inl ⟨V1, st1, Step.seqCons h1 ha, hb⟩
          · exact Or.inr ⟨Step.seqCons h1 ha, hne⟩
      | seqStop h1 hne => exact Or.inr ⟨Step.seqStop h1 hne, hne⟩

/-- Runs of `c1` (normal) and `c2` compose. -/
theorem execStmts_append_normal {funs : FunEnv (YD O)} :
    ∀ (c1 c2 : Block Op) (V : VEnv (YD O)) st V1 st1 V' st' o,
      ExecStmts (YD O) funs V st c1 V1 st1 .normal →
      ExecStmts (YD O) funs V1 st1 c2 V' st' o →
      ExecStmts (YD O) funs V st (c1 ++ c2) V' st' o := by
  intro c1
  induction c1 with
  | nil => intro c2 V st V1 st1 V' st' o h1 h2; cases h1; exact h2
  | cons s rest ih =>
      intro c2 V st V1 st1 V' st' o h1 h2
      cases h1 with
      | seqCons ha hb => exact Step.seqCons ha (ih _ _ _ _ _ _ _ _ hb h2)
      | seqStop _ hne => exact absurd rfl hne

/-- A run of `c1` that stops abnormally is a run of `c1 ++ c2`. -/
theorem execStmts_append_stop {funs : FunEnv (YD O)} :
    ∀ (c1 c2 : Block Op) (V : VEnv (YD O)) st V' st' o,
      ExecStmts (YD O) funs V st c1 V' st' o → o ≠ .normal →
      ExecStmts (YD O) funs V st (c1 ++ c2) V' st' o := by
  intro c1
  induction c1 with
  | nil => intro c2 V st V' st' o h hne; cases h; exact absurd rfl hne
  | cons s rest ih =>
      intro c2 V st V' st' o h hne
      cases h with
      | seqCons ha hb => exact Step.seqCons ha (ih _ _ _ _ _ _ hb hne)
      | seqStop ha hne' => exact Step.seqStop ha hne'

/-- **Sequencing.** If `c1` ends in `R`, `c2` maps every normal end of `R` to `Q`, and every
    abnormal end of `R` is in `Q`, then `c1 ++ c2` ends in `Q`. *Used in:* `Prog.holds`,
    `readEvalsK_triple`. -/
theorem Triple.append {funs V st c1 c2} {R Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h1 : Triple O funs V st c1 R)
    (hk : ∀ V1 st1, R V1 st1 .normal → Triple O funs V1 st1 c2 Q)
    (hstop : ∀ V1 st1 o, o ≠ .normal → R V1 st1 o → Q V1 st1 o) :
    Triple O funs V st (c1 ++ c2) Q := by
  refine ⟨?_, ?_⟩
  · intro V' st' o hrun
    rcases execStmts_append_inv c1 c2 V st V' st' o hrun with ⟨V1, st1, ha, hb⟩ | ⟨ha, hne⟩
    · exact (hk _ _ (h1.1 _ _ _ ha)).1 _ _ _ hb
    · exact hstop _ _ _ hne (h1.1 _ _ _ ha)
  · obtain ⟨V1, st1, o1, ha, hr⟩ := h1.2
    by_cases ho : o1 = .normal
    · subst ho
      obtain ⟨V', st', o, hb, hq⟩ := (hk _ _ hr).2
      exact ⟨V', st', o, execStmts_append_normal c1 c2 V st V1 st1 V' st' o ha hb, hq⟩
    · exact ⟨V1, st1, o1, execStmts_append_stop c1 c2 V st V1 st1 o1 ha ho, hstop _ _ _ ho hr⟩

/-! ### The counted loop rule, both halves (SPEC §4 `Triple.forCount`) -/

/-- `IterAll` is monotone in the invariant. -/
theorem LoopRule.IterAll.mono {D : Dialect} [DecidableEq D.Value] {funs : FunEnv D} {c : Expr D.Op}
    {post body : Block D.Op} {I I' : VEnv D → D.State → Prop}
    {Q : VEnv D → D.State → Outcome → Prop} {V : VEnv D} {st : D.State}
    (h : IterAll funs c post body I Q V st) (hI : ∀ V st, I V st → I' V st) :
    IterAll funs c post body I' Q V st := by
  refine ⟨h.condHalt, h.exit, ?_⟩
  intro cv st1 hc hnz Vb stb ob hb
  have h3 := h.iter cv st1 hc hnz Vb stb ob hb
  cases ob with
  | normal => exact fun Vp stp op hp => ⟨fun e => hI _ _ ((h3 _ _ _ hp).1 e), (h3 _ _ _ hp).2⟩
  | «continue» => exact fun Vp stp op hp => ⟨fun e => hI _ _ ((h3 _ _ _ hp).1 e), (h3 _ _ _ hp).2⟩
  | «break» => exact h3
  | «leave» => exact h3
  | halt => exact h3

/-- Existence twin of the loop rule: the index `i` must grow towards `N` on every iteration that
    continues, which is the variant `allRuns_loop` does not need. -/
theorem loop_exists {n : Nat} {funs : FunEnv (YD O)} {c : Expr Op} {post body : Block Op}
    (N : Nat) (Inv : Nat → VEnv (YD O) → EvmState → Prop)
    (Q : VEnv (YD O) → EvmState → Outcome → Prop)
    (hstep : ∀ i Vi sti, Inv i Vi sti →
      wpIter (YD O) (BO O) (C0 O) n funs Vi sti c post body
        (fun Vp stp => i < N ∧ Inv (i + 1) Vp stp) Q) :
    ∀ k i Vi sti, N - i = k → Inv i Vi sti →
      ∃ V' st' o, ExecLoop (YD O) funs Vi sti c post body V' st' o ∧ Q V' st' o := by
  intro k
  refine Nat.strongRecOn k ?_
  intro k ih
  · intro i Vi sti hk hInv
    obtain ⟨r, he, hm⟩ := wpE_ex (hstep i Vi sti hInv)
    cases r with
    | halt st1 => exact ⟨Vi, st1, .halt, Step.loopCondHalt he, hm⟩
    | vals vs st1 =>
      cases vs with
      | nil => exact False.elim hm
      | cons cv vs' =>
        cases vs' with
        | cons v' vs'' => exact False.elim hm
        | nil =>
          by_cases hz : cv = (YD O).zero
          · exact ⟨Vi, st1, .normal, Step.loopDone he hz, hm.1 hz⟩
          · obtain ⟨Vb, stb, ob, hbody, hmb⟩ := wpS_ex (hm.2 hz)
            cases ob with
            | «break» => exact ⟨Vb, stb, .normal, Step.loopBreak he hz hbody, hmb⟩
            | «leave» => exact ⟨Vb, stb, .leave, Step.loopLeave he hz hbody, hmb⟩
            | halt => exact ⟨Vb, stb, .halt, Step.loopBodyHalt he hz hbody, hmb⟩
            | normal =>
                obtain ⟨Vp, stp, op, hpost, hmp⟩ := wpS_ex hmb
                cases op with
                | halt => exact ⟨Vp, stp, .halt,
                    Step.loopPostHalt he hz hbody (Or.inl rfl) hpost, hmp⟩
                | «break» | «continue» | «leave» => exact False.elim hmp
                | normal =>
                    obtain ⟨hiN, hInv'⟩ := hmp
                    obtain ⟨V', st', o, hrec, hQ⟩ :=
                      ih (N - (i + 1)) (by omega) (i + 1) Vp stp rfl hInv'
                    exact ⟨V', st', o, Step.loopStep he hz hbody (Or.inl rfl) hpost hrec, hQ⟩
            | «continue» =>
                obtain ⟨Vp, stp, op, hpost, hmp⟩ := wpS_ex hmb
                cases op with
                | halt => exact ⟨Vp, stp, .halt,
                    Step.loopPostHalt he hz hbody (Or.inr rfl) hpost, hmp⟩
                | «break» | «continue» | «leave» => exact False.elim hmp
                | normal =>
                    obtain ⟨hiN, hInv'⟩ := hmp
                    obtain ⟨V', st', o, hrec, hQ⟩ :=
                      ih (N - (i + 1)) (by omega) (i + 1) Vp stp rfl hInv'
                    exact ⟨V', st', o, Step.loopStep he hz hbody (Or.inr rfl) hpost hrec, hQ⟩

/-- **The counted loop rule (SPEC §4 `Triple.forCount`), both halves.** `init` and ONE iteration
    are `wp` goals for `wp_run`; the invariant is indexed by the iteration count `i`, and an
    iteration that continues must have `i < N`. After a normal exit the continuation is a `Triple`
    of the statements after the loop, wrapped in `Hold`. A halt inside the loop ends in `Q`. -/
theorem Triple.for_cons (n : Nat) {funs V st init c post body rest}
    {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (N : Nat) (Inv : Nat → VEnv (YD O) → EvmState → Prop)
    (hinit : wpSS (YD O) (BO O) (C0 O) n (hoist (YD O) init :: funs) V st init
        fun Vi sti oi => oi = .normal ∧ Inv 0 Vi sti)
    (hstep : ∀ i Vi sti, Inv i Vi sti →
      wpIter (YD O) (BO O) (C0 O) n (hoist (YD O) init :: funs) Vi sti c post body
        (fun Vp stp => i < N ∧ Inv (i + 1) Vp stp)
        (fun Vend stend o =>
          match o with
          | .normal => Hold (Triple O funs (restore V Vend) stend rest Q)
          | _ => Q (restore V Vend) stend o)) :
    Triple O funs V st (.forLoop init c post body :: rest) Q := by
  let Q' : VEnv (YD O) → EvmState → Outcome → Prop := fun Vend stend o =>
    match o with
    | .normal => Hold (Triple O funs (restore V Vend) stend rest Q)
    | _ => Q (restore V Vend) stend o
  have hall : ∀ Vi sti, (∃ i, Inv i Vi sti) →
      ∀ V' st' o, ExecLoop (YD O) (hoist (YD O) init :: funs) Vi sti c post body V' st' o →
        Q' V' st' o :=
    allRuns_loop (fun V st => ∃ i, Inv i V st) Q' (fun V st ⟨i, hi⟩ =>
      (iterAll_of_wp (YD O) (BO O) (C0 O) (BO_sound O) (Cnone_sound _) (hstep i V st hi)).mono
        (fun _ _ h => ⟨i + 1, h.2⟩))
  refine ⟨?_, ?_⟩
  · intro V' st' o hrun
    cases hrun with
    | seqCons h1 h2 =>
        cases h1 with
        | forLoop hi hl =>
            have hI := wpSS_all hinit _ _ _ hi
            exact (hall _ _ ⟨0, hI.2⟩ _ _ _ hl).elim.1 _ _ _ h2
    | seqStop h1 hne =>
        cases h1 with
        | forLoop hi hl =>
            have hI := wpSS_all hinit _ _ _ hi
            have hk := hall _ _ ⟨0, hI.2⟩ _ _ _ hl
            cases o <;> first | exact absurd rfl hne | exact hk
        | forInitHalt hi => exact absurd (wpSS_all hinit _ _ _ hi).1 (by decide)
  · obtain ⟨Vi, sti, oi, hi, ho, hI⟩ := wpSS_ex hinit
    subst ho
    obtain ⟨Vend, stend, o, hl, hq⟩ := loop_exists N Inv Q' hstep _ 0 Vi sti rfl hI
    cases o with
    | normal =>
        obtain ⟨V', st', o', h2, hq'⟩ := hq.elim.2
        exact ⟨V', st', o', Step.seqCons (Step.forLoop hi hl) h2, hq'⟩
    | «break» => exact ⟨_, _, _, Step.seqStop (Step.forLoop hi hl) (by decide), hq⟩
    | «continue» => exact ⟨_, _, _, Step.seqStop (Step.forLoop hi hl) (by decide), hq⟩
    | «leave» => exact ⟨_, _, _, Step.seqStop (Step.forLoop hi hl) (by decide), hq⟩
    | halt => exact ⟨_, _, _, Step.seqStop (Step.forLoop hi hl) (by decide), hq⟩

end
end Proto
