import Midfall.Ir.Layout
import Midfall.Proofs.Yul.Word

/-!
# Midfall.Proofs.Yul.Run: the run judgement and its big-step rules

## Purpose
The Yul layer of the lowering proofs (SPEC §4). Every rule here is about the vendored big-step
judgement `Step` of the open EVM dialect `DG c g`, for an arbitrary call relation `c` and gas oracle
`g`. The judgement `TT` says: every run ends in `Q`, and a run ending in `Q` exists. Code that
issues no external call and never reads `gas()` only uses built-ins whose relation is the graph of
the executable `stepOp`, so both halves hold whatever `c` and `g` are; this file is where that is
established, once.

## Main definitions
* `Bridge.Dialect`, `DG c g`: the dialect (no contract creation).
* `TT funs V st k Q`: the run judgement on any code class `k` of `Step`.
* `EOk`, `AOk`: an expression (argument list) has exactly one value, from every state `Same` as an
  anchor, ending `Same` as the anchor. `ERes`: an expression's results satisfy a predicate.
* `isLocal`: the built-ins interpreted by `stepOp`.

## Main statements
* `builtin_local`: for a local built-in the open relation is the graph of `stepOp`.
* Expression rules `EOk.lit`, `EOk.var`, `AOk.nil`, `AOk.cons`, `EOk.builtin`, `ERes.call`.
* Statement rules `TT.single`, `TT.append`, `TT.block`, `TT.letE`, `TT.let0`, `TT.assign1`,
  `TT.exprBuiltin`, `TT.cond`, `TT.leave`, `TT.letCall`, `TT.assignCall`, `TT.exprCall`,
  `TT.forLoop`, `TT.loopN`.

## Proof strategy
Direct reasoning on `Step`: the all-runs half by inversion (`cases` on the derivation), the
existence half by building the derivation. No weakest-precondition engine and no fuel. The loop rule
is strong induction on `N - i`, both halves at once.

## Assumptions
None. No hypothesis on `c` or `g`: the code these rules are used on contains no `call`-family
built-in, no `create`, and no `gas()` (`isLocal`), except the two precompile-call shapes, whose
rules are in `Midfall.Proofs.Yul.CallRun`.

## References
SPEC §4 (the run judgement); vendored `YulSemantics.BigStep`. Transcribed from prototype round 4a,
`Proto/Code/Run.lean`, and round 1, `Proto/Engine/Bridge.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- The EVM dialect with call relation `calls`, gas oracle `gas`, and no contract creation. -/
@[reducible] def Bridge.Dialect (calls : ExternalCalls) (gas : ExternalGas) :
    YulSemantics.Dialect :=
  evmWithExternal calls ExternalCreates.none gas



/-- The open EVM dialect at call relation `c` and gas oracle `g` (no contract creation). -/
abbrev DG (c : ExternalCalls) (g : ExternalGas) : Dialect := Bridge.Dialect c g

/-- The built-ins interpreted by the executable `stepOp` in the open dialect: all but the call and
    create families and `gas()`. -/
def isLocal : EVM.Op → Bool
  | .call | .callcode | .delegatecall | .staticcall | .create | .create2 | .gas => false
  | _ => true

/-- **For a local built-in the open relation is the graph of `stepOp`**, whatever `c` and `g`. *Used
    in:* every built-in rule below. -/
theorem builtin_local {c : ExternalCalls} {g : ExternalGas} {op : EVM.Op} (h : isLocal op = true)
    (args : List U256) (st : EvmState) (r : BuiltinResult U256 EvmState) :
    (DG c g).Builtin op args st r ↔ stepOp op args st = some r := by
  cases op <;> first | exact Iff.rfl | exact absurd h (by decide)

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- **The triple** on a code class `k` of the judgement (`.stmts`, `.stmt`, `.loop`): every run ends
    in `Q`, and a run ending in `Q` exists. -/
def TT (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (k : YulSemantics.Code EVM.Op)
    (Q : VEnv (DG c g) → EvmState → Outcome → Prop) : Prop :=
  (∀ V' st' o, Step (DG c g) funs V st k (.sres V' st' o) → Q V' st' o) ∧
  ∃ V' st' o, Step (DG c g) funs V st k (.sres V' st' o) ∧ Q V' st' o

/-- Weaken the post-condition. -/
theorem TT.conseq {funs : FunEnv (DG c g)} {V st k} {Q Q' : VEnv (DG c g) → EvmState → Outcome →
    Prop}
    (h : TT funs V st k Q) (hQ : ∀ V' st' o, Q V' st' o → Q' V' st' o) : TT funs V st k Q' :=
  ⟨fun _ _ _ hr => hQ _ _ _ (h.1 _ _ _ hr),
   let ⟨_, _, _, hr, hq⟩ := h.2; ⟨_, _, _, hr, hQ _ _ _ hq⟩⟩

/-! ### Expressions -/

/-- The expression `e` has exactly the value `v`: from every state `Same` as the anchor `st0`, every
    evaluation gives `[v]` in a state `Same` as `st0`, and one exists. -/
def EOk (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st0 : EvmState) (e : Expr EVM.Op) (v : U256) :
    Prop :=
  ∀ st, Same st0 st →
    (∀ r, EvalExpr (DG c g) funs V st e r → ∃ st', r = .vals [v] st' ∧ Same st0 st') ∧
    ∃ st', EvalExpr (DG c g) funs V st e (.vals [v] st') ∧ Same st0 st'

/-- The argument list `es` has exactly the values `vs` (as `EOk`). -/
def AOk (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st0 : EvmState) (es : List (Expr EVM.Op))
    (vs : List U256) : Prop :=
  ∀ st, Same st0 st →
    (∀ r, EvalArgs (DG c g) funs V st es r → ∃ st', r = .vals vs st' ∧ Same st0 st') ∧
    ∃ st', EvalArgs (DG c g) funs V st es (.vals vs st') ∧ Same st0 st'

/-- A number literal. -/
theorem EOk.lit (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st0 : EvmState) (n : Nat) :
    EOk funs V st0 (.lit (.number n)) (BitVec.ofNat 256 n) := by
  intro st hs
  exact ⟨fun r h => by cases h; exact ⟨st, rfl, hs⟩, ⟨st, Step.lit, hs⟩⟩

/-- A bound variable. -/
theorem EOk.var (funs : FunEnv (DG c g)) {V : VEnv (DG c g)} (st0 : EvmState) {x : String}
    {v : U256} (h : look V x = some v) : EOk funs V st0 (.var x) v := by
  intro st hs
  refine ⟨fun r hr => ?_, ⟨st, Step.var h, hs⟩⟩
  cases hr with
  | var h' => rw [show VEnv.get V x = look V x from rfl, h] at h'; cases h'; exact ⟨st, rfl, hs⟩

/-- The empty argument list. -/
theorem AOk.nil (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st0 : EvmState) :
    AOk funs V st0 [] [] := by
  intro st hs
  exact ⟨fun r h => by cases h; exact ⟨st, rfl, hs⟩, ⟨st, Step.argsNil, hs⟩⟩

/-- A non-empty argument list (the tail is evaluated first, Yul's right-to-left order). -/
theorem AOk.cons {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st0 : EvmState} {e : Expr EVM.Op}
    {es : List (Expr EVM.Op)} {v : U256} {vs : List U256}
    (he : EOk funs V st0 e v) (hes : AOk funs V st0 es vs) : AOk funs V st0 (e :: es) (v :: vs) :=
        by
  intro st hs
  refine ⟨fun r hr => ?_, ?_⟩
  · cases hr with
    | argsCons h1 h2 =>
        obtain ⟨st1, h, hs1⟩ := (hes st hs).1 _ h1
        cases h
        obtain ⟨st2, h', hs2⟩ := (he _ hs1).1 _ h2
        cases h'
        exact ⟨_, rfl, hs2⟩
    | argsRestHalt h1 => obtain ⟨_, h, _⟩ := (hes st hs).1 _ h1; cases h
    | argsHeadHalt h1 h2 =>
        obtain ⟨st1, h, hs1⟩ := (hes st hs).1 _ h1
        cases h
        obtain ⟨_, h', _⟩ := (he _ hs1).1 _ h2
        cases h'
  · obtain ⟨st1, h1, hs1⟩ := (hes st hs).2
    obtain ⟨st2, h2, hs2⟩ := (he _ hs1).2
    exact ⟨st2, Step.argsCons h1 h2, hs2⟩

/-- A built-in whose relation, from every state `Same` as the anchor, has exactly one result, `[v]`
    in a state `Same` as the anchor. -/
theorem EOk.builtin {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st0 : EvmState} {op : EVM.Op}
    {args : List (Expr EVM.Op)} {vs : List U256} {v : U256} (ha : AOk funs V st0 args vs)
    (hop : ∀ st, Same st0 st → ∃ st', (∀ r, (DG c g).Builtin op vs st r ↔ r = .ok [v] st') ∧
      Same st0 st') :
    EOk funs V st0 (.builtin op args) v := by
  intro st hs
  refine ⟨fun r hr => ?_, ?_⟩
  · cases hr with
    | builtinOk h1 h2 =>
        obtain ⟨st1, h, hs1⟩ := (ha st hs).1 _ h1
        cases h
        obtain ⟨st2, hb, hs2⟩ := hop _ hs1
        cases (hb _).1 h2
        exact ⟨_, rfl, hs2⟩
    | builtinHalt h1 h2 =>
        obtain ⟨st1, h, hs1⟩ := (ha st hs).1 _ h1
        cases h
        obtain ⟨st2, hb, _⟩ := hop _ hs1
        cases (hb _).1 h2
    | builtinArgsHalt h1 => obtain ⟨_, h, _⟩ := (ha st hs).1 _ h1; cases h
  · obtain ⟨st1, h1, hs1⟩ := (ha st hs).2
    obtain ⟨st2, hb, hs2⟩ := hop _ hs1
    exact ⟨st2, Step.builtinOk h1 ((hb _).2 rfl), hs2⟩

/-- The results of an expression (values or a halt) satisfy `Rv` / `H`, and one result exists. -/
def ERes (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st0 : EvmState) (e : Expr EVM.Op)
    (Rv : List U256 → EvmState → Prop) (H : EvmState → Prop) : Prop :=
  (∀ r, EvalExpr (DG c g) funs V st0 e r →
    match r with | .vals vs st' => Rv vs st' | .halt st' => H st') ∧
  ∃ r, EvalExpr (DG c g) funs V st0 e r ∧
    match r with | .vals vs st' => Rv vs st' | .halt st' => H st'

/-- **Call of a user function.** If the arguments have values `vs`, the name resolves to `decl` with
    matching arity, and the body, run as a block in the definition-site environment with parameters
    bound and results zeroed, ends normally or by `leave` in `Rv` of the result values, or halts in
    `H` (and never breaks or continues), then the call expression's results satisfy `Rv`/`H`. -/
theorem ERes.call {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st0 : EvmState} {f : String}
    {args : List (Expr EVM.Op)} {vs : List U256} {decl : FDecl (DG c g)} {cenv : FunEnv (DG c g)}
    {Rv : List U256 → EvmState → Prop} {H : EvmState → Prop}
    (ha : AOk funs V st0 args vs) (hl : lookupFun funs f = some (decl, cenv))
    (hlen : vs.length = decl.params.length)
    (hb : ∀ st1, Same st0 st1 →
      TT cenv (decl.params.zip vs ++ bindZeros (DG c g) decl.rets) st1 (.stmt (.block decl.body))
        (fun Vend st2 o => match o with
          | .normal | .leave => Rv (decl.rets.map fun r => (VEnv.get Vend r).getD (DG c g).zero) st2
          | .halt => H st2
          | _ => False)) :
    ERes funs V st0 (.call f args) Rv H := by
  refine ⟨fun r hr => ?_, ?_⟩
  · cases hr with
    | callOk h1 h2 h3 h4 h5 =>
        obtain ⟨st1, h, hs1⟩ := (ha st0 (Same.refl _)).1 _ h1
        cases h
        rw [hl] at h2; cases h2
        have := (hb _ hs1).1 _ _ _ h4
        rcases h5 with rfl | rfl <;> exact this
    | callHalt h1 h2 h3 h4 =>
        obtain ⟨st1, h, hs1⟩ := (ha st0 (Same.refl _)).1 _ h1
        cases h
        rw [hl] at h2; cases h2
        exact (hb _ hs1).1 _ _ _ h4
    | callArgsHalt h1 => obtain ⟨_, h, _⟩ := (ha st0 (Same.refl _)).1 _ h1; cases h
  · obtain ⟨st1, h1, hs1⟩ := (ha st0 (Same.refl _)).2
    obtain ⟨Vend, st2, o, h4, hq⟩ := (hb _ hs1).2
    cases o with
    | normal => exact ⟨_, Step.callOk h1 hl hlen h4 (Or.inl rfl), hq⟩
    | «leave» => exact ⟨_, Step.callOk h1 hl hlen h4 (Or.inr rfl), hq⟩
    | halt => exact ⟨_, Step.callHalt h1 hl hlen h4, hq⟩
    | «break» => exact hq.elim
    | «continue» => exact hq.elim

/-! ### Statements and statement lists -/

/-- The empty list ends normally where it started. -/
theorem TT.nil {funs : FunEnv (DG c g)} {V st} {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (h : Q V st .normal) : TT funs V st (.stmts []) Q :=
  ⟨fun V' st' o hr => by cases hr; exact h, ⟨V, st, .normal, Step.seqNil, h⟩⟩

/-- A one-statement list behaves as the statement. -/
theorem TT.single {funs : FunEnv (DG c g)} {V st} {s : Stmt EVM.Op}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (h : TT funs V st (.stmt s) Q) :
    TT funs V st (.stmts [s]) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | seqCons h1 h2 => cases h2; exact h.1 _ _ _ h1
    | seqStop h1 _ => exact h.1 _ _ _ h1
  · obtain ⟨V', st', o, hr, hq⟩ := h.2
    by_cases ho : o = .normal
    · subst ho; exact ⟨V', st', _, Step.seqCons hr Step.seqNil, hq⟩
    · exact ⟨V', st', o, Step.seqStop hr ho, hq⟩

/-- A run of `c1 ++ c2` splits into a run of `c1` and, if that ended normally, one of `c2`. -/
theorem stmts_append_inv {funs : FunEnv (DG c g)} :
    ∀ (c1 c2 : Block EVM.Op) (V : VEnv (DG c g)) st V' st' o,
      ExecStmts (DG c g) funs V st (c1 ++ c2) V' st' o →
      (∃ V1 st1, ExecStmts (DG c g) funs V st c1 V1 st1 .normal ∧
          ExecStmts (DG c g) funs V1 st1 c2 V' st' o) ∨
      (ExecStmts (DG c g) funs V st c1 V' st' o ∧ o ≠ .normal) := by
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
theorem stmts_append_normal {funs : FunEnv (DG c g)} :
    ∀ (c1 c2 : Block EVM.Op) (V : VEnv (DG c g)) st V1 st1 V' st' o,
      ExecStmts (DG c g) funs V st c1 V1 st1 .normal →
      ExecStmts (DG c g) funs V1 st1 c2 V' st' o →
      ExecStmts (DG c g) funs V st (c1 ++ c2) V' st' o := by
  intro c1
  induction c1 with
  | nil => intro c2 V st V1 st1 V' st' o h1 h2; cases h1; exact h2
  | cons s rest ih =>
      intro c2 V st V1 st1 V' st' o h1 h2
      cases h1 with
      | seqCons ha hb => exact Step.seqCons ha (ih _ _ _ _ _ _ _ _ hb h2)
      | seqStop _ hne => exact absurd rfl hne

/-- A run of `c1` that stops abnormally is a run of `c1 ++ c2`. -/
theorem stmts_append_stop {funs : FunEnv (DG c g)} :
    ∀ (c1 c2 : Block EVM.Op) (V : VEnv (DG c g)) st V' st' o,
      ExecStmts (DG c g) funs V st c1 V' st' o → o ≠ .normal →
      ExecStmts (DG c g) funs V st (c1 ++ c2) V' st' o := by
  intro c1
  induction c1 with
  | nil => intro c2 V st V' st' o h hne; cases h; exact absurd rfl hne
  | cons s rest ih =>
      intro c2 V st V' st' o h hne
      cases h with
      | seqCons ha hb => exact Step.seqCons ha (ih _ _ _ _ _ _ hb hne)
      | seqStop ha hne' => exact Step.seqStop ha hne'

/-- **Sequencing.** `c1` ends in `R`; every normal end of `R` continues with a triple of `c2`; every
    abnormal end of `R` is in `Q`. -/
theorem TT.append {funs : FunEnv (DG c g)} {V st} {c1 c2 : Block EVM.Op}
    {R Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (h1 : TT funs V st (.stmts c1) R)
    (hk : ∀ V1 st1, R V1 st1 .normal → TT funs V1 st1 (.stmts c2) Q)
    (hstop : ∀ V1 st1 o, o ≠ .normal → R V1 st1 o → Q V1 st1 o) :
    TT funs V st (.stmts (c1 ++ c2)) Q := by
  refine ⟨fun V' st' o hrun => ?_, ?_⟩
  · rcases stmts_append_inv c1 c2 V st V' st' o hrun with ⟨V1, st1, ha, hb⟩ | ⟨ha, hne⟩
    · exact (hk _ _ (h1.1 _ _ _ ha)).1 _ _ _ hb
    · exact hstop _ _ _ hne (h1.1 _ _ _ ha)
  · obtain ⟨V1, st1, o1, ha, hr⟩ := h1.2
    by_cases ho : o1 = .normal
    · subst ho
      obtain ⟨V', st', o, hb, hq⟩ := (hk _ _ hr).2
      exact ⟨V', st', o, stmts_append_normal c1 c2 V st V1 st1 V' st' o ha hb, hq⟩
    · exact ⟨V1, st1, o1, stmts_append_stop c1 c2 V st V1 st1 o1 ha ho, hstop _ _ _ ho hr⟩

/-- A block: its body runs in the hoisted scope, the caller sees the restored environment. -/
theorem TT.block {funs : FunEnv (DG c g)} {V st} {body : Block EVM.Op}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (h : TT (hoist (DG c g) body :: funs) V st (.stmts body) fun Vb stb o => Q (restore V Vb) stb
        o) :
    TT funs V st (.stmt (.block body)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with | block hb => exact h.1 _ _ _ hb
  · obtain ⟨Vb, stb, o, hb, hq⟩ := h.2
    exact ⟨_, _, _, Step.block hb, hq⟩

/-- `let x := e`, `e` with exactly the value `v`. -/
theorem TT.letE {funs : FunEnv (DG c g)} {V st} {x : String} {e : Expr EVM.Op} {v : U256}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : EOk funs V st e v)
    (hQ : ∀ st', Same st st' → Q ((x, v) :: V) st' .normal) :
    TT funs V st (.stmt (.letDecl [x] (some e))) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | letVal h1 _ =>
        obtain ⟨st1, h, hs⟩ := (he st (Same.refl _)).1 _ h1
        cases h; exact hQ _ hs
    | letHalt h1 => obtain ⟨_, h, _⟩ := (he st (Same.refl _)).1 _ h1; cases h
  · obtain ⟨st1, h1, hs⟩ := (he st (Same.refl _)).2
    exact ⟨_, _, _, Step.letVal h1 rfl, hQ _ hs⟩

/-- `let x`, without a value: `x` gets 0 and the machine state is unchanged. -/
theorem TT.let0 {funs : FunEnv (DG c g)} {V st} {x : String}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (hQ : Q ((x, 0) :: V) st .normal) :
    TT funs V st (.stmt (.letDecl [x] none)) Q := by
  refine ⟨fun V' st' o hr => ?_, _, _, _, Step.letZero, hQ⟩
  cases hr with | letZero => exact hQ

/-- `VEnv.set` is `vset`. -/
theorem venv_set_eq (V : VEnv (DG c g)) (x : String) (v : U256) : VEnv.set V x v = vset V x v := by
  induction V with
  | nil => rfl
  | cons p V ih => obtain ⟨y, w⟩ := p; simp only [VEnv.set, vset, ih]

/-- `x := e`, `e` with exactly the value `v`. -/
theorem TT.assign1 {funs : FunEnv (DG c g)} {V st} {x : String} {e : Expr EVM.Op} {v : U256}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : EOk funs V st e v)
    (hQ : ∀ st', Same st st' → Q (vset V x v) st' .normal) :
    TT funs V st (.stmt (.assign [x] e)) Q := by
  have hs : ∀ (vs : List U256), vs = [v] → VEnv.setMany V [x] vs = vset V x v := by
    rintro _ rfl; simp [VEnv.setMany, venv_set_eq]
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | assignVal h1 _ =>
        obtain ⟨st1, h, hs1⟩ := (he st (Same.refl _)).1 _ h1
        cases h; rw [hs _ rfl]; exact hQ _ hs1
    | assignHalt h1 => obtain ⟨_, h, _⟩ := (he st (Same.refl _)).1 _ h1; cases h
  · obtain ⟨st1, h1, hs1⟩ := (he st (Same.refl _)).2
    exact ⟨_, _, _, Step.assignVal h1 rfl, by rw [hs _ rfl]; exact hQ _ hs1⟩

/-- An effect built-in as a statement (`mstore`, `calldatacopy`, `mcopy`, `revert`): the arguments
    have values `vs`; from every state `Same` as the start, the built-in has exactly one result
    `f st1`, which either returns no value (normal end) or halts. -/
theorem TT.exprBuiltin {funs : FunEnv (DG c g)} {V st} {op : EVM.Op} {args : List (Expr EVM.Op)}
    {vs : List U256} {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (ha : AOk funs V st args vs) (f : EvmState → BuiltinResult U256 EvmState)
    (hop : ∀ st1, Same st st1 → ∀ r, (DG c g).Builtin op vs st1 r ↔ r = f st1)
    (hQ : ∀ st1, Same st st1 → match f st1 with
      | .ok [] st2 => Q V st2 .normal
      | .ok _ _ => False
      | .halt st2 => Q V st2 .halt) :
    TT funs V st (.stmt (.exprStmt (.builtin op args))) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | exprStmt h0 =>
        cases h0 with
        | builtinOk h1 h2 =>
            obtain ⟨st1, h, hs1⟩ := (ha st (Same.refl _)).1 _ h1
            cases h
            have := hQ _ hs1
            rw [← (hop _ hs1 _).1 h2] at this
            exact this
    | exprStmtHalt h0 =>
        cases h0 with
        | builtinHalt h1 h2 =>
            obtain ⟨st1, h, hs1⟩ := (ha st (Same.refl _)).1 _ h1
            cases h
            have := hQ _ hs1
            rw [← (hop _ hs1 _).1 h2] at this
            exact this
        | builtinArgsHalt h1 => obtain ⟨_, h, _⟩ := (ha st (Same.refl _)).1 _ h1; cases h
  · obtain ⟨st1, h1, hs1⟩ := (ha st (Same.refl _)).2
    have hq := hQ st1 hs1
    have hb := (hop _ hs1 (f st1)).2 rfl
    revert hq hb
    cases f st1 with
    | ok rets st2 =>
        cases rets with
        | nil => intro hq hb; exact ⟨_, _, _, Step.exprStmt (Step.builtinOk h1 hb), hq⟩
        | cons _ _ => intro hq _; exact hq.elim
    | halt st2 => intro hq hb; exact ⟨_, _, _, Step.exprStmtHalt (Step.builtinHalt h1 hb), hq⟩

/-- `if c { body }`: `c` has exactly the value `v`; if `v ≠ 0` the body block runs. -/
theorem TT.cond {funs : FunEnv (DG c g)} {V st} {ce : Expr EVM.Op} {body : Block EVM.Op} {v : U256}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : EOk funs V st ce v)
    (h1 : v ≠ 0 → ∀ st1, Same st st1 → TT funs V st1 (.stmt (.block body)) Q)
    (h0 : v = 0 → ∀ st1, Same st st1 → Q V st1 .normal) :
    TT funs V st (.stmt (.cond ce body)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | ifTrue hc hnz hb =>
        obtain ⟨st1, h, hs⟩ := (he st (Same.refl _)).1 _ hc
        cases h; exact (h1 hnz _ hs).1 _ _ _ hb
    | ifFalse hc hz =>
        obtain ⟨st1, h, hs⟩ := (he st (Same.refl _)).1 _ hc
        cases h; exact h0 hz _ hs
    | ifHalt hc => obtain ⟨_, h, _⟩ := (he st (Same.refl _)).1 _ hc; cases h
  · obtain ⟨st1, hc, hs⟩ := (he st (Same.refl _)).2
    by_cases hz : v = 0
    · exact ⟨_, _, _, Step.ifFalse hc hz, h0 hz _ hs⟩
    · obtain ⟨V', st', o, hb, hq⟩ := (h1 hz _ hs).2
      exact ⟨_, _, _, Step.ifTrue hc hz hb, hq⟩

/-- `leave`. -/
theorem TT.leave {funs : FunEnv (DG c g)} {V st} {Q : VEnv (DG c g) → EvmState → Outcome → Prop}
    (h : Q V st .leave) : TT funs V st (.stmt .leave) Q :=
  ⟨fun V' st' o hr => by cases hr; exact h, ⟨_, _, _, Step.leave, h⟩⟩

/-- `let xs := f(args)`: the call's results satisfy `Rv` (as many values as names) or halt. -/
theorem TT.letCall {funs : FunEnv (DG c g)} {V st} {xs : List String} {e : Expr EVM.Op}
    {Rv : List U256 → EvmState → Prop} {H : EvmState → Prop}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : ERes funs V st e Rv H)
    (hv : ∀ vs st', Rv vs st' → vs.length = xs.length ∧ Q (xs.zip vs ++ V) st' .normal)
    (hh : ∀ st', H st' → Q V st' .halt) :
    TT funs V st (.stmt (.letDecl xs (some e))) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | letVal h1 _ => exact (hv _ _ (he.1 _ h1)).2
    | letHalt h1 => exact hh _ (he.1 _ h1)
  · obtain ⟨r, h1, hq⟩ := he.2
    cases r with
    | vals vs st' => exact ⟨_, _, _, Step.letVal h1 (hv _ _ hq).1, (hv _ _ hq).2⟩
    | halt st' => exact ⟨_, _, _, Step.letHalt h1, hh _ hq⟩

/-- `xs := f(args)`. -/
theorem TT.assignCall {funs : FunEnv (DG c g)} {V st} {xs : List String} {e : Expr EVM.Op}
    {Rv : List U256 → EvmState → Prop} {H : EvmState → Prop}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : ERes funs V st e Rv H)
    (hv : ∀ vs st', Rv vs st' → vs.length = xs.length ∧ Q (VEnv.setMany V xs vs) st' .normal)
    (hh : ∀ st', H st' → Q V st' .halt) :
    TT funs V st (.stmt (.assign xs e)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | assignVal h1 _ => exact (hv _ _ (he.1 _ h1)).2
    | assignHalt h1 => exact hh _ (he.1 _ h1)
  · obtain ⟨r, h1, hq⟩ := he.2
    cases r with
    | vals vs st' => exact ⟨_, _, _, Step.assignVal h1 (hv _ _ hq).1, (hv _ _ hq).2⟩
    | halt st' => exact ⟨_, _, _, Step.assignHalt h1, hh _ hq⟩

/-- `f(args)` as a statement (no results). -/
theorem TT.exprCall {funs : FunEnv (DG c g)} {V st} {e : Expr EVM.Op}
    {Rv : List U256 → EvmState → Prop} {H : EvmState → Prop}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (he : ERes funs V st e Rv H)
    (hv : ∀ vs st', Rv vs st' → vs = [] ∧ Q V st' .normal)
    (hh : ∀ st', H st' → Q V st' .halt) :
    TT funs V st (.stmt (.exprStmt e)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | exprStmt h1 => exact (hv _ _ (he.1 _ h1)).2
    | exprStmtHalt h1 => exact hh _ (he.1 _ h1)
  · obtain ⟨r, h1, hq⟩ := he.2
    cases r with
    | vals vs st' =>
        obtain ⟨rfl, hq'⟩ := hv _ _ hq
        exact ⟨_, _, _, Step.exprStmt h1, hq'⟩
    | halt st' => exact ⟨_, _, _, Step.exprStmtHalt h1, hh _ hq⟩

/-! ### Loops -/

/-- **`for { init } c { post } { body }`.** `init` runs in the loop's scope and ends normally in `P`
    or halts in `Q`; from every `P` state the iteration (`.loop`) ends in `Q` after the final
    `restore`. -/
theorem TT.forLoop {funs : FunEnv (DG c g)} {V st} {init post body : Block EVM.Op} {ce : Expr
    EVM.Op}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (P : VEnv (DG c g) → EvmState → Prop)
    (hinit : TT (hoist (DG c g) init :: funs) V st (.stmts init)
      (fun Vi sti oi => (oi = .normal ∧ P Vi sti) ∨ (oi = .halt ∧ Q (restore V Vi) sti .halt)))
    (hloop : ∀ Vi sti, P Vi sti →
      TT (hoist (DG c g) init :: funs) Vi sti (.loop ce post body) fun Ve ste o => Q (restore V Ve)
          ste o) :
    TT funs V st (.stmt (.forLoop init ce post body)) Q := by
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | forLoop hi hl =>
        rcases hinit.1 _ _ _ hi with ⟨_, hp⟩ | ⟨h, _⟩
        · exact (hloop _ _ hp).1 _ _ _ hl
        · cases h
    | forInitHalt hi =>
        rcases hinit.1 _ _ _ hi with ⟨h, _⟩ | ⟨_, hq⟩
        · cases h
        · exact hq
  · obtain ⟨Vi, sti, oi, hi, hq⟩ := hinit.2
    rcases hq with ⟨rfl, hp⟩ | ⟨rfl, hq⟩
    · obtain ⟨Ve, ste, o, hl, hq'⟩ := (hloop _ _ hp).2
      exact ⟨_, _, _, Step.forLoop hi hl, hq'⟩
    · exact ⟨_, _, _, Step.forInitHalt hi, hq⟩

/-- **Counted iteration.** An invariant indexed by the iteration `i`; at each head the condition has
    exactly a value that is non-zero iff `i < N`; the body block ends normally in `R i`, or
    leaves/halts in `Q`; from `R i` the post block ends normally in `Inv (i+1)` or halts in `Q`; the
    exit is in `Q`. Then every run of the iteration from `Inv i` ends in `Q`, and one does. *Proof:*
    strong induction on `N - i`, both halves; inversion of the `.loop` rules. -/
theorem TT.loopN {funs : FunEnv (DG c g)} {ce : Expr EVM.Op} {post body : Block EVM.Op}
    {Q : VEnv (DG c g) → EvmState → Outcome → Prop} (N : Nat)
    (Inv : Nat → VEnv (DG c g) → EvmState → Prop) (R : Nat → VEnv (DG c g) → EvmState → Prop)
    (hcond : ∀ i Vi sti, Inv i Vi sti → ∃ b, EOk funs Vi sti ce b ∧ (b ≠ 0 ↔ i < N))
    (hsame : ∀ i Vi sti sti', Inv i Vi sti → Same sti sti' → Inv i Vi sti')
    (hbody : ∀ i Vi sti, i < N → Inv i Vi sti →
      TT funs Vi sti (.stmt (.block body)) (fun Vb stb ob => match ob with
        | .normal => R i Vb stb
        | .halt => Q Vb stb .halt
        | .leave => Q Vb stb .leave
        | _ => False))
    (hpost : ∀ i Vb stb, i < N → R i Vb stb →
      TT funs Vb stb (.stmt (.block post)) (fun Vp stp op => match op with
        | .normal => Inv (i + 1) Vp stp
        | .halt => Q Vp stp .halt
        | _ => False))
    (hexit : ∀ i Vi sti, Inv i Vi sti → ¬ i < N → Q Vi sti .normal) :
    ∀ i Vi sti, Inv i Vi sti → TT funs Vi sti (.loop ce post body) Q := by
  -- Strategy: strong induction on `k = N - i`. At the head the condition's value `b` is exact;
  -- `b = 0` is the exit; otherwise `i < N`, the body and post rules give the next head at `i+1`.
  suffices H : ∀ k i Vi sti, N - i = k → Inv i Vi sti → TT funs Vi sti (.loop ce post body) Q from
    fun i Vi sti h => H _ i Vi sti rfl h
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
  intro i Vi sti hk hI
  obtain ⟨b, hb, hbi⟩ := hcond i Vi sti hI
  refine ⟨fun V' st' o hr => ?_, ?_⟩
  · cases hr with
    | loopDone hc hz =>
        obtain ⟨st1, h, hs⟩ := (hb sti (Same.refl _)).1 _ hc
        cases h
        exact hexit i Vi _ (hsame _ _ _ _ hI hs) (fun hlt => hbi.2 hlt hz)
    | loopCondHalt hc => obtain ⟨_, h, _⟩ := (hb sti (Same.refl _)).1 _ hc; cases h
    | loopStep hc hnz hbd hob hp hl =>
        obtain ⟨st1, h, hs⟩ := (hb sti (Same.refl _)).1 _ hc
        cases h
        have hlt := hbi.1 hnz
        have hR := (hbody i Vi _ hlt (hsame _ _ _ _ hI hs)).1 _ _ _ hbd
        rcases hob with rfl | rfl
        · have hI' := (hpost i _ _ hlt hR).1 _ _ _ hp
          exact (ih (N - (i + 1)) (by omega) (i + 1) _ _ rfl hI').1 _ _ _ hl
        · exact hR.elim
    | loopPostHalt hc hnz hbd hob hp =>
        obtain ⟨st1, h, hs⟩ := (hb sti (Same.refl _)).1 _ hc
        cases h
        have hlt := hbi.1 hnz
        have hR := (hbody i Vi _ hlt (hsame _ _ _ _ hI hs)).1 _ _ _ hbd
        rcases hob with rfl | rfl
        · exact (hpost i _ _ hlt hR).1 _ _ _ hp
        · exact hR.elim
    | loopBreak hc hnz hbd =>
        obtain ⟨st1, h, hs⟩ := (hb sti (Same.refl _)).1 _ hc
        cases h
        exact ((hbody i Vi _ (hbi.1 hnz) (hsame _ _ _ _ hI hs)).1 _ _ _ hbd).elim
    | loopLeave hc hnz hbd =>
        obtain ⟨st1, h, hs⟩ := (hb sti (Same.refl _)).1 _ hc
        cases h
        exact (hbody i Vi _ (hbi.1 hnz) (hsame _ _ _ _ hI hs)).1 _ _ _ hbd
    | loopBodyHalt hc hnz hbd =>
        obtain ⟨st1, h, hs⟩ := (hb sti (Same.refl _)).1 _ hc
        cases h
        exact (hbody i Vi _ (hbi.1 hnz) (hsame _ _ _ _ hI hs)).1 _ _ _ hbd
  · obtain ⟨st1, hc, hs⟩ := (hb sti (Same.refl _)).2
    by_cases hz : b = 0
    · exact ⟨_, _, _, Step.loopDone hc hz,
        hexit i Vi _ (hsame _ _ _ _ hI hs) (fun hlt => hbi.2 hlt hz)⟩
    · have hlt := hbi.1 hz
      obtain ⟨Vb, stb, ob, hbd, hR⟩ := (hbody i Vi _ hlt (hsame _ _ _ _ hI hs)).2
      cases ob with
      | normal =>
          obtain ⟨Vp, stp, op, hp, hI'⟩ := (hpost i _ _ hlt hR).2
          cases op with
          | normal =>
              obtain ⟨V', st', o, hl, hq⟩ := (ih (N - (i + 1)) (by omega) (i + 1) _ _ rfl hI').2
              exact ⟨_, _, _, Step.loopStep hc hz hbd (Or.inl rfl) hp hl, hq⟩
          | halt => exact ⟨_, _, _, Step.loopPostHalt hc hz hbd (Or.inl rfl) hp, hI'⟩
          | «break» | «continue» | «leave» => exact hI'.elim
      | halt => exact ⟨_, _, _, Step.loopBodyHalt hc hz hbd, hR⟩
      | «leave» => exact ⟨_, _, _, Step.loopLeave hc hz hbd, hR⟩
      | «break» | «continue» => exact hR.elim

end
end Midfall.Proofs.Yul
