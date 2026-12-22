import Midfall.Proofs.Yul.Expr
import Midfall.Spec.Shell

/-!
# Midfall.Proofs.Lowering.Shell.Rules: runs that return `true`, one statement at a time

## Purpose
The contract accepts a call when some run halts returning the ABI word `true`. This file gives, for
each kind of statement solc's shell is made of, what that says about the rest of the program. The
rules are equivalences and name the exact state reached, so the walk of the shell
(`Midfall.Proofs.Lowering.Shell.Walk`) needs nothing about the code it runs through. Layer: the
lowering proofs (SPEC §3, §12).

## Main definitions
* `ReturnsTrue st`: the state is halted, returning the 32 bytes of the ABI word `true`.
* `AccK funs V st ss K`: some run of the statements `ss` returns `true`, or ends normally in
  variables and a state that satisfy `K`.
* `Ex`, `Exs`: an expression (an argument list) evaluates to exactly one value and does not change
  the state.
* `AExpr.plain V e`: `e` reads calldata, the calldata's size and variables bound in `V` only.

## Main statements
* `AExpr.ex`: a plain expression evaluates to its meaning and leaves the state as it is.
* `accK_nil`, `accK_cons`, `accK_append`, `accK_let`, `accK_letMload`, `accK_mstore`, `accK_block`,
  `accK_cond`, `accK_guard`, `accK_switch`, `accK_halt`, `accK_revert`: the rules.
* `accK_returnWord`: storing a word and returning it accepts exactly when the word is 1.

## Proof strategy
Inversion of the big-step judgement for one direction, its rules for the other. All hold for any
answers of external calls and any gas report: the statements treated here use neither.

## Assumptions
None.

## Not covered
Runs that revert or return another value than `true`: the rules say when a run is accepted, not how
a call that is not accepted ends.

## References
SPEC §12 (the shell). Vendored semantics: `vendor/yul-semantics/YulSemantics/BigStep.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Lowering
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul

/-- The state is halted, returning the 32 bytes of the ABI word `true`. -/
def ReturnsTrue (st : EvmState) : Prop := st.halted = some (.ret, Midfall.Spec.abiTrue)

section
variable {c : ExternalCalls} {g : ExternalGas}

/-- **Some run of the statements returns `true`, or ends normally where `K` holds.** With `K` the
    same assertion about what follows, this is acceptance of the whole program. -/
def AccK (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (ss : List (Stmt EVM.Op))
    (K : VEnv (DG c g) → EvmState → Prop) : Prop :=
  (∃ V' st', Step (DG c g) funs V st (.stmts ss) (.sres V' st' .halt) ∧ ReturnsTrue st') ∨
    ∃ V' st', Step (DG c g) funs V st (.stmts ss) (.sres V' st' .normal) ∧ K V' st'

/-! ### Expressions that do not change the state -/

/-- The expression evaluates to exactly `v` and leaves the state as it is. -/
def Ex (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (e : Expr EVM.Op) (v : U256) :
    Prop := ∀ r, EvalExpr (DG c g) funs V st e r ↔ r = .vals [v] st

/-- The argument list evaluates to exactly `vs` and leaves the state as it is. -/
def Exs (funs : FunEnv (DG c g)) (V : VEnv (DG c g)) (st : EvmState) (es : List (Expr EVM.Op))
    (vs : List U256) : Prop := ∀ r, EvalArgs (DG c g) funs V st es r ↔ r = .vals vs st

variable {funs : FunEnv (DG c g)} {V : VEnv (DG c g)} {st : EvmState}

/-- A literal. -/
theorem Ex.lit (l : Literal) : Ex funs V st (.lit l) (litValue l) :=
  fun _ => ⟨fun h => by cases h; rfl, fun h => h ▸ Step.lit⟩

/-- A bound variable. -/
theorem Ex.var {x : String} {v : U256} (h : look V x = some v) : Ex funs V st (.var x) v := by
  refine fun r => ⟨fun hr => ?_, fun h' => h' ▸ Step.var h⟩
  cases hr with
  | var h' => rw [show VEnv.get V x = look V x from rfl, h] at h'; cases h'; rfl

/-- No argument. -/
theorem Exs.nil : Exs funs V st [] [] :=
  fun _ => ⟨fun h => by cases h; rfl, fun h => h ▸ Step.argsNil⟩

/-- One more argument. -/
theorem Exs.cons {e : Expr EVM.Op} {es : List (Expr EVM.Op)} {v : U256} {vs : List U256}
    (he : Ex funs V st e v) (hes : Exs funs V st es vs) : Exs funs V st (e :: es) (v :: vs) := by
  refine fun r => ⟨fun hr => ?_, fun h => h ▸ Step.argsCons ((hes _).2 rfl) ((he _).2 rfl)⟩
  cases hr with
  | argsCons h1 h2 => cases (hes _).1 h1; cases (he _).1 h2; rfl
  | argsRestHalt h1 => cases (hes _).1 h1
  | argsHeadHalt h1 h2 => cases (hes _).1 h1; cases (he _).1 h2

/-- A built-in that returns one value and leaves the state as it is. -/
theorem Ex.builtin {op : EVM.Op} {args : List (Expr EVM.Op)} {vs : List U256} {v : U256}
    (ha : Exs funs V st args vs) (hl : isLocal op = true)
    (hs : stepOp op vs st = some (.ok [v] st)) : Ex funs V st (.builtin op args) v := by
  refine fun r => ⟨fun hr => ?_, fun h => h ▸ Step.builtinOk ((ha _).2 rfl)
    ((builtin_local hl _ _ _).2 hs)⟩
  cases hr with
  | builtinOk h1 h2 =>
      cases (ha _).1 h1
      have h2 := (builtin_local hl _ _ _).1 h2
      rw [hs] at h2; cases h2; rfl
  | builtinHalt h1 h2 =>
      cases (ha _).1 h1
      have h2 := (builtin_local hl _ _ _).1 h2
      rw [hs] at h2; cases h2
  | builtinArgsHalt h1 => cases (ha _).1 h1

/-- **A plain expression**: literals, variables bound in `V`, calldata words, the calldata's size,
    and the unary and binary operators on them. It does not read memory, so its evaluation leaves
    even the count of active memory words as it is. -/
def _root_.Midfall.Ir.AExpr.plain (V : Vars) : AExpr → Bool
  | .lit _ | .cdsize => true
  | .var x => (look V x).isSome
  | .cd a | .op1 _ a => a.plain V
  | .op2 _ a b => a.plain V && b.plain V
  | _ => false

/-- **A plain expression evaluates to its meaning and leaves the state as it is.** The store is
    not read. Used for every test of the shell. -/
theorem _root_.Midfall.Ir.AExpr.ex (σ : Store) : ∀ e : AExpr, e.plain V = true →
    Ex funs V st e.toYul (e.eval st.env V σ) := by
  -- Strategy: induction on `e`, one rule per constructor.
  intro e
  induction e with
  | lit n => intro _; exact Ex.lit _
  | cdsize => intro _; exact Ex.builtin Exs.nil rfl rfl
  | var x =>
      intro h
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp h
      simp only [AExpr.toYul, AExpr.eval, hv, Option.getD_some]
      exact Ex.var hv
  | cd a iha => intro h; exact Ex.builtin (Exs.cons (iha h) Exs.nil) rfl rfl
  | op1 o a iha =>
      intro h
      have hs := Op1.step o (a.eval st.env V σ) st
      exact Ex.builtin (Exs.cons (iha h) Exs.nil) hs.1 hs.2
  | op2 o a b iha ihb =>
      intro h
      simp only [AExpr.plain, Bool.and_eq_true] at h
      have hs := Op2.step o (a.eval st.env V σ) (b.eval st.env V σ) st
      exact Ex.builtin (Exs.cons (iha h.1) (Exs.cons (ihb h.2) Exs.nil)) hs.1 hs.2
  | _ => intro h; cases h

/-! ### Statements -/

variable {K : VEnv (DG c g) → EvmState → Prop} {ss : List (Stmt EVM.Op)}

/-- The assertion about what follows matters only up to equivalence. -/
theorem accK_congr {K' : VEnv (DG c g) → EvmState → Prop} (h : ∀ V' st', K V' st' ↔ K' V' st') :
    AccK funs V st ss K ↔ AccK funs V st ss K' := by
  simp only [AccK, h]

/-- No statement left. -/
theorem accK_nil : AccK funs V st [] K ↔ K V st := by
  constructor
  · rintro (⟨V', st', h, _⟩ | ⟨V', st', h, hk⟩)
    · cases h
    · cases h; exact hk
  · exact fun h => Or.inr ⟨V, st, Step.seqNil, h⟩

/-- **The first statement, then the rest.** -/
theorem accK_cons {s : Stmt EVM.Op} : AccK funs V st (s :: ss) K ↔
    (∃ V' st', Step (DG c g) funs V st (.stmt s) (.sres V' st' .halt) ∧ ReturnsTrue st') ∨
      ∃ V' st', Step (DG c g) funs V st (.stmt s) (.sres V' st' .normal) ∧
        AccK funs V' st' ss K := by
  constructor
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
    · cases h with
      | seqCons h1 h2 => exact Or.inr ⟨_, _, h1, Or.inl ⟨_, _, h2, ht⟩⟩
      | seqStop h1 _ => exact Or.inl ⟨_, _, h1, ht⟩
    · cases h with
      | seqCons h1 h2 => exact Or.inr ⟨_, _, h1, Or.inr ⟨_, _, h2, hk⟩⟩
      | seqStop h1 hne => exact absurd rfl hne
  · rintro (⟨V', st', h, ht⟩ | ⟨V1, st1, h1, ⟨V', st', h2, ht⟩ | ⟨V', st', h2, hk⟩⟩)
    · exact Or.inl ⟨V', st', Step.seqStop h (by decide), ht⟩
    · exact Or.inl ⟨V', st', Step.seqCons h1 h2, ht⟩
    · exact Or.inr ⟨V', st', Step.seqCons h1 h2, hk⟩

/-- **A statement that always ends normally in one state.** Used for `let` and `mstore`. -/
theorem accK_step {s : Stmt EVM.Op} {V1 : VEnv (DG c g)} {st1 : EvmState}
    (h : ∀ r, Step (DG c g) funs V st (.stmt s) r ↔ r = .sres V1 st1 .normal) :
    AccK funs V st (s :: ss) K ↔ AccK funs V1 st1 ss K := by
  rw [accK_cons]
  constructor
  · rintro (⟨V', st', h', _⟩ | ⟨V', st', h', hk⟩)
    · cases (h _).1 h'
    · cases (h _).1 h'; exact hk
  · exact fun hk => Or.inr ⟨V1, st1, (h _).2 rfl, hk⟩

/-- **A list split in two.** -/
theorem accK_append (a b : List (Stmt EVM.Op)) :
    ∀ (V : VEnv (DG c g)) (st : EvmState), AccK funs V st (a ++ b) K ↔
      AccK funs V st a fun V' st' => AccK funs V' st' b K := by
  induction a with
  | nil => exact fun V st => (accK_nil (K := fun V' st' => AccK funs V' st' b K)).symm
  | cons s a ih =>
      intro V st
      rw [List.cons_append, accK_cons, accK_cons]
      simp only [ih]

/-- `let x := e`, where `e` evaluates to exactly `v` and leads to the state `st1` (the state itself
    for an `Ex`; an `mload` also counts the memory words it reads). -/
theorem accK_let {x : String} {e : Expr EVM.Op} {v : U256} {st1 : EvmState}
    (he : ∀ r, EvalExpr (DG c g) funs V st e r ↔ r = .vals [v] st1) :
    AccK funs V st (.letDecl [x] (some e) :: ss) K ↔ AccK funs ((x, v) :: V) st1 ss K := by
  refine accK_step fun r => ⟨fun h => ?_, fun h => h ▸ Step.letVal ((he _).2 rfl) rfl⟩
  cases h with
  | letVal h1 _ => cases (he _).1 h1; rfl
  | letHalt h1 => cases (he _).1 h1

/-- **A block**: its statements run with the block's own functions in scope; what follows sees the
    outer variables. -/
theorem accK_block {b : List (Stmt EVM.Op)} : AccK funs V st (.block b :: ss) K ↔
    AccK (hoist (DG c g) b :: funs) V st b fun V' st' => AccK funs (restore V V') st' ss K := by
  rw [accK_cons]
  constructor
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
    · cases h with | block h => exact Or.inl ⟨_, _, h, ht⟩
    · cases h with | block h => exact Or.inr ⟨_, _, h, hk⟩
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
    · exact Or.inl ⟨_, _, Step.block h, ht⟩
    · exact Or.inr ⟨_, _, Step.block h, hk⟩

/-- `if e { b }`. -/
theorem accK_cond {e : Expr EVM.Op} {b : List (Stmt EVM.Op)} {v : U256} (he : Ex funs V st e v) :
    AccK funs V st (.cond e b :: ss) K ↔
      if v = 0 then AccK funs V st ss K else AccK funs V st (.block b :: ss) K := by
  rw [accK_cons]
  by_cases hv : v = 0
  · rw [ite_eq_left hv]
    constructor
    · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
      · cases h with
        | ifTrue h1 h2 _ => cases (he _).1 h1; exact absurd hv h2
        | ifHalt h1 => cases (he _).1 h1
      · cases h with
        | ifTrue h1 h2 _ => cases (he _).1 h1; exact absurd hv h2
        | ifFalse h1 _ => cases (he _).1 h1; exact hk
    · exact fun hk => Or.inr ⟨V, st, Step.ifFalse ((he _).2 rfl) hv, hk⟩
  · rw [ite_eq_right hv, accK_cons]
    constructor
    · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
      · cases h with
        | ifTrue h1 _ h3 => cases (he _).1 h1; exact Or.inl ⟨_, _, h3, ht⟩
        | ifHalt h1 => cases (he _).1 h1
      · cases h with
        | ifTrue h1 _ h3 => cases (he _).1 h1; exact Or.inr ⟨_, _, h3, hk⟩
        | ifFalse h1 h2 => cases (he _).1 h1; exact absurd h2 hv
    · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
      · exact Or.inl ⟨_, _, Step.ifTrue ((he _).2 rfl) hv h, ht⟩
      · exact Or.inr ⟨_, _, Step.ifTrue ((he _).2 rfl) hv h, hk⟩

/-- `switch e …`: the selected block. -/
theorem accK_switch {e : Expr EVM.Op} {cs : List (Literal × Block EVM.Op)}
    {d : Option (Block EVM.Op)} {v : U256} (he : Ex funs V st e v) :
    AccK funs V st (.switch e cs d :: ss) K ↔
      AccK funs V st (.block (selectSwitch (DG c g) v cs d) :: ss) K := by
  rw [accK_cons, accK_cons]
  constructor
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
    · cases h with
      | switchExec h1 h2 => cases (he _).1 h1; exact Or.inl ⟨_, _, h2, ht⟩
      | switchHalt h1 => cases (he _).1 h1
    · cases h with
      | switchExec h1 h2 => cases (he _).1 h1; exact Or.inr ⟨_, _, h2, hk⟩
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, hk⟩)
    · exact Or.inl ⟨_, _, Step.switchExec ((he _).2 rfl) h, ht⟩
    · exact Or.inr ⟨_, _, Step.switchExec ((he _).2 rfl) h, hk⟩

/-- **A halting built-in as a statement** halts in one state. Used by `accK_halt`. -/
theorem step_halt {op : EVM.Op} {args : List (Expr EVM.Op)} {vs : List U256} {st1 : EvmState}
    (ha : Exs funs V st args vs) (hl : isLocal op = true)
    (hs : stepOp op vs st = some (.halt st1)) (r : _) :
    Step (DG c g) funs V st (.stmt (.exprStmt (.builtin op args))) r ↔ r = .sres V st1 .halt := by
  refine ⟨fun h => ?_, fun h => h ▸ Step.exprStmtHalt (Step.builtinHalt ((ha _).2 rfl)
    ((builtin_local hl _ _ _).2 hs))⟩
  cases h with
  | exprStmt h =>
      cases h with
      | builtinOk h1 h2 =>
          cases (ha _).1 h1
          have h2 := (builtin_local hl _ _ _).1 h2
          rw [hs] at h2; cases h2
  | exprStmtHalt h =>
      cases h with
      | builtinHalt h1 h2 =>
          cases (ha _).1 h1
          have h2 := (builtin_local hl _ _ _).1 h2
          rw [hs] at h2; cases h2; rfl
      | builtinArgsHalt h1 => cases (ha _).1 h1

/-- **A halting built-in, then anything**: nothing after it runs, so acceptance is that the halted
    state returns `true`. -/
theorem accK_halt {op : EVM.Op} {args : List (Expr EVM.Op)} {vs : List U256} {st1 : EvmState}
    (ha : Exs funs V st args vs) (hl : isLocal op = true)
    (hs : stepOp op vs st = some (.halt st1)) :
    AccK funs V st (.exprStmt (.builtin op args) :: ss) K ↔ ReturnsTrue st1 := by
  rw [accK_cons]
  constructor
  · rintro (⟨V', st', h, ht⟩ | ⟨V', st', h, _⟩)
    · cases (step_halt ha hl hs _).1 h; exact ht
    · cases (step_halt ha hl hs _).1 h
  · exact fun ht => Or.inl ⟨V, st1, (step_halt ha hl hs _).2 rfl, ht⟩

/-- **`{ revert(0, 0) }`** halts without returning `true`. Used for the body of a guard whose
    condition reads memory (`Midfall.Proofs.Lowering.Shell.Blocks`). -/
theorem step_revertBlock {V' : VEnv (DG c g)} {st' : EvmState} {o : Outcome}
    (h : Step (DG c g) funs V st (.stmt (.block [revertYul])) (.sres V' st' o)) :
    o = .halt ∧ ¬ ReturnsTrue st' := by
  have key := fun r => (step_halt (c := c) (g := g) (funs := [] :: funs) (V := V) (st := st)
    (Exs.cons (Ex.lit (.number 0)) (Exs.cons (Ex.lit (.number 0)) Exs.nil)) (op := .revert) rfl
    rfl r).1
  cases h with
  | block h =>
      cases h with
      | seqCons h1 _ => cases key _ h1
      | seqStop h1 _ => cases key _ h1; exact ⟨rfl, fun h => by cases h⟩

/-- `revert(0, 0)` never accepts. -/
theorem accK_revert : ¬ AccK funs V st (revertYul :: ss) K := by
  rw [revertYul, accK_halt (Exs.cons (Ex.lit _) (Exs.cons (Ex.lit _) Exs.nil)) rfl rfl]
  intro h; cases h

/-- **`if e { revert(0, 0) }`**: acceptance needs `e` to be 0. -/
theorem accK_guard {e : Expr EVM.Op} {v : U256} (he : Ex funs V st e v) :
    AccK funs V st (.cond e [revertYul] :: ss) K ↔ v = 0 ∧ AccK funs V st ss K := by
  rw [accK_cond he]
  by_cases hv : v = 0
  · simp [hv]
  · simp only [hv, ite_false, false_and, iff_false]
    rw [accK_block]
    exact accK_revert

/-- `let x := mload(p)`. -/
theorem accK_letMload {x : String} {a : Expr EVM.Op} {p : U256} (ha : Ex funs V st a p) :
    AccK funs V st (.letDecl [x] (some (.builtin .mload [a])) :: ss) K ↔
      AccK funs ((x, loadWord st.memory p.toNat) :: V) (touchMemory st p.toNat 32) ss K := by
  have ha := Exs.cons ha Exs.nil
  refine accK_let fun r => ⟨fun h => ?_, fun h => h ▸ Step.builtinOk ((ha _).2 rfl)
    ((builtin_local rfl _ _ _).2 rfl)⟩
  cases h with
  | builtinOk h1 h2 =>
      cases (ha _).1 h1
      cases (builtin_local rfl _ _ _).1 h2; rfl
  | builtinHalt h1 h2 =>
      cases (ha _).1 h1
      cases (builtin_local rfl _ _ _).1 h2
  | builtinArgsHalt h1 => cases (ha _).1 h1

/-- `mstore(p, v)`. -/
theorem accK_mstore {a b : Expr EVM.Op} {p v : U256} (ha : Ex funs V st a p)
    (hb : Ex funs V st b v) :
    AccK funs V st (.exprStmt (.builtin .mstore [a, b]) :: ss) K ↔
      AccK funs V { touchMemory st p.toNat 32 with memory := storeWord st.memory p.toNat v } ss
        K := by
  have hab := Exs.cons ha (Exs.cons hb Exs.nil)
  refine accK_step fun r => ⟨fun h => ?_, fun h => h ▸ Step.exprStmt (Step.builtinOk
    ((hab _).2 rfl) ((builtin_local rfl _ _ _).2 rfl))⟩
  cases h with
  | exprStmt h =>
      cases h with
      | builtinOk h1 h2 =>
          cases (hab _).1 h1
          cases (builtin_local rfl _ _ _).1 h2; rfl
  | exprStmtHalt h =>
      cases h with
      | builtinHalt h1 h2 =>
          cases (hab _).1 h1
          cases (builtin_local rfl _ _ _).1 h2
      | builtinArgsHalt h1 => cases (hab _).1 h1

/-- **`mstore(p, v)  return(p, 32)`**, with `p` and `v` plain: acceptance is that `v` is 1. -/
theorem accK_returnWord {a b : AExpr} (ha : a.plain V = true) (hb : b.plain V = true) :
    AccK funs V st (.exprStmt (.builtin .mstore [a.toYul, b.toYul]) ::
      .exprStmt (.builtin .ret [a.toYul, .lit (.number 32)]) :: ss) K ↔
        b.eval st.env V (fun _ => 0) = 1 := by
  rw [accK_mstore (AExpr.ex (fun _ => 0) a ha) (AExpr.ex (fun _ => 0) b hb),
    accK_halt (Exs.cons (AExpr.ex (fun _ => 0) a ha) (Exs.cons (Ex.lit _) Exs.nil)) rfl rfl]
  show some (_, readBytes (storeWord _ _ _) (a.eval st.env V fun _ => 0).toNat 32) =
    some (_, Bytes.wordBytes 1) ↔ _
  rw [Bytes.readBytes_word, Word.loadWord_storeWord_same]
  exact ⟨fun h => Bytes.wordBytes_inj (Prod.mk.inj (Option.some.inj h)).2, fun h => by rw [h]⟩

end
end Midfall.Proofs.Lowering
