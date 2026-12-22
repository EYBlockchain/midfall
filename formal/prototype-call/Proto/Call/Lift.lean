import Proto.Call.Spec

/-!
# Proto.Call.Lift: code without external calls runs the same in every world

## Purpose
SPEC §3.3 step 2, first bullet: "code that makes no external call runs the same in every world.
That is one lemma on the syntax, so every such construct gets the rule for free from its ordinary
contract." This file is that lemma, and the rule it gives. Layer: Code (SPEC §3).

## Main definitions
* `extOp`: the built-ins whose meaning the world decides: the five call/create ops and `gas`.
* `NoExt.expr`, `NoExt.block`, …, `NoExt.code`: no such built-in occurs, and no user function is
  called (a Boolean function on the Yul tree, so a concrete block is checked by `rfl`).
* `castE`, `castR`: a result of one Bridge dialect read in another (the types differ only in the
  dialect index).

## Main statements
* `lift`: a derivation of `Step` in the Bridge dialect at `(c1, g1)` for code with `NoExt` is a
  derivation in the Bridge dialect at `(c2, g2)`, under any function environment.
* `CSpec.holdsMF_of_noExt`: a block whose code has `NoExt` and whose meaning has no sites gets
  its may-fail contract from its ordinary contract.

## Proof strategy
`lift`: one induction on the `Step` derivation, generalising the function environment of the
target dialect (it is never consulted: `NoExt` forbids user-function calls). Every rule is
rebuilt by the same rule; the three built-in rules use `builtin_transfer` (a non-external op is
`stepOp` in every Bridge dialect, by definition); the three call rules are impossible.
`holdsMF_of_noExt`: a may-fail run is, by `lift`, an ordinary run, which the all-runs half of the
ordinary `Triple` describes; the meaning does not depend on the choice of failing sites, so any
choice witnesses the existential.

## Assumptions
None.

## Not covered (what the general version needs)
* User-function calls. The real contract calls Yul helpers (`scalar_inv`, `batch_invert`, …).
  The general lemma needs a relation between the two function environments (same declarations,
  bodies with `NoExt`) preserved by `hoist` and `lookupFun`; about 40 more lines. Here `NoExt`
  forbids `.call` and the function environment is free.
* Helpers that DO call a precompile are not lifted; they get their own may-fail proof, as the call
  block of `Proto.Call.CallBlock` does.

## References
SPEC §3.3 step 2. Vendored `Step`, `builtinWithExternal` (`YulSemantics/BigStep.lean`,
`YulSemantics/Dialect/EVMExec.lean`).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- The built-ins whose result the world decides: external calls, creations and `gas()`. -/
def extOp : Op → Bool
  | .call | .callcode | .delegatecall | .staticcall | .create | .create2 | .gas => true
  | _ => false

namespace NoExt

mutual
/-- The expression has no external built-in and no user-function call. -/
def expr : Expr Op → Bool
  | .lit _ => true
  | .var _ => true
  | .builtin op args => !extOp op && exprs args
  | .call _ _ => false
/-- Every expression of the list has `NoExt.expr`. -/
def exprs : List (Expr Op) → Bool
  | [] => true
  | e :: es => expr e && exprs es
end

mutual
/-- The statement has no external built-in and no user-function call. A function definition is
    accepted whatever its body: with no call, a body is never run. -/
def stmt : Stmt Op → Bool
  | .block b => block b
  | .funDef .. => true
  | .letDecl _ none => true
  | .letDecl _ (some e) => expr e
  | .assign _ e => expr e
  | .cond c b => expr c && block b
  | .switch c cs d => expr c && cases cs && opt d
  | .forLoop i c p b => block i && expr c && block p && block b
  | .exprStmt e => expr e
  | .break | .continue | .leave => true
/-- Every statement of the block has `NoExt.stmt`. -/
def block : List (Stmt Op) → Bool
  | [] => true
  | s :: ss => stmt s && block ss
/-- Every case body has `NoExt.block`. -/
def cases : List (Literal × List (Stmt Op)) → Bool
  | [] => true
  | (_, b) :: cs => block b && cases cs
/-- The default body, if any, has `NoExt.block`. -/
def opt : Option (List (Stmt Op)) → Bool
  | none => true
  | some b => block b
end

/-- `NoExt` for each of the five code classes of the `Step` judgement. -/
def code : Code Op → Bool
  | .expr e => expr e
  | .args es => exprs es
  | .stmt s => stmt s
  | .stmts ss => block ss
  | .loop c p b => expr c && block p && block b

/-- A case of a list with `NoExt.cases` has a body with `NoExt.block`. -/
theorem cases_mem : ∀ {cs : List (Literal × List (Stmt Op))} {p : Literal × List (Stmt Op)},
    cases cs = true → p ∈ cs → block p.2 = true
  | [], _, _, hp => absurd hp (List.not_mem_nil)
  | (l, b) :: cs, p, h, hp => by
      simp only [cases, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hp with rfl | hp
      · exact h.1
      · exact cases_mem h.2 hp

/-- The body `switch` selects has `NoExt` when every case and the default have it. -/
theorem select {c : ExternalCalls} {g : ExternalGas} (cv : U256)
    (cs : List (Literal × List (Stmt Op))) (d : Option (List (Stmt Op)))
    (hcs : cases cs = true) (hd : opt d = true) :
    block (selectSwitch (Bridge.Dialect c g) cv cs d) = true := by
  unfold selectSwitch
  split
  · next p hp => exact cases_mem hcs (List.mem_of_find?_eq_some hp)
  · cases d with
    | none => rfl
    | some b => exact hd

end NoExt

section
variable {c1 c2 : ExternalCalls} {g1 g2 : ExternalGas}

/-- An expression result of the Bridge dialect at `(c1, g1)`, read at `(c2, g2)`. -/
def castE : EResult (Bridge.Dialect c1 g1) → EResult (Bridge.Dialect c2 g2)
  | .vals vs st => .vals vs st
  | .halt st => .halt st

/-- A `Step` result of the Bridge dialect at `(c1, g1)`, read at `(c2, g2)`. -/
def castR : Res (Bridge.Dialect c1 g1) → Res (Bridge.Dialect c2 g2)
  | .eres r => .eres (castE r)
  | .sres V st o => .sres V st o

/-- Updating a variable does not depend on the dialect. -/
theorem set_cast (V : List (String × U256)) (x : String) (v : U256) :
    VEnv.set (D := Bridge.Dialect c1 g1) V x v = VEnv.set (D := Bridge.Dialect c2 g2) V x v := by
  induction V with
  | nil => rfl
  | cons p V ih =>
      obtain ⟨y, w⟩ := p
      simp only [VEnv.set]
      split
      · rfl
      · rw [ih]

/-- Updating several variables does not depend on the dialect. -/
theorem setMany_cast (V : List (String × U256)) (xs : List String) (vs : List U256) :
    VEnv.setMany (D := Bridge.Dialect c1 g1) V xs vs = VEnv.setMany (D := Bridge.Dialect c2 g2) V xs vs := by
  unfold VEnv.setMany
  generalize xs.zip vs = l
  induction l generalizing V with
  | nil => rfl
  | cons p l ih => simp only [List.foldl_cons]; rw [set_cast, ih]

/-- One step of `switch` selection, in a Bridge dialect. -/
theorem selectSwitch_cons (c : ExternalCalls) (g : ExternalGas) (cv : U256)
    (p : Literal × List (Stmt Op)) (cs : List (Literal × List (Stmt Op))) (d : Option (List (Stmt Op))) :
    selectSwitch (Bridge.Dialect c g) cv (p :: cs) d =
      if cv = litValue p.1 then p.2 else selectSwitch (Bridge.Dialect c g) cv cs d := by
  unfold selectSwitch; rw [List.find?_cons]; by_cases h : cv = litValue p.1 <;> simp [h]

/-- The body `switch` selects does not depend on the dialect. Not provable by `rfl`: the
    matcher `selectSwitch.match_1` takes the dialect as an argument. -/
theorem selectSwitch_cast (cv : U256) (cs : List (Literal × List (Stmt Op))) (d : Option (List (Stmt Op))) :
    selectSwitch (Bridge.Dialect c1 g1) cv cs d = selectSwitch (Bridge.Dialect c2 g2) cv cs d := by
  induction cs with
  | nil => rfl
  | cons p cs ih => rw [selectSwitch_cons, selectSwitch_cons, ih]

/-- A non-external built-in has the same results in every Bridge dialect: both are `stepOp`.
    *Used in:* the three built-in cases of `lift`. -/
theorem builtin_transfer {op : Op} (h : extOp op = false) {args : List U256} {st : EvmState}
    {r : BuiltinResult U256 EvmState} (hr : (Bridge.Dialect c1 g1).Builtin op args st r) :
    (Bridge.Dialect c2 g2).Builtin op args st r := by
  cases op <;> first | exact hr | simp [extOp] at h

/-- **Lifting.** A run of code with `NoExt`, in the Bridge dialect at any call relation `c1` and
    gas oracle `g1`, is a run of the same code, with the same result, at any other `c2`, `g2` and
    under any function environment.
    * Hypothesis `NoExt.code code`: without it the lemma is false (a `staticcall` answered by
      `c1` need not be permitted by `c2`; `gas()` may report a word `g2` forbids).
    * Does not say: anything about code that calls a user function (excluded by `NoExt`).
    * Used in: `CSpec.holdsMF_of_noExt`, hence for every call-free block and the final verdict
      code of the toy program. -/
theorem lift {funs : FunEnv (Bridge.Dialect c1 g1)} {V : VEnv (Bridge.Dialect c1 g1)}
    {st : EvmState} {code : Code Op} {r : Res (Bridge.Dialect c1 g1)}
    (h : Step (Bridge.Dialect c1 g1) funs V st code r) :
    NoExt.code code = true → ∀ funs2 : FunEnv (Bridge.Dialect c2 g2),
      Step (Bridge.Dialect c2 g2) funs2 V st code (castR r) := by
  -- Strategy: induction on `h`; in each case rebuild the same rule in the target dialect from the
  -- induction hypotheses, whose `NoExt` premise is a conjunct of the current one.
  induction h with
  | lit => intro _ f; dsimp only [castR, castE]; exact Step.lit
  | var hx => intro _ f; dsimp only [castR, castE]; exact Step.var hx
  | builtinOk _ hb ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.expr, Bool.and_eq_true, Bool.not_eq_true'] at hn
      exact Step.builtinOk (ih hn.2 f) (builtin_transfer hn.1 hb)
  | builtinHalt _ hb ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.expr, Bool.and_eq_true, Bool.not_eq_true'] at hn
      exact Step.builtinHalt (ih hn.2 f) (builtin_transfer hn.1 hb)
  | builtinArgsHalt _ ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.expr, Bool.and_eq_true] at hn
      exact Step.builtinArgsHalt (ih hn.2 f)
  | callOk => intro hn; simp [NoExt.code, NoExt.expr] at hn
  | callHalt => intro hn; simp [NoExt.code, NoExt.expr] at hn
  | callArgsHalt => intro hn; simp [NoExt.code, NoExt.expr] at hn
  | argsNil => intro _ f; dsimp only [castR, castE]; exact Step.argsNil
  | argsCons _ _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.exprs, Bool.and_eq_true] at hn
      exact Step.argsCons (ih1 hn.2 f) (ih2 hn.1 f)
  | argsRestHalt _ ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.exprs, Bool.and_eq_true] at hn
      exact Step.argsRestHalt (ih hn.2 f)
  | argsHeadHalt _ _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.exprs, Bool.and_eq_true] at hn
      exact Step.argsHeadHalt (ih1 hn.2 f) (ih2 hn.1 f)
  | funDef => intro _ f; dsimp only [castR, castE]; exact Step.funDef
  | @block _ _ _ body _ _ _ _ ih =>
      intro hn f
      dsimp only [castR, castE]
      exact Step.block (ih hn (hoist _ body :: f))
  | letZero => intro _ f; dsimp only [castR, castE]; exact Step.letZero
  | letVal _ hl ih => intro hn f; dsimp only [castR, castE]; exact Step.letVal (ih hn f) hl
  | letHalt _ ih => intro hn f; dsimp only [castR, castE]; exact Step.letHalt (ih hn f)
  | assignVal _ hl ih =>
      intro hn f; dsimp only [castR, castE]; rw [setMany_cast (c2 := c2) (g2 := g2)]
      exact Step.assignVal (ih hn f) hl
  | assignHalt _ ih => intro hn f; dsimp only [castR, castE]; exact Step.assignHalt (ih hn f)
  | exprStmt _ ih => intro hn f; dsimp only [castR, castE]; exact Step.exprStmt (ih hn f)
  | exprStmtHalt _ ih => intro hn f; dsimp only [castR, castE]; exact Step.exprStmtHalt (ih hn f)
  | ifTrue _ hnz _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      exact Step.ifTrue (ih1 hn.1 f) hnz (ih2 hn.2 f)
  | ifFalse _ hz ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      exact Step.ifFalse (ih hn.1 f) hz
  | ifHalt _ ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      exact Step.ifHalt (ih hn.1 f)
  | @switchExec _ _ _ _ _ _ cv _ _ _ _ _ _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      have h2 := ih2 (NoExt.select cv _ _ hn.1.2 hn.2) f
      dsimp only [castR] at h2
      rw [selectSwitch_cast (c2 := c2) (g2 := g2)] at h2
      exact Step.switchExec (ih1 hn.1.1 f) h2
  | switchHalt _ ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      exact Step.switchHalt (ih hn.1.1 f)
  | @forLoop _ _ _ init _ _ _ _ _ _ _ _ _ _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      exact Step.forLoop (ih1 hn.1.1.1 (hoist _ init :: f))
        (ih2 (by simp [NoExt.code, hn]) (hoist _ init :: f))
  | @forInitHalt _ _ _ init _ _ _ _ _ _ ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.stmt, Bool.and_eq_true] at hn
      exact Step.forInitHalt (ih hn.1.1.1 (hoist _ init :: f))
  | «break» => intro _ f; dsimp only [castR, castE]; exact Step.break
  | «continue» => intro _ f; dsimp only [castR, castE]; exact Step.continue
  | «leave» => intro _ f; dsimp only [castR, castE]; exact Step.leave
  | seqNil => intro _ f; dsimp only [castR, castE]; exact Step.seqNil
  | seqCons _ _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.block, Bool.and_eq_true] at hn
      exact Step.seqCons (ih1 hn.1 f) (ih2 hn.2 f)
  | seqStop _ hne ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, NoExt.block, Bool.and_eq_true] at hn
      exact Step.seqStop (ih hn.1 f) hne
  | loopDone _ hz ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, Bool.and_eq_true] at hn
      exact Step.loopDone (ih hn.1.1 f) hz
  | loopCondHalt _ ih =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, Bool.and_eq_true] at hn
      exact Step.loopCondHalt (ih hn.1.1 f)
  | loopStep _ hnz _ hob _ _ ih1 ih2 ih3 ih4 =>
      intro hn f
      dsimp only [castR, castE]
      have hn' := hn
      simp only [NoExt.code, Bool.and_eq_true] at hn'
      exact Step.loopStep (ih1 hn'.1.1 f) hnz (ih2 hn'.2 f) hob (ih3 hn'.1.2 f) (ih4 hn f)
  | loopPostHalt _ hnz _ hob _ ih1 ih2 ih3 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, Bool.and_eq_true] at hn
      exact Step.loopPostHalt (ih1 hn.1.1 f) hnz (ih2 hn.2 f) hob (ih3 hn.1.2 f)
  | loopBreak _ hnz _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, Bool.and_eq_true] at hn
      exact Step.loopBreak (ih1 hn.1.1 f) hnz (ih2 hn.2 f)
  | loopLeave _ hnz _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, Bool.and_eq_true] at hn
      exact Step.loopLeave (ih1 hn.1.1 f) hnz (ih2 hn.2 f)
  | loopBodyHalt _ hnz _ ih1 ih2 =>
      intro hn f
      dsimp only [castR, castE]
      simp only [NoExt.code, Bool.and_eq_true] at hn
      exact Step.loopBodyHalt (ih1 hn.1.1 f) hnz (ih2 hn.2 f)

end

/-- `BlockPost` depends on a specification through its signature and meaning only. -/
theorem BlockPost_congr {L : Layout} {B1 B2 : BlockSpec} (hs : B1.sig = B2.sig)
    (hm : B1.sem = B2.sem) : BlockPost L B1 = BlockPost L B2 := by
  unfold BlockPost; rw [hs, hm]

/-- **The may-fail contract for free.** A block whose code has `NoExt` and whose meaning has no
    call site meets its may-fail contract as soon as it meets its ordinary one.
    * Hypothesis `hno`: the code makes no external call (checked by `rfl` on concrete code).
    * Hypothesis `hs`: no site; with a site, the meaning may depend on the choice and the
      ordinary contract (at `Oracle.ordinary P`) does not describe a failed call.
    * Does not say: that a run exists in the may-fail world.
    * Used in: the toy program, for the arithmetic blocks. -/
theorem CSpec.holdsMF_of_noExt {L : Layout} {code : Block Op} {B : CSpec}
    (hno : NoExt.block code = true) (hs : B.sites = []) (hB : B.Holds L code) :
    B.HoldsMF L code := by
  -- Strategy: (1) the run is an ordinary run (`lift`, at `ordinary P (fun _ => 0)`, empty
  -- function environment); (2) the ordinary all-runs half describes it at `Oracle.ordinary P`;
  -- (3) the meaning has no site, so it is the same at `Oracle.chosen P c` for every `c`.
  intro P hn funs D σ V st hr hp hR V' st' o hrun
  -- Step 1.
  have hrun' := lift (c2 := (ordinary P (fun _ => 0)).calls) (g2 := ExternalGas.ofFun (fun _ => 0))
    hrun hno []
  -- Step 2.
  have hpost := (hB P (fun _ => 0) hn [] D σ V st hr hp hR).1 _ _ _ hrun'
  -- Step 3.
  refine ⟨fun _ => false, ?_⟩
  rw [BlockPost_congr (B1 := B.at (Oracle.chosen P fun _ => false)) (B2 := B.at (Oracle.ordinary P)) rfl
    (B.onlySites _ _ (by simp [hs]))]
  exact hpost

end Proto
