import Midfall.Proofs.Yul.Run

/-!
# Midfall.Proofs.Yul.WorldLe: a run stays a run when more answers are permitted

## Purpose
The two worlds of the statements differ in what a precompile call may answer: exactly what `P` says,
or that or a failure. Every run of the first is a run of the second. This is so for any two call
relations of which the second permits all that the first permits. Layer: the Yul layer of the
lowering proofs (SPEC §4).

## Main definitions
* `castDecl`, `castFuns`, `castRes`: a function, the functions in scope, a result, taken from one
  dialect to the other. They change nothing but the type: the dialects have the same code, values
  and states.

## Main statements
* `step_mono`: the statement above, for every code class of the run judgement.
* `castFuns_cons`: what a block hoists is taken over as it is.
* `selectSwitch_cast`, `setMany_cast`, `lookupFun_cast`: the functions of the semantics that take
  the dialect as an argument give the same in both.

## Proof strategy
Induction on the run: each rule holds in the larger world with the same premises. The one premise
that mentions the call relation is that of the built-ins (`builtin_mono`).

## Assumptions
None.

## References
`vendor/yul-semantics/YulSemantics/BigStep.lean`; `Midfall.Ir.World` (the two relations).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Yul
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

variable {c₁ c₂ : ExternalCalls} {g : ExternalGas}

/-- The declaration of a function, taken to the other dialect. -/
def castDecl (d : FDecl (DG c₁ g)) : FDecl (DG c₂ g) := ⟨d.params, d.rets, d.body⟩

/-- The functions in scope, taken to the other dialect. -/
def castFuns (funs : FunEnv (DG c₁ g)) : FunEnv (DG c₂ g) :=
  funs.map fun s => s.map fun p => (p.1, castDecl p.2)

/-- A result, taken to the other dialect. -/
def castRes : YulSemantics.Res (DG c₁ g) → YulSemantics.Res (DG c₂ g)
  | .eres (.vals vs st) => .eres (.vals vs st)
  | .eres (.halt st) => .eres (.halt st)
  | .sres V st o => .sres V st o

/-- What a block hoists is the same in both dialects. -/
theorem castFuns_cons (b : Block EVM.Op) (funs : FunEnv (DG c₁ g)) :
    castFuns (c₂ := c₂) (hoist (DG c₁ g) b :: funs) = hoist (DG c₂ g) b :: castFuns funs := by
  simp only [castFuns, List.map_cons, List.cons.injEq, and_true]
  induction b with
  | nil => rfl
  | cons s b ih => cases s <;> simpa [hoist, castDecl] using ih

/-- A name resolves to the same function, with the same functions visible to it. -/
theorem lookupFun_cast (f : Ident) : ∀ funs : FunEnv (DG c₁ g),
    lookupFun (castFuns (c₂ := c₂) funs) f =
      (lookupFun funs f).map fun p => (castDecl p.1, castFuns p.2)
  | [] => rfl
  | s :: funs => by
      have hf : ((s.map fun p => (p.1, castDecl (c₂ := c₂) p.2)).find? fun p => p.1 = f) =
          (s.find? fun p => p.1 = f).map fun p => (p.1, castDecl p.2) := by
        rw [List.find?_map]; rfl
      have ih := lookupFun_cast f funs
      simp only [castFuns, List.map_cons, lookupFun] at ih ⊢
      rw [hf]
      cases s.find? fun p => p.1 = f with
      | none => exact ih
      | some p => rfl

/-- Assigning a variable is the same in both dialects. -/
theorem set_cast (x : Ident) (v : U256) : ∀ V : VEnv (DG c₁ g),
    VEnv.set (D := DG c₂ g) V x v = VEnv.set (D := DG c₁ g) V x v
  | [] => rfl
  | p :: V => by simp only [VEnv.set, set_cast x v V]

/-- Assigning several variables is the same in both dialects. -/
theorem setMany_cast (xs : List Ident) (vs : List U256) (V : VEnv (DG c₁ g)) :
    VEnv.setMany (D := DG c₂ g) V xs vs = VEnv.setMany (D := DG c₁ g) V xs vs := by
  have h : ∀ (l : List (Ident × U256)) (V : VEnv (DG c₁ g)),
      l.foldl (fun V p => VEnv.set (D := DG c₂ g) V p.1 p.2) V =
        l.foldl (fun V p => VEnv.set (D := DG c₁ g) V p.1 p.2) V := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons p l ih => intro V; simp only [List.foldl_cons, set_cast, ih]
  exact h _ _

/-- A `switch` runs the same block in both dialects. -/
theorem selectSwitch_cast (v : U256) (cs : List (Literal × Block EVM.Op))
    (d : Option (Block EVM.Op)) :
    selectSwitch (DG c₂ g) v cs d = selectSwitch (DG c₁ g) v cs d := by
  -- Both sides are the first case with this label, or the default: neither mentions the relation.
  have h : ∀ c : ExternalCalls, selectSwitch (DG c g) v cs d =
      ((cs.find? fun p => decide (v = YulSemantics.EVM.litValue p.1)).map (·.2)).getD
        (d.getD []) := by
    intro c
    unfold selectSwitch
    generalize hq : List.find? _ cs = q
    cases q <;> rfl
  rw [h, h]

/-- A built-in may do in the larger world what it may do in the smaller. -/
theorem builtin_mono (h : ∀ req st r, c₁.Call req st r → c₂.Call req st r) (op : EVM.Op)
    (args : List U256) (st : EvmState) (r : BuiltinResult U256 EvmState)
    (hb : (DG c₁ g).Builtin op args st r) : (DG c₂ g).Builtin op args st r := by
  have he : ∀ k gas t v a b c d, externalCall c₁ k gas t v a b c d st r →
      externalCall c₂ k gas t v a b c d st r :=
    fun _ _ _ _ _ _ _ _ ⟨resp, h1, h2⟩ => ⟨resp, h _ _ _ h1, h2⟩
  -- Only the four kinds of call look at the relation.
  cases op <;> first
    | exact hb
    | (simp only [builtinWithExternal] at hb ⊢
       split at hb
       · first
         | exact he _ _ _ _ _ _ _ _ hb
         | (split at hb
            · rename_i hs; rw [ite_eq_left hs]; exact hb
            · rename_i hs; rw [ite_eq_right hs]; exact he _ _ _ _ _ _ _ _ hb)
       · exact hb.elim)

/-- **A run stays a run when more answers are permitted.** Reading guide:
    * Statement: if every response that `c₁` permits is permitted by `c₂`, then a run in the dialect
      of `c₁` is a run in the dialect of `c₂`, with the same functions, start and result.
    * Hypothesis: `h`, the inclusion. `gas()` is answered alike in both.
    * It does not say the converse: a run of the larger world may use an answer that the smaller one
      does not permit.
    * Used by `Midfall.Proofs.Lowering.failingWindow_of_check`. -/
theorem step_mono (h : ∀ req st r, c₁.Call req st r → c₂.Call req st r)
    {funs : FunEnv (DG c₁ g)} {V : VEnv (DG c₁ g)} {st : EvmState}
    {code : YulSemantics.Code EVM.Op} {res : YulSemantics.Res (DG c₁ g)}
    (hr : Step (DG c₁ g) funs V st code res) :
    Step (DG c₂ g) (castFuns funs) V st code (castRes res) := by
  -- Each rule becomes the same rule; the names below are those of the rules.
  induction hr with
  | lit => exact .lit
  | var hx => exact .var hx
  | builtinOk _ hb ih => exact .builtinOk ih (builtin_mono h _ _ _ _ hb)
  | builtinHalt _ hb ih => exact .builtinHalt ih (builtin_mono h _ _ _ _ hb)
  | builtinArgsHalt _ ih => exact .builtinArgsHalt ih
  | callOk _ hl hn _ ho ih1 ih2 =>
      exact .callOk ih1 (by rw [lookupFun_cast, hl]; rfl) hn ih2 ho
  | callHalt _ hl hn _ ih1 ih2 => exact .callHalt ih1 (by rw [lookupFun_cast, hl]; rfl) hn ih2
  | callArgsHalt _ ih => exact .callArgsHalt ih
  | argsNil => exact .argsNil
  | argsCons _ _ ih1 ih2 => exact .argsCons ih1 ih2
  | argsRestHalt _ ih => exact .argsRestHalt ih
  | argsHeadHalt _ _ ih1 ih2 => exact .argsHeadHalt ih1 ih2
  | funDef => exact .funDef
  | block _ ih => rw [castFuns_cons] at ih; exact .block ih
  | letZero => exact .letZero
  | letVal _ hn ih => exact .letVal ih hn
  | letHalt _ ih => exact .letHalt ih
  | assignVal _ hn ih =>
      have := Step.assignVal ih hn
      rw [setMany_cast] at this; exact this
  | assignHalt _ ih => exact .assignHalt ih
  | exprStmt _ ih => exact .exprStmt ih
  | exprStmtHalt _ ih => exact .exprStmtHalt ih
  | ifTrue _ hc _ ih1 ih2 => exact .ifTrue ih1 hc ih2
  | ifFalse _ hc ih => exact .ifFalse ih hc
  | ifHalt _ ih => exact .ifHalt ih
  | switchExec _ _ ih1 ih2 =>
      exact .switchExec ih1 (by rw [selectSwitch_cast (c₁ := c₁)]; exact ih2)
  | switchHalt _ ih => exact .switchHalt ih
  | forLoop _ _ ih1 ih2 => rw [castFuns_cons] at ih1 ih2; exact .forLoop ih1 ih2
  | forInitHalt _ ih => rw [castFuns_cons] at ih; exact .forInitHalt ih
  | «break» => exact .break
  | «continue» => exact .continue
  | «leave» => exact .leave
  | seqNil => exact .seqNil
  | seqCons _ _ ih1 ih2 => exact .seqCons ih1 ih2
  | seqStop _ hn ih => exact .seqStop ih hn
  | loopDone _ hc ih => exact .loopDone ih hc
  | loopCondHalt _ ih => exact .loopCondHalt ih
  | loopStep _ hc _ ho _ _ ih1 ih2 ih3 ih4 => exact .loopStep ih1 hc ih2 ho ih3 ih4
  | loopPostHalt _ hc _ ho _ ih1 ih2 ih3 => exact .loopPostHalt ih1 hc ih2 ho ih3
  | loopBreak _ hc _ ih1 ih2 => exact .loopBreak ih1 hc ih2
  | loopLeave _ hc _ ih1 ih2 => exact .loopLeave ih1 hc ih2
  | loopBodyHalt _ hc _ ih1 ih2 => exact .loopBodyHalt ih1 hc ih2

end Midfall.Proofs.Yul
