import Proto.Engine.Wp

/-!
# Proto.Engine.LoopRule

## Purpose
The loop rule on the big-step judgment, and its `wp` form (Yul layer, SPEC §4).

## Main definitions
* `IterAll`: what one iteration must establish. `wpIter`: its `wp` form.

## Main statements
* `allRuns_loop`: an invariant preserved by every iteration holds at every loop exit.
* `iterAll_of_wp`, `allRuns_loop_wp`: the same from `wp`.

## Proof strategy
Induction on the loop derivation (`loop_inv_aux`).

## Assumptions
None.

## References
`Midfall/Yul/LoopRule.lean` (TRIMMED: `IterAll`, `loop_inv_aux`, `allRuns_loop`, `wpIter`,
`wpE_sound`, `iterAll_of_wp`, `allRuns_loop_wp` verbatim; the `AllRuns`/`Hold` cut forms, the
`sumLoop_all` witness (needs mathlib), the falsifiers and `#assert_axioms` dropped).
Documentation exemption: this is a copied engine file. Declarations keep the comments they had
in the source; declarations without a docstring there are documented only where the
`missingDocs` linter requires it (definitions, structures, fields, options). Theorem docstrings
do not follow the four-part form of SPEC §13.4.
-/
set_option autoImplicit false

namespace Proto.LoopRule
open YulSemantics Proto.Wp

/-! ## 1. The rule on the big-step judgment -/
section Semantic
variable {D : Dialect} [DecidableEq D.Value]

/-- What ONE iteration must establish from the loop head `(V, st)`, for EVERY evaluation of the
    condition, EVERY run of the body and EVERY run of the post block. `Q` is the loop's
    postcondition on `(Vend, stend, outcome)`; the outcome of a loop is `normal` (guard false, or
    `break`), `leave`, or `halt`. -/
structure IterAll (funs : FunEnv D) (c : Expr D.Op) (post body : Block D.Op)
    (Inv : VEnv D → D.State → Prop) (Q : VEnv D → D.State → Outcome → Prop)
    (V : VEnv D) (st : D.State) : Prop where
  /-- the condition halts -/
  condHalt : ∀ st1, EvalExpr D funs V st c (.halt st1) → Q V st1 .halt
  /-- the condition is false: the loop exits normally -/
  exit : ∀ cv st1, EvalExpr D funs V st c (.vals [cv] st1) → cv = D.zero → Q V st1 .normal
  /-- the condition is true: the body runs, then the post block, and the invariant holds again -/
  iter : ∀ cv st1, EvalExpr D funs V st c (.vals [cv] st1) → cv ≠ D.zero →
    ∀ Vb stb ob, ExecStmt D funs V st1 (.block body) Vb stb ob →
      match ob with
      | .normal | .«continue» =>
          ∀ Vp stp op, ExecStmt D funs Vb stb (.block post) Vp stp op →
            (op = .normal → Inv Vp stp) ∧ (op = .halt → Q Vp stp .halt)
      | .«break» => Q Vb stb .normal
      | .leave => Q Vb stb .leave
      | .halt => Q Vb stb .halt

/-- Induction on the derivation. Every non-loop constructor is excluded by its `Code` index. -/
theorem loop_inv_aux {funs : FunEnv D} {V : VEnv D} {st : D.State} {code : Code D.Op} {res : Res D}
    (h : Step D funs V st code res) :
    ∀ (c : Expr D.Op) (post body : Block D.Op), code = .loop c post body →
    ∀ (Inv : VEnv D → D.State → Prop) (Q : VEnv D → D.State → Outcome → Prop),
      (∀ V st, Inv V st → IterAll funs c post body Inv Q V st) → Inv V st →
      ∀ V' st' o, res = .sres V' st' o → Q V' st' o := by
  induction h with
  | loopDone hc hz =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode; cases hres
      exact (hstep _ _ hInv).exit _ _ hc hz
  | loopCondHalt hc =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode; cases hres
      exact (hstep _ _ hInv).condHalt _ hc
  | loopStep hc hnz hbody hob hpost hrec _ _ _ ihrec =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode
      have hb := (hstep _ _ hInv).iter _ _ hc hnz _ _ _ hbody
      refine ihrec _ _ _ rfl Inv Q hstep ?_ V' st' o hres
      rcases hob with rfl | rfl
      · exact (hb _ _ _ hpost).1 rfl
      · exact (hb _ _ _ hpost).1 rfl
  | loopPostHalt hc hnz hbody hob hpost =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode; cases hres
      have hb := (hstep _ _ hInv).iter _ _ hc hnz _ _ _ hbody
      rcases hob with rfl | rfl
      · exact (hb _ _ _ hpost).2 rfl
      · exact (hb _ _ _ hpost).2 rfl
  | loopBreak hc hnz hbody =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode; cases hres
      exact (hstep _ _ hInv).iter _ _ hc hnz _ _ _ hbody
  | loopLeave hc hnz hbody =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode; cases hres
      exact (hstep _ _ hInv).iter _ _ hc hnz _ _ _ hbody
  | loopBodyHalt hc hnz hbody =>
      intro c post body hcode Inv Q hstep hInv V' st' o hres
      cases hcode; cases hres
      exact (hstep _ _ hInv).iter _ _ hc hnz _ _ _ hbody
  | _ => intro c post body hcode; cases hcode

/-- **THE LOOP RULE (semantic form).** If the invariant holds at the head and one iteration
    re-establishes it or ends in `Q`, EVERY run of the loop ends in `Q`. No fuel, no bound. -/
theorem allRuns_loop {funs : FunEnv D} {c : Expr D.Op} {post body : Block D.Op}
    (Inv : VEnv D → D.State → Prop) (Q : VEnv D → D.State → Outcome → Prop)
    (hstep : ∀ V st, Inv V st → IterAll funs c post body Inv Q V st) :
    ∀ V st, Inv V st →
      ∀ V' st' o, ExecLoop D funs V st c post body V' st' o → Q V' st' o :=
  fun _ _ hInv V' st' o h => loop_inv_aux h c post body rfl Inv Q hstep hInv V' st' o rfl

end Semantic

/-! ## 2. The rule as an engine cut -/
section Engine
variable (D : Dialect) [DecidableEq D.Value] (B : BT D) (C : CT D)

/-- `wpL` (`WP.lean:167`) for ONE iteration, with the recursive call replaced by the invariant.
    A `wp` goal: `wp_run` executes the condition, the body and the post block symbolically. -/
def wpIter (n : Nat) (funs : FunEnv D) (V : VEnv D) (st : D.State) (c : Expr D.Op)
    (post body : Block D.Op) (Inv : VEnv D → D.State → Prop)
    (Q : VEnv D → D.State → Outcome → Prop) : Prop :=
  wpE D B C n funs V st c fun r =>
    match r with
    | .vals [cv] st1 =>
        (cv = D.zero → Q V st1 .normal) ∧
        (cv ≠ D.zero →
          wpS D B C n funs V st1 (.block body) fun Vb stb ob =>
            match ob with
            | .normal | .«continue» =>
                wpS D B C n funs Vb stb (.block post) fun Vp stp op =>
                  match op with
                  | .normal => Inv Vp stp
                  | .halt => Q Vp stp .halt
                  | _ => False
            | .«break» => Q Vb stb .normal
            | .leave => Q Vb stb .leave
            | .halt => Q Vb stb .halt)
    | .vals _ _ => False
    | .halt st1 => Q V st1 .halt

/-- Expression projection of `wp_sound` (`WP.lean:209`; the file names only the statement ones). -/
theorem wpE_sound (hB : BSound D B) (hC : CSound D C) {n funs V st e Q}
    (h : wpE D B C n funs V st e Q) : ∀ r, EvalExpr D funs V st e r → Q r :=
  (wp_sound D B C hB hC n).1 funs V st e Q h

theorem iterAll_of_wp (hB : BSound D B) (hC : CSound D C) {n : Nat} {funs : FunEnv D}
    {V : VEnv D} {st : D.State} {c : Expr D.Op} {post body : Block D.Op}
    {Inv : VEnv D → D.State → Prop} {Q : VEnv D → D.State → Outcome → Prop}
    (h : wpIter D B C n funs V st c post body Inv Q) : IterAll funs c post body Inv Q V st := by
  refine ⟨?_, ?_, ?_⟩
  · intro st1 hc
    exact wpE_sound D B C hB hC h _ hc
  · intro cv st1 hc hz
    have h1 := wpE_sound D B C hB hC h _ hc
    exact h1.1 hz
  · intro cv st1 hc hnz Vb stb ob hbody
    have h1 := wpE_sound D B C hB hC h _ hc
    have h3 := wpS_sound D B C hB hC (h1.2 hnz) _ _ _ hbody
    cases ob with
    | normal =>
        intro Vp stp op hpost
        have h4 := wpS_sound D B C hB hC h3 _ _ _ hpost
        cases op <;> first
          | exact h4.elim
          | exact ⟨fun _ => h4, fun e => (nomatch e)⟩
          | exact ⟨fun e => (nomatch e), fun _ => h4⟩
    | «continue» =>
        intro Vp stp op hpost
        have h4 := wpS_sound D B C hB hC h3 _ _ _ hpost
        cases op <;> first
          | exact h4.elim
          | exact ⟨fun _ => h4, fun e => (nomatch e)⟩
          | exact ⟨fun e => (nomatch e), fun _ => h4⟩
    | «break» => exact h3
    | «leave» => exact h3
    | halt => exact h3

/-- **THE LOOP RULE (engine form), loop only.** -/
theorem allRuns_loop_wp (hB : BSound D B) (hC : CSound D C) {n : Nat} {funs : FunEnv D}
    {c : Expr D.Op} {post body : Block D.Op}
    (Inv : VEnv D → D.State → Prop) (Q : VEnv D → D.State → Outcome → Prop)
    (hstep : ∀ V st, Inv V st → wpIter D B C n funs V st c post body Inv Q) :
    ∀ V st, Inv V st →
      ∀ V' st' o, ExecLoop D funs V st c post body V' st' o → Q V' st' o :=
  allRuns_loop Inv Q fun V st h => iterAll_of_wp D B C hB hC (hstep V st h)

end Engine
end Proto.LoopRule
