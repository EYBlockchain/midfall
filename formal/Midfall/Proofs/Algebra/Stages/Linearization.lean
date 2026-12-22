import Midfall.Proofs.Algebra.Stages.Refine
import Midfall.Proofs.Algebra.Local
import Midfall.Ir.Blocks.Linearization

/-!
# Midfall.Proofs.Algebra.Stages.Linearization: the linearization scalars, as a stage

## Purpose
The block `linearizationPC` (template `QuotientAndLinearization.yul:55-95`) computes the two
scalars the last multi-scalar multiplication needs to expand the linearized commitment:
`x^(n-1)` and `1 - x^n`, with `n = 2^k`. This file proves that the block computes the typed stage
`linStage` (group W5 of docs/STAGES.md). It is the shortest of the seven sections, so it is the one
to read first: the statement has the form `Refines`, and the proof has the three steps that every
such proof has. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `linStage k x`: the pair `(x^(2^k - 1), 1 - x^(2^k))`. The Reference has the same two values as
  `AlgebraRead.splittingFactor` and `1 - AlgebraRead.xn` (`Reference/Exec/Verifier.lean:894-895`).
* `linW p`: the two slots the block writes.

## Main statements
* `linearization_refines`: for every plan, context, environment and oracle, the block computes
  `linStage`: from a store in which the word of `x` is at `X_MPTR`, it ends normally with the two
  words of the result at `QUOTIENT_MPTR`, and changes no other slot. It never rejects.

## Proof strategy
1. *Name the variables.* Write the block's variable list at each point as an explicit list over
   the outer variables `V` (`loopV` below). Shadowing and `restoreV` then compute by `simp`.
2. *Compute in the field.* Each expression is evaluated by `wd_mul`, `wd_add`, `wd_sub`
   (`Field/Word.lean`): the words are words of field elements from the first line on, and no
   statement about numbers modulo `r` is needed. A loop is a call of `forIter_inv` with the
   invariant "the store is the first one and the variables are `loopV j`".
3. *Read off the result.* The final store is the first one with the block's writes; the output
   relation and the frame condition are two `simp`s on `Store.set`.

## Assumptions
None. The block makes no call.

## Not covered
Nothing: the statement holds for every `k`, also `k = 0`.

## References
`Midfall/Ir/Blocks/Linearization.lean`; docs/STAGES.md §2.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- **The typed stage**: the step from limb to limb of the quotient's commitment, `x^(n-1)`, and
    the factor `1 - x^n`, for `n = 2^k`. -/
def linStage (k : Nat) (x : Scal) : Scal × Scal := (x ^ (2 ^ k - 1), 1 - x ^ 2 ^ k)

/-- The slots the block writes: two words at `QUOTIENT_MPTR`. -/
def linW (p : LinPlan) (s : Slot) : Prop :=
  s = .mem "data" (dataIx p.dataBase p.quotMptr) ∨
    s = .mem "data" (dataIx p.dataBase p.quotMptr + 1)

/-- The block's variables during the loop, before iteration `j`, with `idx` holding `w`. -/
def loopV (p : LinPlan) (x : Scal) (V : Vars) (j : Nat) (w : U256) : Vars :=
  ("idx", w) :: ("x_pow_2i_minus1", wd (x ^ (2 ^ j - 1))) :: ("x_pow_2i", wd (x ^ 2 ^ j)) ::
    ("k", BitVec.ofNat 256 p.k) :: ("x", wd x) :: V

/-- `x^(2^j - 1)` squared, times `x`, is `x^(2^(j+1) - 1)`. -/
theorem pow_step (x : Scal) (j : Nat) :
    x ^ (2 ^ j - 1) * x ^ (2 ^ j - 1) * x = x ^ (2 ^ (j + 1) - 1) := by
  have h : 2 ^ (j + 1) - 1 = (2 ^ j - 1) + (2 ^ j - 1) + 1 := by
    have := Nat.one_le_two_pow (n := j); rw [Nat.pow_succ]; omega
  rw [h, pow_succ, pow_add]

/-- `x^(2^j)` squared is `x^(2^(j+1))`. -/
theorem pow_dbl (x : Scal) (j : Nat) : x ^ 2 ^ j * x ^ 2 ^ j = x ^ 2 ^ (j + 1) := by
  rw [← pow_add, ← Nat.two_mul, ← Nat.pow_succ']

/-- The word of the field's 1 is the literal 1. -/
theorem wd_one : wd 1 = BitVec.ofNat 256 1 := by rw [wd, ZMod.val_one]

/-- The loop of the block, as code. -/
def linLoop (k : Nat) : ACode :=
  .forN k (toACodeL [.letE "idx" (pd 0)]) (PExpr.toAExpr (.op2 .lt (pv "idx") (pv "k")))
    (fun _ => toACodeL [.assign "idx" (padd (pv "idx") (pd 1))])
    (fun _ => toACodeL
      [.assign "x_pow_2i_minus1" (.brk (pmulmod (pmulmod (pv "x_pow_2i_minus1")
          (pv "x_pow_2i_minus1") (pv "r")) (pv "x") (pv "r"))),
       .assign "x_pow_2i" (pmulmod (pv "x_pow_2i") (pv "x_pow_2i") (pv "r"))])

/-- One iteration of the loop: the body squares both powers, the post block steps `idx`. -/
theorem lin_iter (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : LinPlan) (x : Scal) (V : Vars)
    (σ : Store) (hr : look V "r" = some rW) (j : Nat) (w : U256) :
    iterStep
      (fun _ W τ => blockRes W (semL C env ω (toACodeL
        [.assign "x_pow_2i_minus1" (.brk (pmulmod (pmulmod (pv "x_pow_2i_minus1")
            (pv "x_pow_2i_minus1") (pv "r")) (pv "x") (pv "r"))),
         .assign "x_pow_2i" (pmulmod (pv "x_pow_2i") (pv "x_pow_2i") (pv "r"))]) W τ))
      (fun _ W τ => blockRes W (semL C env ω (toACodeL
        [.assign "idx" (padd (pv "idx") (pd 1))]) W τ)) j (loopV p x V j w) σ =
      .next (loopV p x V (j + 1) (Op2.eval .add w (BitVec.ofNat 256 1))) σ := by
  simp only [iterStep, toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval, loopV,
    look_cons, vset, blockRes_next, hr, Option.getD_some, wd_mul, pow_step, pow_dbl,
    String.reduceEq, ite_true, ite_false]
  simp [restoreV, look_cons, vset]

/-- **The loop**: from the two powers for `j = 0` to the two powers for `j = k`. -/
theorem lin_loop (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : LinPlan) (x : Scal) (V : Vars)
    (σ : Store) (hr : look V "r" = some rW) :
    (linLoop p.k).sem C env ω (("x_pow_2i_minus1", BitVec.ofNat 256 1) :: ("x_pow_2i", wd x) ::
        ("k", BitVec.ofNat 256 p.k) :: ("x", wd x) :: V) σ =
      .next (("x_pow_2i_minus1", wd (x ^ (2 ^ p.k - 1))) :: ("x_pow_2i", wd (x ^ 2 ^ p.k)) ::
        ("k", BitVec.ofNat 256 p.k) :: ("x", wd x) :: V) σ := by
  obtain ⟨Vl, σl, hloop, rfl, w, rfl⟩ := forIter_inv _
    (fun j V' σ' => σ' = σ ∧ ∃ w, V' = loopV p x V j w) p.k 0
    (fun j _ _ V' σ' h => by
      obtain ⟨rfl, w, rfl⟩ := h
      exact ⟨_, _, lin_iter C env ω p x V σ' hr j w, rfl, _, rfl⟩)
    (loopV p x V 0 (BitVec.ofNat 256 0)) σ ⟨rfl, _, rfl⟩
  rw [Nat.zero_add] at hloop
  have h0 : semL C env ω (toACodeL [.letE "idx" (pd 0)]) (("x_pow_2i_minus1", BitVec.ofNat 256 1) ::
      ("x_pow_2i", wd x) :: ("k", BitVec.ofNat 256 p.k) :: ("x", wd x) :: V) σl =
      .next (loopV p x V 0 (BitVec.ofNat 256 0)) σl := by
    simp [loopV, toACodeL, PCode.toACode, PExpr.toAExpr, semL, ACode.sem, AExpr.eval, wd_one]
  rw [linLoop, ACode.sem, h0]
  dsimp only
  rw [hloop, blockRes_next, loopV]
  simp [restoreV]

/-- **The linearization block computes `linStage`.**

    In words: take any plan, context, environment and oracle, variables with the flags, and a
    store whose word at `X_MPTR` is the word of the field element `x`. Then the block ends
    normally; `success` and `r` have their values still (`Flags`); the two words at
    `QUOTIENT_MPTR` are the words of `x^(n-1)` and `1 - x^n`; every other slot is unchanged.

    Hypotheses: none on the plan. The input relation is the one fact the block reads.

    What it does not say: that other variables are unchanged (`Refines` asks for the flags only);
    where `x` came from (the transcript stage); or that `QUOTIENT_MPTR` is
    not the address of something still needed (the composition's frame conditions say that).

    Used by: the composition of the good path (`Stages/Glue/Chain.lean`). -/
theorem linearization_refines (C : Ctx) (env : ExecEnv) (ω : Oracle) (p : LinPlan) :
    Refines (linW p)
      (fun (x : Scal) σ => σ (.mem "data" (dataIx p.dataBase p.xMptr)) = wd x)
      (fun (b : Scal × Scal) σ => σ (.mem "data" (dataIx p.dataBase p.quotMptr)) = wd b.1 ∧
        σ (.mem "data" (dataIx p.dataBase p.quotMptr + 1)) = wd b.2)
      (fun x => some (linStage p.k x))
      (semL C env ω [(linearizationPC p).toACode]) := by
  intro x V σ hV hx
  obtain ⟨hs, hr⟩ := hV
  refine ⟨V, (σ.set (.mem "data" (dataIx p.dataBase p.quotMptr)) (wd (x ^ (2 ^ p.k - 1)))).set
    (.mem "data" (dataIx p.dataBase p.quotMptr + 1)) (wd (1 - x ^ 2 ^ p.k)), ?_, ⟨hs, hr⟩, ?_, ?_⟩
  · -- steps 1 and 2: the statements in order; the loop is one rewriting by `lin_loop`
    have h1 : (BitVec.ofNat 256 1 : U256) = wd 1 := wd_one.symm
    have hcode : (linearizationPC p).toACode = .block
        [.letE "x" (.load (.lit p.xMptr) "data" (dataIx p.dataBase p.xMptr)),
         .letE "k" (.lit p.k), .letE "x_pow_2i" (.var "x"), .letE "x_pow_2i_minus1" (.lit 1),
         linLoop p.k,
         .letE "x_split" (.var "x_pow_2i_minus1"),
         .letE "one_minus_x_n" (.op3 .addmod (.lit 1) (.op2 .sub (.var "r") (.var "x_pow_2i"))
           (.var "r")),
         .store (.lit p.quotMptr) "data" (dataIx p.dataBase p.quotMptr) (.var "x_split"),
         .store (.op2 .add (.lit p.quotMptr) (.lit 0x20)) "data"
           (dataIx p.dataBase p.quotMptr + 1) (.var "one_minus_x_n")] := rfl
    rw [hcode]
    generalize hL : linLoop p.k = L
    have hLs := lin_loop C env ω p x V σ hr
    rw [hL, h1] at hLs
    simp only [semL, ACode.sem, AExpr.eval, hx, look_cons, String.reduceEq, ite_true, ite_false,
      Option.getD_some, hLs, hr, blockRes_next, h1, wd_sub]
    simp only [restoreV, List.length_cons]
    rw [show V.length + 1 + 1 + 1 + 1 + 1 + 1 - V.length = 6 by omega]
    rfl
  · simp [Store.set, linStage]
  · intro k hk
    have h1 : k ≠ .mem "data" (dataIx p.dataBase p.quotMptr) := fun h => hk (.inl h)
    have h2 : k ≠ .mem "data" (dataIx p.dataBase p.quotMptr + 1) := fun h => hk (.inr h)
    simp [Store.set, h1, h2]

end Midfall.Proofs.Algebra.Stages
