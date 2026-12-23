import Midfall.Proofs.Algebra.Stages.CodeInduct
import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Proofs.Algebra.Stages.TranscriptRel

/-!
# Midfall.Proofs.Algebra.Stages.Garbage: what an accepting run says about any calldata

## Purpose
The vocabulary of the garbage half of part 1 (`Garbage` in `Parts.lean`, proved in
`Stages/Garbage/`): an accepted calldata is the encoding of public inputs and messages. On such a
calldata there are no typed values yet, so the facts are about words: which calldata words the
transcript section leaves in which slot, which slots a piece of code can write, and which slots hold
a point of the group. Layer: algebra (SPEC §10).

## Main definitions
* `slotsW`, `slotsWL`: the slots that a statement, or a list of statements, can write.
* `ptSlot`: where the point `q` of the proof is in the region `data`. `ptMsg`: which message of the
  proof carries point number `i`.
* `PtWords`: the point of every message is in its slot, word for word as in the calldata.
* `HoldsPt`: four slots hold a point of the group. `CdPt`: 128 bytes of the calldata do.
* `LagrFits`: the table of the Lagrange block ends below `Q_EVAL_CPTR_MPTR`.
* `midC`: the code between the transcript and the opening's last multiplication.

## Main statements
* `keepsL`: code changes only the slots of `slotsWL`. For every run, whatever its start.

## Proof strategy
`keepsL` is an instance of the induction over the code (`CodeInv`, `CodeInduct.lean`), for one
slot at a time: `keeps_inv` gives its cases.

## Assumptions
None. `LagrFits` holds for every plan: the planner refuses a key whose table does not fit
(`lagrFits_of_plan`; F1 in docs/contract-improvements.md).

## Not covered
Which variables a statement can assign: `assignsL` of `Ir/Code.lean` lists them.

## References
docs/STAGES.md §3; `Gen/Plan/Opening.lean` (`consumed`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (ACode Ctx Oracle Res Store Slot Vars RegionName semL blockRes forIter iterStep
  selSw fnEnv ghost toACodeL)
open Midfall.Gen (Plan ProofPoint g1Bytes)

/-! ### The slots a piece of code can write -/

/-- The slots `reg[i … i+n-1]`. -/
def cells (reg : RegionName) (i n : ℕ) (k : Slot) : Prop := ∃ j < n, k = .mem reg (i + j)

mutual
/-- **The slots that the statement can write**: read off the annotations, all branches, all rounds
    of a loop. The key load is said to write any memory slot: its region is in the layout and not in
    the code. A failed flag call writes the ghost. -/
def slotsW : ACode → Slot → Prop
  | .letE .., _ | .let0 _, _ | .assign .., _ | .revert0, _ | .leave, _ | .ret .., _
  | .pop _, _ => False
  | .store _ reg i _, k => k = .mem reg i
  | .copyCd _ reg i _ w, k => cells reg i w k
  | .copyM _ reg i _ _ _ w, k => cells reg i w k
  | .block b, k => slotsWL b k
  | .ifNZ _ b, k => slotsWL b k
  | .forN n init _ post body, k =>
      slotsWL init k ∨ ∃ j < n, slotsWL (body j) k ∨ slotsWL (post j) k
  | .call _ _ _ _ inst, k | .withCall _ _ _ _ _ _ inst, k => slotsWL inst k
  | .callRevert _ io, k => cells io.outR io.outI io.outW k
  | .callFlag _ _ io, k => k = ghost ∨ cells io.outR io.outI io.outW k
  | .switch _ n _ arm, k => ∃ j ≤ n, slotsWL (arm j) k
  | .codeCopy .., k => ∃ reg i, k = .mem reg i
/-- The slots that a list of statements can write. -/
def slotsWL : List ACode → Slot → Prop
  | [], _ => False
  | c :: cs, k => slotsW c k ∨ slotsWL cs k
end

/-- The store of a run that goes on, or leaves, has the word `v` in slot `k`. -/
def Keeps (k : Slot) (v : U256) : Res → Prop
  | .next _ σ | .leave _ σ => σ k = v
  | _ => True

/-- Leaving a block does not touch the store. -/
theorem Keeps.block {k : Slot} {v : U256} {V : Vars} {r : Res} (h : Keeps k v r) :
    Keeps k v (blockRes V r) := by
  cases r <;> exact h

/-- A slot outside the output words of a call is kept. -/
theorem setOut_other {σ : Store} {io : Midfall.Ir.CallIO} {out : List UInt8} {k : Slot}
    (h : ¬ cells io.outR io.outI io.outW k) : (Store.setOut σ io out) k = σ k := by
  cases k with
  | var x => rfl
  | mem q j =>
      simp only [Store.setOut]
      refine ite_eq_right fun hc => h ⟨j - io.outI, by omega, ?_⟩
      rw [hc.1]; congr 1; omega

/-- A slot outside the copied words of the calldata is kept. -/
theorem setCd_other {σ : Store} {reg : RegionName} {i w src : ℕ} {cd : List UInt8} {k : Slot}
    (h : ¬ cells reg i w k) : (Store.setCd σ reg i w src cd) k = σ k := by
  cases k with
  | var x => rfl
  | mem q j =>
      simp only [Store.setCd]
      refine ite_eq_right fun hc => h ⟨j - i, by omega, ?_⟩
      rw [hc.1]; congr 1; omega

/-- A slot outside the copied words of memory is kept. -/
theorem setM_other {σ : Store} {reg reg' : RegionName} {i i' w : ℕ} {k : Slot}
    (h : ¬ cells reg i w k) : (Store.setM σ reg i reg' i' w) k = σ k := by
  cases k with
  | var x => rfl
  | mem q j =>
      simp only [Store.setM]
      refine ite_eq_right fun hc => h ⟨j - i, by omega, ?_⟩
      rw [hc.1]; congr 1; omega

/-- **`Keeps` is carried by the induction over the code** (`CodeInv`), for code that does not write
    the slot `k`: the word of `k` at the start is its word at every end that goes on or leaves. -/
theorem keeps_inv (C : Ctx) (env : ExecEnv) (ω : Oracle) (k : Slot) :
    CodeInv C env ω (fun c => ¬ slotsW c k) (fun cs => ¬ slotsWL cs k)
      (fun _ σ r => Keeps k (σ k) r) where
  -- Strategy: the fields one by one. A statement without parts writes through `Store.set`,
  -- `setCd`, `setM` or the output of a call, and each of these keeps the other slots; a call keeps
  -- the slot if its body does.
  cons h := by simpa only [slotsWL, not_or] using h
  block h := h
  ifNZ h := h
  forN h := by
    simp only [slotsW, not_or, not_exists, not_and] at h
    exact ⟨h.1, fun j hj => h.2 j hj⟩
  arms h := by simpa only [slotsW, not_exists, not_and] using h
  nil _ _ := rfl
  seq h₁ h₂ := by simp only [Keeps] at h₁; rwa [h₁] at h₂
  exit _ h _ := h.block
  leaf c hf h V σ := match c, hf, h with
    | .letE .., _, _ | .let0 _, _, _ | .assign .., _, _ | .pop _, _, _ | .leave, _, _ => rfl
    | .revert0, _, _ | .ret .., _, _ => trivial
    | .store _ reg i e, _, h => by
        simp only [slotsW] at h
        simp only [ACode.sem, Keeps, Store.set]
        exact ite_eq_right h
    | .copyCd _ reg i src w, _, h => by
        simp only [slotsW] at h
        exact setCd_other h
    | .copyM _ reg i _ reg' i' w, _, h => by
        simp only [slotsW] at h
        exact setM_other h
    | .callRevert s io, _, h => by
        simp only [slotsW] at h
        simp only [ACode.sem]
        split
        · trivial
        · split
          · exact setOut_other h
          · trivial
    | .callFlag s x io, _, h => by
        simp only [slotsW, not_or] at h
        simp only [ACode.sem]
        split
        · simp only [Keeps, Store.set]; exact ite_eq_right h.1
        · exact setOut_other h.2
    | .codeCopy _ _ w, _, h => by
        simp only [slotsW, not_exists] at h
        simp only [ACode.sem]
        split
        · exact setCd_other fun ⟨j, _, hj⟩ => h _ _ hj
        · rfl
  call {_ _ _ args _ V σ} h ih := by
    simp only [ACode.sem]
    split
    · trivial
    · rename_i sig _
      have hb := ih h (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
      split
      · rename_i Ve σ' he; rw [he] at hb; exact hb
      · rename_i Ve σ' he; rw [he] at hb; exact hb
      · trivial
      · trivial
  withCall {_ _ _ _ _ args _ V σ} h ih := by
    simp only [ACode.sem]
    split
    · trivial
    · rename_i sig _
      have hb := ih h (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
      split
      · rename_i Ve σ' he; rw [he] at hb; exact hb
      · rename_i Ve σ' he; rw [he] at hb; exact hb
      · trivial
      · trivial

/-- **Code changes only the slots of `slotsWL`.** If a run of `cs` goes on, or leaves, every slot
    that the annotations of `cs` do not name as written has its old word. For every environment,
    every answer of the precompiles, and every start. -/
theorem keepsL (C : Ctx) (env : ExecEnv) (ω : Oracle) (k : Slot) :
    (cs : List ACode) → ¬ slotsWL cs k → ∀ V σ, Keeps k (σ k) (semL C env ω cs V σ) :=
  (keeps_inv C env ω k).holdsL

/-! ### The points of a proof, in the calldata and in memory -/

/-- **Where the point `q` of the proof is**: its first word in the region `data`. A commitment is
    where `comRef` says, by kind; the limbs follow all commitments; the two points of the opening
    argument have slots of their own. -/
def ptSlot (p : Plan) : ProofPoint → ℕ
  | .com c => match Midfall.Gen.comRef p.layout p.protocol (some c) with
      | .point a => datIx p a
      | _ => 0
  | .limb i => datIx p (p.layout.quotientLimbBase + g1Bytes * i)
  | .fCom => slotIx p .fCom
  | .pi => slotIx p .pi

/-- **Which message carries point number `i`** of `ProtocolPlan.points`: the commitments and limbs
    are the first messages; `f_com` comes after the evaluations; `pi` after the evaluations at
    `x3`. -/
def ptMsg (p : Plan) (i : ℕ) : ℕ :=
  if i < p.layout.commitmentG1s then i
  else if i = p.layout.commitmentG1s then p.layout.commitmentG1s + p.layout.numEvals
  else p.layout.commitmentG1s + p.layout.numEvals + 1 + p.layout.numPointSets

/-- The byte of the calldata where point number `i` starts. -/
def ptCptr (p : Plan) (i : ℕ) : ℕ := slotOffset (planKinds p) (ptMsg p i)

/-- **Every point of the proof is in its slot**, word for word as it is in the calldata. It does not
    say that the words are a point. -/
def PtWords (env : ExecEnv) (p : Plan) (σ : Store) : Prop :=
  ∀ i q, p.protocol.points[i]? = some q → ∀ j < 4,
    σ (.mem .data (ptSlot p q + j)) = wordFrom env.calldata (ptCptr p i + 32 * j)

/-- **Four slots hold some point of the group**, in the 128-byte form. -/
def HoldsPt {G : Type} (g1 : G1Codec G) (reg : RegionName) (i : ℕ) (σ : Store) : Prop :=
  ∃ Q, RepPt g1 reg i Q σ

/-- **The 128 bytes of the calldata from byte `o` on are a point of the group.** -/
def CdPt {G : Type} (g1 : G1Codec G) (env : ExecEnv) (o : ℕ) : Prop :=
  ∃ Q, ∀ j < 4, wordFrom env.calldata (o + 32 * j) = ptWord g1 Q j

/-! ### The Lagrange table -/

/-- **The table of the Lagrange block ends below the word `Q_EVAL_CPTR_MPTR`**, so it lies over no
    value of the transcript that a later section reads.

    With `l` rows from the last usable one on (one more than the blinding factors) and `ni ≥ 1`
    public inputs it says `ni + l < 175`. The planner refuses an input without it
    (`PlanError.lagrangeTable`), so it holds for every plan (`lagrFits_of_plan`,
    `Stages/Entry/Checks.lean`). -/
def LagrFits (p : Plan) : Prop :=
  p.lagrange.tab (max p.lagrange.den 5) < datIx p (p.layout.window .qEvalCptr)

instance (p : Plan) : Decidable (LagrFits p) := inferInstanceAs (Decidable (_ < _))

/-! ### The code between the transcript and the last multiplication -/

/-- **The code between the transcript and the opening's last multiplication**: the Lagrange block
    with the call numbers from `s` on, the quotient block, the linearization, and the first four
    sub-blocks of the opening. `Q` is the quotient's part of the plan. -/
def midC (p : Plan) (Q : Midfall.Gen.QuotientSection) (s : ℕ) : List ACode :=
  toACodeL (Midfall.Ir.lagrangePC p.lagrange s) ++
    toACodeL [Q.code] ++
    toACodeL [Midfall.Ir.linearizationPC p.lin] ++
    (rotationsC p ++ (x1PowersC p ++ (evalSetsC p ++ fEvalC p (s + 2))))

end Midfall.Proofs.Algebra.Stages
