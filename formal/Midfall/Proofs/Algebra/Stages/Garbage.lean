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
`keepsL` is a structural recursion on the code, as `ghost_noFlagL`
(`Proofs/Lowering/Inv.lean`), for one slot at a time.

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

/-- One round of a loop. -/
theorem Keeps.iterStep {k : Slot} {v : U256} {bodyR postR : ℕ → Vars → Store → Res} {i : ℕ}
    {V : Vars} {σ : Store} (hb : Keeps k v (bodyR i V σ))
    (hp : ∀ V' σ', σ' k = v → Keeps k v (postR i V' σ')) :
    Keeps k v (Midfall.Ir.iterStep bodyR postR i V σ) := by
  unfold Midfall.Ir.iterStep
  cases h : bodyR i V σ with
  | next Vb σb => rw [h] at hb; exact hp Vb σb hb
  | «leave» Vb σb => rw [h] at hb; exact hb
  | reject => trivial
  | returned w σb => trivial

/-- All rounds of a loop. -/
theorem Keeps.forIter {k : Slot} {v : U256} {step : ℕ → Vars → Store → Res} :
    ∀ (n i : ℕ) (V : Vars) (σ : Store), σ k = v →
      (∀ j V' σ', j < i + n → σ' k = v → Keeps k v (step j V' σ')) →
      Keeps k v (Midfall.Ir.forIter step n i V σ)
  | 0, _, _, _, h, _ => h
  | n + 1, i, V, σ, h, hs => by
      simp only [Midfall.Ir.forIter]
      have h1 := hs i V σ (by omega) h
      cases he : step i V σ with
      | next V' σ' =>
          rw [he] at h1
          exact Keeps.forIter n (i + 1) V' σ' h1 fun j W τ hj hτ => hs j W τ (by omega) hτ
      | «leave» V' σ' => rw [he] at h1; exact h1
      | reject => trivial
      | returned w σ' => trivial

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

mutual
/-- **A statement changes only the slots of `slotsW`** (one slot `k`, for every start). -/
theorem keeps (C : Ctx) (env : ExecEnv) (ω : Oracle) (k : Slot) :
    (c : ACode) → ¬ slotsW c k → ∀ V σ, Keeps k (σ k) (c.sem C env ω V σ)
  | .letE .., _, _, _ | .let0 _, _, _, _ | .assign .., _, _, _ | .pop _, _, _, _
  | .leave, _, _, _ => rfl
  | .revert0, _, _, _ | .ret .., _, _, _ => trivial
  | .store _ reg i e, h, V, σ => by
      simp only [slotsW] at h
      simp only [ACode.sem, Keeps, Store.set]
      exact ite_eq_right h
  | .copyCd _ reg i src w, h, V, σ => by
      simp only [slotsW] at h
      exact setCd_other h
  | .copyM _ reg i _ reg' i' w, h, V, σ => by
      simp only [slotsW] at h
      exact setM_other h
  | .block b, h, V, σ => by
      simp only [slotsW] at h
      exact (keepsL C env ω k b h V σ).block
  | .ifNZ c b, h, V, σ => by
      simp only [slotsW] at h
      simp only [ACode.sem]
      split
      · exact (keepsL C env ω k b h V σ).block
      · rfl
  | .forN n init _ post body, h, V, σ => by
      simp only [slotsW, not_or, not_exists, not_and] at h
      simp only [ACode.sem]
      have hi := keepsL C env ω k init h.1 V σ
      split
      · rename_i Vi σi he
        rw [he] at hi
        refine (Keeps.forIter n 0 Vi σi hi fun j W τ hj hτ => ?_).block
        have hj' := h.2 j (by omega)
        refine Keeps.iterStep ?_ fun W' τ' hτ' => ?_
        · have := (keepsL C env ω k (body j) hj'.1 W τ).block (V := W)
          rwa [hτ] at this
        · have := (keepsL C env ω k (post j) hj'.2 W' τ').block (V := W')
          rwa [hτ'] at this
      · exact hi.block
  | .call decl rets f args inst, h, V, σ => by
      simp only [slotsW] at h
      simp only [ACode.sem]
      split
      · trivial
      · rename_i sig _
        have hb := (keepsL C env ω k inst h (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
          σ).block (V := fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
        split
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · trivial
        · trivial
  | .withCall decl x hv e f args inst, h, V, σ => by
      simp only [slotsW] at h
      simp only [ACode.sem]
      split
      · trivial
      · rename_i sig _
        have hb := (keepsL C env ω k inst h (fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
          σ).block (V := fnEnv sig (args.map (Midfall.Ir.AExpr.eval env V σ)))
        split
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · rename_i Ve σ' he; rw [he] at hb; exact hb
        · trivial
        · trivial
  | .callRevert s io, h, V, σ => by
      simp only [slotsW] at h
      simp only [ACode.sem]
      split
      · trivial
      · split
        · exact setOut_other h
        · trivial
  | .callFlag s x io, h, V, σ => by
      simp only [slotsW, not_or] at h
      simp only [ACode.sem]
      split
      · simp only [Keeps, Store.set]; exact ite_eq_right h.1
      · exact setOut_other h.2
  | .switch e n key arm, h, V, σ => by
      simp only [slotsW, not_exists, not_and] at h
      simp only [ACode.sem]
      refine (keepsL C env ω k (arm (selSw n key (e.eval env V σ))) (h _ ?_) V σ).block
      unfold selSw
      cases hf : (List.range n).find? fun j => decide (BitVec.ofNat 256 (key j) =
        e.eval env V σ) with
      | none => exact le_refl n
      | some j =>
          have := List.mem_of_find?_eq_some hf
          rw [List.mem_range] at this
          exact this.le
  | .codeCopy _ _ w, h, V, σ => by
      simp only [slotsW, not_exists] at h
      simp only [ACode.sem]
      split
      · rename_i ro _
        exact setCd_other fun ⟨j, _, hj⟩ => h _ _ hj
      · rfl
/-- **Code changes only the slots of `slotsWL`.** If a run of `cs` goes on, or leaves, every slot
    that the annotations of `cs` do not name as written has its old word. For every environment,
    every answer of the precompiles, and every start. -/
theorem keepsL (C : Ctx) (env : ExecEnv) (ω : Oracle) (k : Slot) :
    (cs : List ACode) → ¬ slotsWL cs k → ∀ V σ, Keeps k (σ k) (semL C env ω cs V σ)
  | [], _, _, _ => rfl
  | c :: cs, h, V, σ => by
      simp only [slotsWL, not_or] at h
      simp only [semL]
      have hc := keeps C env ω k c h.1 V σ
      cases he : c.sem C env ω V σ with
      | next V' σ' =>
          rw [he] at hc
          have := keepsL C env ω k cs h.2 V' σ'
          rwa [show σ' k = σ k from hc] at this
      | «leave» V' σ' => rw [he] at hc; exact hc
      | reject => trivial
      | returned w σ' => trivial
end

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
    σ (.mem "data" (ptSlot p q + j)) = wordFrom env.calldata (ptCptr p i + 32 * j)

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
