import Midfall.Proofs.Algebra.Stages.Direct.Gates
import Midfall.Proofs.Algebra.Stages.Quotient.DirectPlan
import Midfall.Proofs.QuotientPart
import Midfall.Proofs.Quotient.Direct.Recognize
import Midfall.Proofs.Quotient.Lines

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Values: the gates of a planned key

## Purpose
The gates' functions compute the values of the program's expressions, for the values that the
evaluations have in memory. This file proves that these are the identities of the typed stage: the
expressions are those of the key's gates, and memory has the proof's evaluations. Layer: algebra
(SPEC §10).

## Main definitions
* `readVal D σ s`: the scalar in the word that the program reads for `s`.

## Main statements
* `plan_addrOk`: an address of a planned program is 0 or one of the region `data`.
* `plan_reads`: **every word that the program can read is the canonical word of a scalar.**
* `valN_den`: a gate polynomial has the value that the interpreter's compiler gives it.
* `gates_vals`: **the identities of the program's gates are those of the typed stage**, in order.

## Proof strategy
`direct_gates` gives the typed identities as the values of the planner's polynomials, where a query
has the word at its address. The program reads the same word (`valN_den`), and the leaves that
it makes do not change values (`recognize_den`).

An evaluation that the proof does not have gets the address 0, and so word 0 of the region `data`.
This word is a challenge, so it is canonical too. No gate reads it.

## Assumptions
None.

## Not covered
The other identities: `Midfall/Proofs/Algebra/Stages/Quotient/`.

## References
`Midfall/Gen/Plan/Direct/Recognize.lean` (`gatePolys`, `program`), `Place.lean` (`readAddr`);
PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics.EVM (U256)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Direct
open Midfall.Gen (Plan DirectPlan)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages Midfall.Proofs.Quotient
open Midfall.Proofs.Quotient.Direct
open Midfall.Assumptions (r)

/-- **The scalar in the word that the program reads for `s`.** -/
def readVal (D : Placed r) (σ : Store) (s : Read) : Scal :=
  ((σ (.mem "data" (D.dataAt s))).toNat : Fr r)

/-- **Where an evaluation has its address from**: the layout's lists, or `INSTANCE_EVAL_MPTR`. -/
theorem readAddr_spec {cs : ConstraintSystem (Fr r)} {L : QLayout} {s : Read} {a : Nat}
    (h : readAddr cs L s = some a) :
    (∃ c rot, L.advice c rot = some a) ∨ (∃ c rot, L.fixed c rot = some a) ∨
      (∃ c rot, L.committed c rot = some a) ∨ (∃ i, L.challenge i = some a) ∨
        a = L.token instanceEvalToken := by
  cases s with
  | advice c rot =>
      simp only [readAddr, evalWord] at h
      split at h <;> simp_all [Except.toOption, EvalWord.addr]
      exact .inl ⟨c, rot, by assumption⟩
  | fixed c rot =>
      simp only [readAddr, evalWord] at h
      split at h
      · simp [Except.toOption] at h
      · split at h <;> simp_all [Except.toOption, EvalWord.addr]
        exact .inr (.inl ⟨c, rot, by assumption⟩)
  | inst c rot =>
      simp only [readAddr, evalWord] at h
      split at h
      · split at h <;> simp_all [Except.toOption, EvalWord.addr]
        exact .inr (.inr (.inl ⟨c, rot, by assumption⟩))
      · simp only [Except.toOption, Option.join_some, Option.map_some, EvalWord.addr,
          Option.some.injEq] at h
        exact .inr (.inr (.inr (.inr h.symm)))
  | challenge i =>
      simp only [readAddr, evalWord] at h
      split at h <;> simp_all [Except.toOption, EvalWord.addr]
      exact .inr (.inr (.inr (.inl ⟨i, by assumption⟩)))

section
variable {G : Type} {p : Plan} {d : DirectPlan} {vk : VerifyingKey (Fr r) G}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- An address of the layout is in the region `data` of the map. -/
theorem readAddr_in {s : Read} {a : Nat} (h : readAddr p.input.vk.cs p.qLayout s = some a) :
    InMap p.quotientMap a := by
  have hP := places_plan p
  rcases readAddr_spec h with ⟨c, rot, h⟩ | ⟨c, rot, h⟩ | ⟨c, rot, h⟩ | ⟨i, h⟩ | rfl
  · exact hP.advice _ _ _ h
  · exact hP.fixed _ _ _ h
  · exact hP.committed _ _ _ h
  · exact hP.challenge _ _ h
  · exact slot_inMap p .instanceEval

/-- **An address of a planned program is 0 or one of the region `data`.** -/
theorem plan_addrOk : AddrOk (p.placed d) := by
  -- Strategy: the key's payload is below the region and has more than 32 words.
  refine ⟨?_, fun s => ?_⟩
  · have h1 : p.quotientMap.dataBase = p.addresses.vkMptr + 32 * p.addresses.payloadWords := rfl
    have h2 : p.addresses.payloadWords = Midfall.Gen.vkHeaderWords + p.quotient.consts +
      p.quotient.programWords + 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
    have h3 : Midfall.Gen.vkHeaderWords = 32 := rfl
    change 32 < p.quotientMap.dataBase
    omega
  · change (readAddr p.input.vk.cs p.qLayout s).getD 0 = 0 ∨
      p.quotientMap.dataBase ≤ (readAddr p.input.vk.cs p.qLayout s).getD 0
    cases h : readAddr p.input.vk.cs p.qLayout s with
    | none => exact .inl rfl
    | some a => exact .inr (readAddr_in h).1

/-- **Every word that the program can read is the canonical word of a scalar.** -/
theorem plan_reads {σ : Store} (h : QuotIn p (rd, lg) σ) (s : Read) :
    σ (.mem "data" ((p.placed d).dataAt s)) = wd (readVal (p.placed d) σ s) := by
  -- Strategy: it is enough that the word is the word of some scalar. An address of the layout is
  -- that of an evaluation, of a challenge, or `INSTANCE_EVAL_MPTR`; no address gives word 0.
  suffices hv : ∃ v : Scal, σ (.mem "data" ((p.placed d).dataAt s)) = wd v by
    obtain ⟨v, hv⟩ := hv
    rw [readVal, hv, wd_toNat, ZMod.natCast_zmod_val]
  have he : ∀ {c rot a}, p.evalPtr? c rot = some a → ∃ v : Scal,
      σ (.mem "data" (datIx p a)) = wd v := by
    intro c rot a ha
    obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.1 ha
    exact ⟨_, h.evals i (idxOf_of_idxOf? hi).2⟩
  have hc : ∀ i, datIx p (p.addresses.challengeMptr + 32 * i) = i := fun i => by
    have : p.layout.challengeMptr = p.addresses.challengeMptr := rfl
    simp only [datIx, dataIx, this]; omega
  change ∃ v : Scal, σ (.mem "data" (datIx p ((readAddr p.input.vk.cs p.qLayout s).getD 0))) = wd v
  cases ha : readAddr p.input.vk.cs p.qLayout s with
  | none =>
      have h0 : datIx p 0 = 0 := by simp [datIx, dataIx]
      rw [Option.getD_none, h0]
      by_cases hu : p.layout.userChallenges = 0
      · have ht : slotIx p .theta = 0 := by
          have := datIx_theta p 0
          rw [hu] at this
          exact this
        exact ⟨_, ht ▸ h.theta⟩
      · exact ⟨_, h.user 0 (Nat.pos_of_ne_zero hu)⟩
  | some a =>
      rw [Option.getD_some]
      rcases readAddr_spec ha with ⟨c, rot, h'⟩ | ⟨c, rot, h'⟩ | ⟨c, rot, h'⟩ | ⟨i, h'⟩ | rfl
      · exact he h'
      · exact he h'
      · exact he h'
      · obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 h'
        exact ⟨_, by rw [hc]; exact h.user j (idxOf_of_idxOf? hj).2⟩
      · exact ⟨_, h.instEval⟩

/-- **A gate polynomial has the same value for the program as for the interpreter's compiler**: both
    read a column from the same word.

    `h`: every query of the polynomial has its word. -/
theorem valN_den {L : QLayout} {cs : ConstraintSystem (Fr r)} {D : Placed r} {σ : Store}
    (ha : D.addr = fun s => (readAddr cs L s).getD 0) {n : NExpr}
    (h : QueriesOk cs L (dataMem D.A.dataBase σ) n) :
    valN (readVal D σ) n = n.den r (dataMem D.A.dataBase σ) := by
  -- Strategy: induction; the name of a query says which evaluation it is.
  induction n with
  | const c => rfl
  | selector s => rfl
  | col k c rot w =>
      obtain ⟨k', c', rot', e, hw⟩ := h.1
      obtain ⟨rfl, rfl, hrot⟩ := colVar_inj e
      have hw : evalWord cs L k c rot = .ok (some w) := by
        rw [evalWord_shown, hrot, ← evalWord_shown, hw]
      have h4 : readAddr cs L (readOf k c rot) = some w.addr := by
        cases k with
        | challenge =>
            have hw : evalWord cs L .challenge c 0 = .ok (some w) := hw
            simp [readAddr, readOf, hw, Except.toOption]
        | _ => simp [readAddr, readOf, hw, Except.toOption]
      simp only [valN, readVal, Placed.dataAt, ha, h4, Option.getD_some, NExpr.den]
  | neg a iha => simp only [valN, NExpr.den, iha h]
  | sum a b iha ihb => simp only [valN, NExpr.den, iha h.1, ihb h.2]
  | prod a b iha ihb => simp only [valN, NExpr.den, iha h.1, ihb h.2]
  | scaled a c iha => simp only [valN, NExpr.den, iha h.1]

/-- **The identities of the program's gates are those of the typed stage**, in the same order and
    with the same targets. -/
theorem gates_vals (S : QCommon p vk d.perm d.lookups d.trash) (hd : p.directPlan = .ok d)
    {σ : Store} (h : QuotIn p (rd, lg) σ) :
    gateVals (readVal (p.placed d) σ) d.program.gates =
      gateIdsT (idInOf p.protocol vk rd lg) vk.cs := by
  -- Strategy: `direct_gates`, one identity after the other; the leaves do not change a value.
  have hv := direct_gates hd S h
  rw [gateVals]
  generalize gateIdsT _ vk.cs = ids at hv
  generalize d.program.gates = gs at hv
  induction hv with
  | nil => rfl
  | cons h4 _ ih =>
      obtain ⟨h5, n, h6, h7, h8⟩ := h4
      rw [List.map_cons, ih, h6, recognize_den,
        valN_den (cs := vk.cs) (L := p.qLayout) (D := p.placed d) (by rw [← S.cs]; rfl) h8]
      exact congrArg (· :: _) (Prod.ext h5.symm h7.symm)

end

end Midfall.Proofs.Algebra.Stages.Direct
