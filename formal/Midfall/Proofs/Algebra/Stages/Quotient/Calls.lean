import Midfall.Gen.Plan.Build
import Midfall.Proofs.Code
import Midfall.Proofs.Quotient.Gates

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Calls: the functions that the families call

## Purpose
The bodies of the permutation argument, the lookups and the trash arguments call at most one
function, `q_pow5`. The interpreter's contract declares every helper that its lines call. The direct
quotient declares `q_pow5`, if a body calls it, and no `q_limb7`; so its proofs need that no body
calls `q_limb7`. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `Pow5Only c`: the statements `c` call no function but `q_pow5`.

## Main statements
* `permBody_calls`, `lookupBody_calls`, `trash_calls`: **the three bodies call no function but
  `q_pow5`.**

## Proof strategy
The printer of expressions (`VExpr.emit`, `compress`) adds lines, none of which is a call of
`q_limb7`: that call is made by a later pass, for gates only. All other statements of the bodies are
without calls.

## Assumptions
None.

## Not covered
Whether a body calls `q_pow5` at all.

## References
`Midfall/Ir/Blocks/Quotient/{Emit,Steps,Permutation,Lookup}.lean`;
`Midfall/Gen/Plan/Direct/Parts.lean` (`directBlock`); PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen.Quotient (callsL callsP)
open Midfall.Proofs Midfall.Proofs.Quotient

/-- **The statements call no function but `q_pow5`.** -/
def Pow5Only (c : List PCode) : Prop := ∀ f ∈ callsL c, f = qPow5PF.name

/-- Statements one after the other. -/
theorem Pow5Only.append {a b : List PCode} (ha : Pow5Only a) (hb : Pow5Only b) :
    Pow5Only (a ++ b) := by
  intro f h
  rw [callsL_append, List.mem_append] at h
  exact h.elim (ha f) (hb f)

/-- No statement, no call. -/
theorem Pow5Only.nil : Pow5Only [] := by simp [Pow5Only, callsL]

/-- One statement before others. -/
theorem Pow5Only.cons {c : PCode} {b : List PCode} (hc : Pow5Only [c]) (hb : Pow5Only b) :
    Pow5Only (c :: b) := .append hc hb

/-- Statements in braces. -/
theorem Pow5Only.block {c : List PCode} (h : Pow5Only c) : Pow5Only [.block c] := by
  simpa [Pow5Only, callsL, callsP] using h

/-- A list of statements, each of which calls no other function. -/
theorem Pow5Only.of_all {c : List PCode} (h : ∀ x ∈ c, Pow5Only [x]) : Pow5Only c := by
  induction c with
  | nil => exact .nil
  | cons a c ih => exact .cons (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- Statements without a call. -/
theorem Pow5Only.of_nil {c : List PCode} (h : callsL c = []) : Pow5Only c := by simp [Pow5Only, h]

/-! ### The lines of an expression -/

/-- **No line calls `q_limb7`.** -/
def NoLimb (ls : List QStep) : Prop := ∀ s ∈ ls, s.helper = none ∨ s.helper = some qPow5PF

/-- Such lines are statements that call no function but `q_pow5`. -/
theorem NoLimb.calls {ls : List QStep} (h : NoLimb ls) (F : Folding) (m : MainMap) (d : Nat) :
    Pow5Only (ls.map (QStep.toPCode d (F.pow5PF m))) := by
  refine .of_all ?_
  rw [List.forall_mem_map]
  intro s hs
  have h1 := h s hs
  cases s <;> cases F <;>
    simp_all [QStep.toPCode, Pow5Only, callsL, callsP, QStep.helper, Folding.pow5PF, qPow5DirectPF,
      qPow5PF, qLimb7PF]

/-- A line that is no call of `q_limb7`, whatever its variable is. -/
def PlainLine (f : String → QStep) : Prop :=
  ∀ x, (f x).helper = none ∨ (f x).helper = some qPow5PF

/-- A new line. -/
theorem NoLimb.fresh {n : Names} {f : String → QStep} (h : NoLimb n.lines) (hf : PlainLine f) :
    NoLimb (n.fresh f).2.lines := by
  simp only [Names.fresh, NoLimb, List.forall_mem_append, List.forall_mem_singleton]
  exact ⟨h, hf _⟩

/-- The line of a value. -/
theorem NoLimb.bind {n : Names} {f : String → QStep} {x : Option String} (h : NoLimb n.lines)
    (hf : PlainLine f) : NoLimb (n.bind f x).2.lines := by
  unfold Names.bind
  split
  · exact h
  · split
    · simp only [NoLimb, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨h, hf _⟩
    · exact h.fresh hf

/-- **The lines of a value have no call of `q_limb7`.** -/
theorem NoLimb.emit (e : VExpr) : ∀ {n : Names}, NoLimb n.lines → NoLimb (e.emit n).2.lines := by
  induction e with
  | lit c | word x w => exact fun h => h.bind fun _ => .inl rfl
  | neg a ih => exact fun h => (ih h).bind fun _ => .inl rfl
  | pow5 a ih => exact fun h => (ih h).bind fun _ => .inr rfl
  | add a b iha ihb | mul a b iha ihb => exact fun h => (ihb (iha h)).bind fun _ => .inl rfl
  | mul3 a b c iha ihb ihc => exact fun h => (ihc (ihb (iha h))).bind fun _ => .inl rfl

/-- **The lines of a compressed list have no call of `q_limb7`.** -/
theorem NoLimb.compress (h : Bool) (ch : String) : ∀ (es : List NExpr) (acc : Option String)
    {n : Names}, NoLimb n.lines → NoLimb (compress h ch es acc n).2.lines
  | [], some _, _, hn => hn
  | [], none, _, hn => hn.fresh fun _ => .inl rfl
  | e :: es, _, _, hn => NoLimb.compress h ch es _ ((NoLimb.emit (e.eval h) hn).fresh
      fun _ => .inl rfl)

/-- No line at the start. -/
theorem NoLimb.nil : NoLimb ({} : Names).lines := by simp [NoLimb]

/-! ### The three bodies -/

section
variable (P : NativePlan)

/-- The fold calls no function. -/
theorem fold_calls (s : FoldSite) (v : String) : callsL (foldPC P s v) = [] := by
  unfold foldPC familyFoldPC
  cases P.fold <;> simp [mainFoldPC, advancePC, callsL, callsP]

/-- A table filled from memory calls no function. -/
theorem copyRuns_calls (d : Nat) (dst : String) (k0 : Nat) (pfx : String) :
    ∀ (fuel k : Nat) (es : List CopyEntry), callsL (copyRunsPC d dst k0 pfx fuel k es) = []
  | 0, _, _ => by simp [copyRunsPC, callsL]
  | _ + 1, _, [] => by simp [copyRunsPC, callsL]
  | fuel + 1, k, e :: es => by
      have h1 := copyRuns_calls d dst k0 pfx fuel
      unfold copyRunsPC
      split
      · dsimp only
        rw [apply_ite callsL]
        simp [callsL, callsP, copyRunPC, cloopPC, h1]
      · simp [callsL, callsP, h1]

/-- **The permutation's body calls no function.** -/
theorem permBody_calls (pp : PermPlan) : Pow5Only (permBodyPC P pp) := by
  refine .of_nil ?_
  unfold permBodyPC permContPC
  split
  · rfl
  · split <;>
      simp [callsL, callsP, callsL_append, permHeadPC, permTablesPC, permBoundaryPC, permSetsPC,
        cloopPC, copyRuns_calls, fold_calls, permColPC]

/-- The lines of a scope. -/
theorem code_calls {n : Names} (h : NoLimb n.lines) : Pow5Only (n.code P) :=
  h.calls P.fold P.toMainMap P.dataBase

/-- The table of a chunk's inputs, input by input. -/
theorem inputList_calls : ∀ (i : Nat) (es : List (List NExpr)) {n : Names}, NoLimb n.lines →
    Pow5Only (inputListPC P i es n)
  | _, [], _, _ => .nil
  | i, e :: es, n, h => by
      have h1 := NoLimb.compress P.pow5 "q_lookup_theta" e none h
      unfold inputListPC
      exact .append (NoLimb.calls (fun s hs => h1 s (List.mem_of_mem_drop hs)) P.fold _ _)
        (.cons (.of_nil (by simp [callsL, callsP])) (inputList_calls (i + 1) es h1))

/-- The table of a chunk's inputs. -/
theorem inputs_calls (es : List (List NExpr)) : Pow5Only (inputsPC P es) := by
  unfold inputsPC
  split
  · exact .append (code_calls P ((NoLimb.compress _ _ _ _ .nil).fresh fun _ => .inl rfl))
      (.of_nil (by simp [callsL, callsP, cloopPC]))
  · exact inputList_calls P 0 es .nil

/-- The identity of one chunk. -/
theorem lkChunk_calls (M : Nat) (es : List (List NExpr)) (h : EvalWord) (j : Nat) :
    Pow5Only [lkChunkPC P M es h j] := by
  unfold lkChunkPC
  refine .block (.append ?_ (.of_nil (fold_calls ..)))
  split
  · exact .of_nil (by simp [callsL, callsP])
  · exact .append (code_calls P (NoLimb.compress _ _ _ _ .nil)) (.of_nil (by simp [callsL, callsP]))
  · exact .append (.append (inputs_calls P _) (.of_nil (by
      simp [productsPC, callsL, callsP, cloopPC]))) (.of_nil (by simp [callsL, callsP]))

/-- The identity of the accumulator. -/
theorem lkAcc_calls (l : LookupPlan) : Pow5Only [lkAccPC P l] := by
  have h1 : ∀ hs : List EvalWord, callsL (hs.map fun h' => PCode.assign "q_lookup_sum_h"
      (.op3 .addmod (pv "q_lookup_sum_h") (h'.loadPE P.dataBase) (pv "r"))) = [] := by
    intro hs
    induction hs with
    | nil => rfl
    | cons h hs ih => simp [callsL, callsP, ih]
  unfold lkAccPC
  refine .block (.append (.append (.append ?_ (code_calls P (NoLimb.compress _ _ _ _
    (NoLimb.emit _ .nil)))) (.of_nil (by simp [callsL, callsP]))) (.of_nil (fold_calls ..)))
  cases l.hs with
  | nil => exact .nil
  | cons h hs => exact .of_nil (by simp [callsL, callsP, h1])

/-- **The lookups' body calls no function but `q_pow5`.** -/
theorem lookupBody_calls (ls : List LookupPlan) : Pow5Only (lookupBodyPC P ls) := by
  unfold lookupBodyPC
  split
  · exact .nil
  · refine .block (.append (.of_nil (by simp [lookupHeadPC, callsL, callsP])) (.of_all ?_))
    rw [List.forall_mem_map]
    intro l _
    refine .block (.append (.cons (.of_nil ?_) (.of_all ?_)) (lkAcc_calls P l))
    · simp [lkBoundaryPC, callsL, callsP, fold_calls]
    · rw [List.forall_mem_map]
      exact fun c _ => lkChunk_calls P _ _ _ _

end

/-- **The trash block calls no function but `q_pow5`**, for planned trash arguments, whatever the
    numbers of their identities are. -/
theorem trash_calls {p : ℕ} {cs : Midfall.Halo2.ConstraintSystem (Midfall.Fr p)}
    {W : Midfall.Gen.Quotient.QWords} {ts ts' : List QTrash}
    (h : Midfall.Gen.Quotient.trashTerms cs W = .ok ts)
    (hs : List.Forall₂ (fun t' t => t' = { t with first := t'.first }) ts' ts) (m : MainMap)
    (F : Folding) (tau : Nat) : Pow5Only [trashPC m F tau ts'] := by
  -- Strategy: the planned lines of an argument come from the printer of expressions.
  have h1 : ∀ t ∈ ts, NoLimb t.steps := by
    unfold Midfall.Gen.Quotient.trashTerms at h
    dsimp only at h
    split at h
    · cases h
    intro t ht
    obtain ⟨x, -, h2⟩ := forall₂_mem (mapM_ok h) t ht
    obtain ⟨es, -, h2⟩ := bind_ok h2
    obtain ⟨s, -, h2⟩ := bind_ok h2
    cases h2
    exact NoLimb.emit _ (NoLimb.compress _ _ _ _ .nil)
  refine .block (.cons (.of_nil (by simp [callsL, callsP])) (.of_all ?_))
  rw [List.forall_mem_map]
  intro t ht
  obtain ⟨t₀, h2, h3⟩ : ∃ t₀ ∈ ts, t = { t₀ with first := t.first } := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
    have hi' : i < ts.length := hs.length_eq ▸ hi
    exact ⟨ts[i], List.getElem_mem hi', (List.forall₂_iff_get.1 hs).2 i hi hi'⟩
  have h4 : NoLimb t.steps := by rw [h3]; exact h1 t₀ h2
  refine .block (.append (.append (h4.calls F m _) (.of_nil (by simp [callsL, callsP])))
    (.of_nil ?_))
  cases F <;> simp [familyFoldPC, mainFoldPC, advancePC, callsL, callsP]

end Midfall.Proofs.Algebra.Stages
