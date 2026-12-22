import Midfall.Gen.Plan.Quotient.Parts
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Compile
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Names

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Choice: native gates at moved addresses

## Purpose
The planner chooses which gates are written as Yul from the estimated gas and size. It makes the
same choice when all addresses are moved. Layer: coverage (SPEC §3, §11).

## Main definitions
* `MovedQ d L L'`: `MovedL` and the word of the public inputs' evaluation moved too.

## Main statements
* `lowerN_up`, `gateIdent_up`: a gate's polynomial and its lines, moved.
* `gateIdent_fits`, `lower_fits`: its words can be moved when its addresses are in range.
* `unbound_up`: a name is missing in both or in none.
* `candidateOf_up`, `allCandidates_up`: **the same candidates, with the same savings.**

## Proof strategy
A candidate is made of the estimate for the interpreter, which counts instructions (`identityC_up`,
`instrGas_up`), and the estimate for the lines (`estimate_up`).

## Assumptions
Addresses in range before and after moving.

## Not covered
Whether the lines are good code: that is the correctness of the block, not coverage.

## References
`Midfall/Gen/Plan/Quotient/Choice.lean` (the Rust lines are in its docstrings).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2
open Midfall.Proofs.Quotient

/-! ### Passes that can fail -/

section
variable {ε α β : Type} {f : α → Except ε β}

/-- A pass whose steps succeed succeeds. -/
theorem mapM_total {l : List α} (h : ∀ a ∈ l, ∃ b, f a = .ok b) : ∃ r, l.mapM f = .ok r := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    obtain ⟨b, hb⟩ := h a (List.mem_cons_self ..)
    obtain ⟨r, hr⟩ := ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    exact ⟨b :: r, by rw [List.mapM_cons, hb, hr]; rfl⟩

/-- Every result comes from a member. -/
theorem mem_result {l : List α} {r : List β} (h : List.Forall₂ (fun a b => f a = .ok b) l r) :
    ∀ b ∈ r, ∃ a ∈ l, f a = .ok b := by
  induction h with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons h _ ih =>
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨a, ha, h'⟩ := ih b hb
      exact ⟨a, List.mem_cons_of_mem _ ha, h'⟩

/-- Every member has a result. -/
theorem mem_source {l : List α} {r : List β} (h : List.Forall₂ (fun a b => f a = .ok b) l r) :
    ∀ a ∈ l, ∃ b ∈ r, f a = .ok b := by
  induction h with
  | nil => exact fun _ h => absurd h List.not_mem_nil
  | cons h _ ih =>
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, List.mem_cons_self .., h⟩
    · obtain ⟨b, hb, h'⟩ := ih a ha
      exact ⟨b, List.mem_cons_of_mem _ hb, h'⟩

/-- Two passes over the same list whose steps correspond, correspond. -/
theorem mapM_congr_up {β' : Type} {f' : α → Except ε β'} (u : β → β') {l : List α}
    (h : ∀ a ∈ l, f' a = (f a).map u) : l.mapM f' = (l.mapM f).map (List.map u) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h a (List.mem_cons_self ..),
      ih fun a ha => h a (List.mem_cons_of_mem _ ha)]
    cases f a <;> cases l.mapM f <;> rfl

end

/-! ### The polynomials of the emitter -/

/-- **The addresses `L'` are those of `L`, all `d` bytes higher**, the named word included. -/
structure MovedQ (d : Nat) (L L' : QLayout) : Prop extends MovedL d L L' where
  /-- The evaluation of the public instances. -/
  token : L'.token instanceEvalToken = L.token instanceEvalToken + d

section
variable {p : ℕ} {d : Nat} {cs : ConstraintSystem (Fr p)} {L L' : QLayout}

/-- The word of an evaluation in the moved table is the moved word, and it is missing in both or in
    none. -/
theorem evalWord_up (h : MovedQ d L L') (k : ColKind) (c : Nat) (rot : Int) :
    evalWord cs L' k c rot = (evalWord cs L k c rot).map (Option.map (EvalWord.up d)) := by
  cases k with
  | advice => simp only [evalWord, h.advice]; cases L.advice c rot <;> rfl
  | fixed => simp only [evalWord, h.fixed]; split <;> [rfl; (cases L.fixed c rot <;> rfl)]
  | «instance» =>
    simp only [evalWord, h.committed, h.numCommitted, h.token]
    split
    · cases L.committed c rot <;> rfl
    · rfl
  | challenge => simp only [evalWord, h.challenge]; cases L.challenge c <;> rfl

/-- A query with the moved table is the moved query, and it is refused in both or in none. -/
theorem queryN_up (h : MovedQ d L L') (b : Bool) (k : ColKind) (c : Nat) (rot : Int) :
    queryN cs L' b k c rot = (queryN cs L b k c rot).map (NExpr.up d) := by
  unfold queryN
  split
  · rw [evalWord_up h]
    cases evalWord cs L k c rot with
    | error e => rfl
    | ok w => cases w <;> rfl
  · rfl

/-- **A polynomial for the emitter**, read with the moved table, is the moved polynomial. -/
theorem lowerN_up (h : MovedQ d L L') (e : Expression (Fr p)) :
    lowerN cs L' e = (lowerN cs L e).map (NExpr.up d) := by
  induction e with
  | constant c => rfl
  | selector s => rfl
  | fixed q | advice q | «instance» q => exact queryN_up h _ _ _ _
  | challenge c => exact queryN_up h _ _ _ _
  | negated a ih | scaled a c ih => simp only [lowerN, ih]; cases lowerN cs L a <;> rfl
  | sum a b iha ihb | product a b iha ihb =>
    simp only [lowerN, iha, ihb]; cases lowerN cs L a <;> cases lowerN cs L b <;> rfl

/-! ### The range of the addresses -/

/-- The addresses printed as numbers are in range before and after the move. -/
theorem nfits_of_addrs {e : NExpr} (h : ∀ a ∈ e.addrs, InRange a ∧ InRange (a + d)) :
    NFits d e := by
  induction e with
  | const | selector => trivial
  | col k i rot w =>
    cases w with
    | «at» a => exact h a (List.mem_singleton.2 rfl)
    | sym s a => trivial
  | neg a ih | scaled a c ih => exact ih h
  | sum a b iha ihb | prod a b iha ihb =>
    exact ⟨iha fun x hx => h x (List.mem_append_left _ hx),
      ihb fun x hx => h x (List.mem_append_right _ hx)⟩

/-- **What the compiler's form of a polynomial reads is in range** when what the emitter's form
    reads is: both take the addresses from the same table. -/
theorem lower_fits {e : Expression (Fr p)} {x : QExpr (Fr p)} {y : NExpr}
    (hx : lower cs L e = .ok x) (hy : lowerN cs L e = .ok y) (h : NFits d y) :
    x.AllMem (Fits d) := by
  have hf : ∀ a, WordFits d (.at a) → Fits d (.lit a) := fun a h => by
    have := h.2.2; change a + d ≤ 65535; omega
  induction e generalizing x y with
  | constant c => cases hx; trivial
  | selector s => cases hx
  | fixed q =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord] at hy
    split at hx
    · next hq =>
      rw [ite_eq_left hq] at hy
      split at hx
      · cases hx; trivial
      · next hs =>
        rw [ite_eq_right hs] at hy
        cases ha : L.fixed q.columnIndex q.rotation.int with
        | none => rw [ha] at hx; cases hx
        | some a => rw [ha] at hx hy; cases hx; cases hy; exact hf a h
    · cases hx
  | advice q =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord] at hy
    split at hx
    · next hq =>
      rw [ite_eq_left hq] at hy
      cases ha : L.advice q.columnIndex q.rotation.int with
      | none => rw [ha] at hx; cases hx
      | some a => rw [ha] at hx hy; cases hx; cases hy; exact hf a h
    · cases hx
  | «instance» q =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord] at hy
    split at hx
    · next hq =>
      rw [ite_eq_left hq] at hy
      split at hx
      · next hs =>
        rw [ite_eq_left hs] at hy
        cases ha : L.committed q.columnIndex q.rotation.int with
        | none => rw [ha] at hx; cases hx
        | some a => rw [ha] at hx hy; cases hx; cases hy; exact hf a h
      · cases hx; trivial
    · cases hx
  | challenge c =>
    simp only [lower] at hx
    simp only [lowerN, queryN, evalWord] at hy
    cases ha : L.challenge c.index with
    | none => rw [ha] at hx; cases hx
    | some a => rw [ha] at hx hy; cases hx; cases hy; exact hf a h
  | negated a ih =>
    obtain ⟨x', hx', hx⟩ := bind_ok hx
    obtain ⟨y', hy', hy⟩ := bind_ok hy
    cases hx; cases hy
    exact (ih hx' hy' h : x'.AllMem (Fits d))
  | scaled a c ih =>
    obtain ⟨x', hx', hx⟩ := bind_ok hx
    obtain ⟨y', hy', hy⟩ := bind_ok hy
    cases hx; cases hy
    exact ⟨ih hx' hy' h, trivial⟩
  | sum a b iha ihb | product a b iha ihb =>
    obtain ⟨x1, hx1, hx⟩ := bind_ok hx
    obtain ⟨x2, hx2, hx⟩ := bind_ok hx
    obtain ⟨y1, hy1, hy⟩ := bind_ok hy
    obtain ⟨y2, hy2, hy⟩ := bind_ok hy
    cases hx; cases hy
    exact ⟨iha hx1 hy1 h.1, ihb hx2 hy2 h.2⟩

/-! ### A gate's identity -/

/-- **The generated lines of a gate** at moved addresses: the same lines and names, moved. -/
theorem gateIdent_up (e : NExpr) (t : Target) (gap : Option Nat) :
    gateIdent (e.up d) t gap = (gateIdent e t gap).up d := by
  have := emit_up (d := d) (e.eval false) {}
  rw [show Names.up d {} = {} from rfl] at this
  simp only [gateIdent, eval_up, this, QIdent.up, Names.up, List.length_map, fuseLimb7_up]

/-- What stays after a search for a product are lines of the list. -/
theorem nextMul_keep {P : QStep → Prop} {c n : Nat} {s : Seen} {x : String} {a : QArg} {s' : Seen}
    (hs : (∀ l ∈ s.keep, P l) ∧ ∀ l ∈ s.rest, P l) (h : nextMul c n s = some (x, a, s')) :
    (∀ l ∈ s'.keep, P l) ∧ ∀ l ∈ s'.rest, P l := by
  induction n generalizing s with
  | zero => cases h
  | succ n ih =>
    obtain ⟨k, K, r⟩ := s
    cases r with
    | nil => cases h
    | cons l r =>
      simp only [nextMul] at h
      have hr : ∀ l ∈ r, P l := fun x hx => hs.2 x (List.mem_cons_of_mem _ hx)
      split at h
      · cases h; exact ⟨hs.1, hr⟩
      · refine ih ⟨fun x hx => ?_, hr⟩ h
        rcases List.mem_append.1 hx with hx | hx
        · exact hs.1 x hx
        · rw [List.mem_singleton.1 hx]; exact hs.2 l (List.mem_cons_self ..)

/-- What stays after a chain are lines of the list. -/
theorem chain_keep {P : QStep → Prop} {cs : List Nat} {acc : Option String} {s : Seen}
    {r : String × String × List QArg × Seen}
    (hs : (∀ l ∈ s.keep, P l) ∧ ∀ l ∈ s.rest, P l) (h : chain cs acc s = some r) :
    (∀ l ∈ r.2.2.2.keep, P l) ∧ ∀ l ∈ r.2.2.2.rest, P l := by
  induction cs generalizing acc s r with
  | nil => cases h
  | cons c cs ih =>
    simp only [chain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨m, a, s1⟩, h1, h⟩ := h
    have H := nextMul_keep hs h1
    dsimp only at h
    split at h
    · next x l r' ls hl =>
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨o, -, u, -, h⟩ := h
      have H' : (∀ l ∈ s1.keep, P l) ∧ ∀ l ∈ ls, P l :=
        ⟨H.1, fun x hx => H.2 x (by rw [hl]; exact List.mem_cons_of_mem _ hx)⟩
      split at h
      · cases h; exact H'
      · simp only [Option.bind_eq_some_iff] at h
        obtain ⟨q, hq, h⟩ := h
        cases h
        exact ih (s := { s1 with rest := ls }) (r := q) H' hq
    · cases h

/-- The replacement of chains keeps loads of the list only, so the lines stay movable. -/
theorem fuseLimb7_fits (n : Nat) (K : Known) {ls : List QStep} (h : ∀ l ∈ ls, StepFits d l) :
    ∀ l ∈ fuseLimb7 n K ls, StepFits d l := by
  induction n generalizing K ls with
  | zero => exact h
  | succ n ih =>
    cases ls with
    | nil => exact h
    | cons l ls =>
      have hc : ∀ w s, fuseChain w K (l :: ls) = some s →
          (∀ l ∈ s.keep, StepFits d l) ∧ ∀ l ∈ s.rest, StepFits d l := by
        intro w s hs
        unfold fuseChain at hs
        split at hs
        · next hch =>
          have := chain_keep (P := StepFits d) (s := ⟨[], K, l :: ls⟩)
            ⟨fun _ h => absurd h List.not_mem_nil, h⟩ hch
          cases hs
          refine ⟨fun x hx => ?_, this.2⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact this.1 x hx
          · rw [List.mem_singleton.1 hx]; trivial
        · cases hs
      simp only [fuseLimb7]
      split
      · next s hs =>
        have H : (∀ l ∈ s.keep, StepFits d l) ∧ ∀ l ∈ s.rest, StepFits d l := by
          cases h1 : fuseChain false K (l :: ls) with
          | some s' => rw [h1] at hs; cases hs; exact hc _ _ h1
          | none => rw [h1] at hs; exact hc _ _ hs
        intro x hx
        rcases List.mem_append.1 hx with hx | hx
        exacts [H.1 x hx, ih _ H.2 x hx]
      · intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · exact h _ (List.mem_cons_self ..)
        · exact ih _ (fun x hx => h x (List.mem_cons_of_mem _ hx)) x hx

/-- The lines of a gate read the gate's words. -/
theorem gateIdent_fits {e : NExpr} (h : NFits d e) (t : Target) (gap : Option Nat) :
    ∀ s ∈ (gateIdent e t gap).steps, StepFits d s :=
  fuseLimb7_fits _ _ (emit_fits (eval_fits h) fun _ h => absurd h List.not_mem_nil)

/-! ### The names that are read -/

/-- A name is missing in moved lines exactly when it is missing in the lines. -/
theorem unbound_up (res : String) (ss : List QStep) (b : List String) :
    unbound res b (ss.map (QStep.up d)) = unbound res b ss := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    have : (s.up d).reads = s.reads := by cases s <;> rfl
    rw [List.map_cons, unbound, unbound, this, dst_up, ih]

/-! ### The choice of the native gates -/

/-- The planner's estimate for an instruction does not depend on the address. -/
theorem instrGas_up (i : CInstr) : instrGas (i.up d) = instrGas i := by
  have h1 := length_encode_up (d := d) i
  have h2 := op_up (d := d) i
  cases i with
  | base i =>
    cases i with
    | runProdConst ts => simp only [CInstr.up, QInstr.up, instrGas, List.length_map]
    | _ =>
      first | rfl | (simp only [CInstr.up, QInstr.up] at h1 h2 ⊢; simp only [instrGas, h1, h2])
  | runConstMem ts => simp only [CInstr.up, instrGas, List.length_map]
  | _ =>
    first | rfl | (simp only [CInstr.up] at h1 h2 ⊢; simp only [instrGas, h1, h2])

/-- The numbers of a gate, from its code and the estimate of its Yul. -/
theorem candidateOf_eq (i : Nat) (g : GateId p) (e : NExpr) :
    candidateOf i g e = (identityC g (some 0) []).map fun r =>
      ⟨i, (encodeC r.1).length, linesBytes (estLines e g.target),
        (r.1.map instrGas).sum - linesGas (estLines e g.target)⟩ := by
  unfold candidateOf
  generalize estLines e g.target = ls
  generalize identityC g (some 0) [] = x
  cases x <;> rfl

/-- **The numbers of a gate do not change when it is moved.** -/
theorem candidateOf_up {g : GateId p} {e : NExpr} (hg : g.expr.AllMem (Fits d)) (he : NFits d e)
    (i : Nat) : candidateOf i (g.up d) (e.up d) = candidateOf i g e := by
  have h1 := identityC_up hg (some 0) []
  have h2 := estimate_up (gateIdent_up (d := d) e g.target (some 1)) (gateIdent_fits he _ _)
  have h3 : ∀ c : List CInstr, (c.map (CInstr.up d)).map instrGas = c.map instrGas := fun c => by
    rw [List.map_map]; exact List.map_congr_left fun i _ => instrGas_up i
  rw [candidateOf_eq, candidateOf_eq, h1, show (g.up d).target = g.target from rfl, h2.1, h2.2]
  generalize linesBytes _ = a
  generalize linesGas _ = b
  generalize identityC g (some 0) [] = x
  cases x with
  | error e => rfl
  | ok r => simp only [Except.map, upC, length_encodeC_up, h3]

/-- **The candidates for native gates**, with their savings and sizes, are the same at moved
    addresses. -/
theorem allCandidates_up {gs : List (GateId p)} {es : List NExpr}
    (hg : ∀ g ∈ gs, g.expr.AllMem (Fits d)) (he : ∀ e ∈ es, NFits d e) :
    allCandidates (gs.map (GateId.up d)) (es.map (NExpr.up d)) = allCandidates gs es := by
  unfold allCandidates
  rw [List.zip_map, List.zipIdx_map, ← List.map_drop, List.mapM_map]
  have : ∀ x ∈ (gs.zip es).zipIdx.drop inlineGates,
      candidateOf x.2 (x.1.1.up d) (x.1.2.up d) = candidateOf x.2 x.1.1 x.1.2 := fun x hx => by
    have hm := List.of_mem_zip (List.mem_of_mem_drop hx |> fun h => List.fst_mem_of_mem_zipIdx h)
    exact candidateOf_up (hg _ hm.1) (he _ hm.2) _
  have key := mapM_congr_up id (l := (gs.zip es).zipIdx.drop inlineGates)
    (f := fun x => candidateOf x.2 x.1.1 x.1.2)
    (f' := fun x => candidateOf x.2 (x.1.1.up d) (x.1.2.up d))
    fun x hx => by rw [this x hx]; cases candidateOf x.2 x.1.1 x.1.2 <;> rfl
  refine Eq.trans key ?_
  cases ((gs.zip es).zipIdx.drop inlineGates).mapM fun x => candidateOf x.2 x.1.1 x.1.2 with
  | error e => rfl
  | ok r => simp only [Except.map, List.map_id]

end

end Midfall.Proofs.Coverage.QuotientPlan
