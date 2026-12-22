import Midfall.Proofs.Coverage.Sections.Quotient.Wf
import Midfall.Proofs.Quotient.Fusion

/-!
# Midfall.Proofs.Coverage.Sections.Quotient.PlanGates: the lines of a planned gate are well formed

## Purpose
The block's triples ask that the lines of a gate bind new names, read bound names, load data words
and call helpers that the contract has (`IdentWf`). This file proves it for the identity that the
planner makes from a gate polynomial. Layer: coverage (SPEC §3).

## Main definitions
* `Thin ls ls'`: the lines `ls'` are lines of `ls` in their order, some of them replaced by a call
  of `q_limb7` that binds the same name.

## Main statements
* `fuseLimb7_thin`: the fusion of chains of limbs only thins the lines out.
* `bound_wf`: lines with different names, that read bound names, satisfy `StepsWf`.
* `gate_wf`: **the lines of a planned gate satisfy `StepsWf`, and bind the gate's result.**
* `callsL_sub`: the functions that a part of the code calls are called by the code.
* `ident_wf`: **a planned gate satisfies `IdentWf`**, with the helpers that the printed lines call.

## Proof strategy
Before the fusion the lines are the emitter's (`emit_wf`): new names, data words. The fusion removes
lines and puts a call where a sum was, so the names stay different and the loads stay loads of data
words. It may remove a name that is read later; the planner tests that it did not (`boundIdent`),
and that test is what gives "reads bound names".

## Assumptions
None beyond the hypotheses of each statement.

## Not covered
That the planner succeeds: `Midfall/Proofs/Coverage/Sections/QuotientPlan.lean`.

## References
`Midfall/Gen/Plan/Quotient/Gate.lean`; Rust `quotient.rs` 1146-1274.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient

/-! ### The fusion -/

/-- **`ls'` is `ls` thinned out**: its names are names of `ls` in the same order, and each line is a
    line of `ls` or a call of `q_limb7`. -/
structure Thin (ls ls' : List QStep) : Prop where
  /-- The names. -/
  names : (ls'.map QStep.dst).Sublist (ls.map QStep.dst)
  /-- The lines. -/
  lines : ∀ s ∈ ls', s ∈ ls ∨ ∃ w x a0 a1 a2 a3 a4 a5 a6, s = .limb7 w x a0 a1 a2 a3 a4 a5 a6

/-- **The search for a product** passes over some lines and removes one. -/
theorem nextMul_split {c : Nat} {x : String} {a : QArg} {s' : Seen} : ∀ {n : Nat} {s : Seen},
    nextMul c n s = some (x, a, s') →
      ∃ mid l, s'.keep = s.keep ++ mid ∧ s.rest = mid ++ l :: s'.rest := by
  intro n
  induction n with
  | zero => intro s h; cases h
  | succ n ih =>
    intro s h
    unfold nextMul at h
    split at h
    · cases h
    · next l ls hr =>
      split at h
      · cases h; exact ⟨[], l, (List.append_nil _).symm, hr⟩
      · obtain ⟨mid, l', h1, h2⟩ := ih h
        exact ⟨l :: mid, l', by rw [h1]; simp, by rw [hr]; exact congrArg (l :: ·) h2⟩

/-- **A chain** passes over the lines `mid`, removes the products and the sums, and ends in the last
    sum, whose name `x` is bound between `mid` and the lines that are left. -/
theorem chain_split : ∀ {cs : List Nat} {acc : Option String} {s s' : Seen} {x a0 : String}
    {as : List QArg}, chain cs acc s = some (x, a0, as, s') →
      ∃ mid, s'.keep = s.keep ++ mid ∧
        (mid.map QStep.dst ++ x :: s'.rest.map QStep.dst).Sublist (s.rest.map QStep.dst) ∧
        ∀ l ∈ mid ++ s'.rest, l ∈ s.rest := by
  -- Strategy: by induction on the coefficients. One round removes a product and the sum after it;
  -- the last round keeps the sum's name.
  intro cs
  induction cs with
  | nil => intro _ _ _ _ _ _ h; cases h
  | cons c cs ih =>
    intro acc s s' x a0 as h
    simp only [chain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨m', a, s1⟩, h1, h⟩ := h
    obtain ⟨mid, l, hk, hr⟩ := nextMul_split h1
    dsimp only at h
    split at h
    swap
    · cases h
    next y l' r' ls hs1 =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨other, -, _, -, h⟩ := h
    rw [hs1] at hr
    split at h
    · cases h
      refine ⟨mid, hk, ?_, fun t ht => ?_⟩
      · rw [hr, List.map_append]
        exact (List.Sublist.refl _).append (List.sublist_cons_self ..)
      · rw [hr]; simp only [List.mem_append, List.mem_cons] at ht ⊢; tauto
    · obtain ⟨⟨x', a', as', s2⟩, h2, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      obtain ⟨mid', hk', hn, hl⟩ := ih h2
      refine ⟨mid ++ mid', by rw [hk', hk, List.append_assoc], ?_, fun t ht => ?_⟩
      · rw [hr, List.map_append, List.map_append, List.append_assoc]
        exact (List.Sublist.refl _).append ((hn.trans (List.sublist_cons_self ..)).trans
          (List.sublist_cons_self ..))
      · rw [List.append_assoc, List.mem_append] at ht
        rw [hr]
        rcases ht with ht | ht
        · exact List.mem_append_left _ ht
        · exact List.mem_append_right _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hl t ht)))

/-- **The fusion thins the lines out.** -/
theorem fuseLimb7_thin : ∀ (n : Nat) (K : Known) (ls : List QStep),
    Thin ls (fuseLimb7 n K ls) := by
  -- Strategy: induction on the number of steps; at each line the pass either fuses a chain, whose
  -- lines are those that `chain_split` gives, or keeps the line.
  intro n
  induction n with
  | zero => exact fun K ls => ⟨List.Sublist.refl _, fun _ h => .inl h⟩
  | succ n ih =>
    intro K ls
    cases ls with
    | nil => exact ⟨List.Sublist.refl _, fun _ h => .inl h⟩
    | cons l ls =>
      have key : ∀ w s, fuseChain w K (l :: ls) = some s →
          Thin (l :: ls) (s.keep ++ fuseLimb7 n s.known s.rest) := by
        intro w s h
        unfold fuseChain at h
        split at h
        swap
        · cases h
        next x a0 a1 a2 a3 a4 a5 a6 s1 hc =>
        cases h
        obtain ⟨mid, hk, hn, hl⟩ := chain_split hc
        obtain ⟨i1, i2⟩ := ih s1.known s1.rest
        simp only [List.nil_append] at hk
        refine ⟨?_, fun t ht => ?_⟩
        · simp only [hk, List.map_append, List.append_assoc, List.map_cons,
            List.cons_append, List.nil_append]
          exact ((List.Sublist.refl _).append (i1.cons_cons x)).trans hn
        · simp only [hk, List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil,
            or_false] at ht
          rcases ht with ht | rfl | ht
          · exact .inl (hl t (List.mem_append_left _ ht))
          · exact .inr ⟨w, x, a0, a1, a2, a3, a4, a5, a6, rfl⟩
          · exact (i2 t ht).imp_left fun h => hl t (List.mem_append_right _ h)
      simp only [fuseLimb7]
      split
      · next s hs =>
        cases h1 : fuseChain false K (l :: ls) with
        | some s1 => rw [h1] at hs; cases hs; exact key _ _ h1
        | none => rw [h1] at hs; exact key _ _ hs
      · obtain ⟨i1, i2⟩ := ih (K.add l) ls
        refine ⟨i1.cons_cons _, fun t ht => ?_⟩
        rcases List.mem_cons.1 ht with rfl | ht
        · exact .inl List.mem_cons_self
        · exact (i2 t ht).imp_left (List.mem_cons_of_mem _)

/-! ### The conditions on the steps, from the parts -/

section
variable {R : Room} {hs : List PFn} {N : String → EvalWord → Prop}

/-- What `StepsWf` says of the names: they are different, and none is bound before. -/
theorem StepsWf.nodup : ∀ {ss : List QStep} {b : List String}, StepsWf R hs b ss →
    (ss.map QStep.dst).Nodup ∧ ∀ x ∈ ss.map QStep.dst, x ∉ b
  | [], _, _ => ⟨List.nodup_nil, by simp⟩
  | s :: _, _, ⟨_, a2, _, _, _, a6⟩ => by
      obtain ⟨h1, h2⟩ := a6.nodup
      refine ⟨List.nodup_cons.2 ⟨fun h => h2 _ h List.mem_cons_self, h1⟩, fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact a2
      · exact fun hb => h2 x hx (List.mem_cons_of_mem _ hb)

/-- What `StepsWf` says of one step: what it loads is a data word, what it calls is in the list. -/
theorem StepsWf.each : ∀ {ss : List QStep} {b : List String}, StepsWf R hs b ss →
    ∀ s ∈ ss, (∀ x p f, s = .load x p f → DataAt R p) ∧ ∀ f, s.helper = some f → f ∈ hs
  | [], _, _ => by simp
  | s :: _, _, ⟨_, _, _, a4, a5, a6⟩ => by
      intro t ht
      rcases List.mem_cons.1 ht with rfl | ht
      · exact ⟨a4, a5⟩
      · exact a6.each t ht

/-- **`StepsWf` from its parts**: different names, none bound before, each one of the emitter's; the
    loads and the helpers; and the planner's test that every name read is bound (`hu`). The result
    `res` is then bound too. -/
theorem bound_wf {res : String} : ∀ (ss : List QStep) (b : List String),
    (ss.map QStep.dst).Nodup → (∀ x ∈ ss.map QStep.dst, x ∉ b ∧ stepName x = true) →
    (∀ s ∈ ss, (∀ x p f, s = .load x p f → DataAt R p) ∧ ∀ f, s.helper = some f → f ∈ hs) →
    unbound res b ss = none →
    StepsWf R hs b ss ∧ (res ∈ b ∨ res ∈ ss.map QStep.dst)
  | [], b, _, _, _, hu => by
      simp only [unbound, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at hu
      exact ⟨trivial, .inl hu⟩
  | s :: ss, b, hn, hb, he, hu => by
      simp only [unbound] at hu
      split at hu
      · cases hu
      next hf =>
      rw [List.map_cons, List.nodup_cons] at hn
      have hr : ∀ x ∈ s.reads, x ∈ b := fun x hx => by
        simpa using List.find?_eq_none.1 hf x hx
      obtain ⟨h1, h2⟩ := bound_wf ss (s.dst :: b) hn.2 (fun x hx => by
        have := hb x (List.mem_cons_of_mem _ hx)
        refine ⟨fun hc => ?_, this.2⟩
        rcases List.mem_cons.1 hc with rfl | hc
        · exact hn.1 hx
        · exact this.1 hc) (fun t ht => he t (List.mem_cons_of_mem _ ht)) hu
      have h0 := hb s.dst List.mem_cons_self
      refine ⟨⟨h0.2, h0.1, hr, (he s List.mem_cons_self).1, (he s List.mem_cons_self).2, h1⟩, ?_⟩
      simp only [List.map_cons, List.mem_cons] at h2 ⊢
      tauto

/-- **The three optional helpers**, those of which `helpersOf` picks the ones that are called. -/
abbrev optHelpers : List PFn := [qPow5PF, qLimb7PF false, qLimb7PF true]

/-- **The lines of a planned gate can be accepted**: when every query of the polynomial `e` has the
    word that its name stands for (`he`) and the planner made an identity from `e` (`hi`), its steps
    satisfy `StepsWf` in an empty scope, and they bind its result. -/
theorem gate_wf (H : NamesFit R N) {e : NExpr}
    (he : e.All fun k i rot w => N (colVar k i rot) w) {t : Target} {gap : Option Nat}
    {i : QIdent} (hi : boundIdent (gateIdent e t gap) = .ok i) :
    StepsWf R optHelpers [] i.steps ∧ i.res ∈ i.steps.map QStep.dst ∧
      i.target = t.toQ gap := by
  -- Strategy: the emitter's lines by `emit_wf`; `Thin` carries names, loads and helpers over the
  -- fusion; the reads are the planner's test.
  unfold boundIdent at hi
  split at hi
  swap
  · cases hi
  next hu =>
  cases hi
  have G := emit_wf (b := []) H (by simp) (e.eval false) (.empty []) (eval_words false he)
  have T := fuseLimb7_thin ((e.eval false).emit {}).2.lines.length []
    ((e.eval false).emit {}).2.lines
  have hw := G.next.wf.sub (hs' := optHelpers) fun _ _ _ _ h =>
    List.mem_cons.2 (.inl (List.mem_singleton.1 h))
  obtain ⟨h1, h2⟩ := bound_wf (R := R) (hs := optHelpers) _ []
    (T.names.nodup hw.nodup.1) (fun x hx => ⟨by simp, hw.names x (T.names.subset hx)⟩)
    (fun s h => by
      rcases T.lines s h with h | ⟨w, x, a0, a1, a2, a3, a4, a5, a6, rfl⟩
      · exact hw.each s h
      · refine ⟨fun x p f h => (by cases h), fun f h => ?_⟩
        cases h
        cases w <;> simp [optHelpers]) hu
  exact ⟨h1, h2.resolve_left (by simp), rfl⟩

end

/-! ### The functions the lines call -/

/-- What a part of the code calls, the code calls. -/
theorem callsL_sub {l l' : List PCode} (h : ∀ c ∈ l, c ∈ l') {f : String} (hf : f ∈ callsL l) :
    f ∈ callsL l' := by
  induction l with
  | nil => simp [callsL] at hf
  | cons d l ih =>
    rw [callsL, List.mem_append] at hf
    rcases hf with hf | hf
    · exact callsL_mem (h d List.mem_cons_self) hf
    · exact ih (fun c hc => h c (List.mem_cons_of_mem _ hc)) hf

/-- **A helper that generated lines call is among the contract's helpers** (`helpersOf`). -/
theorem mem_helpersOf {l : List PCode} {f : PFn} (hf : f ∈ optHelpers) (h : f.name ∈ callsL l) :
    f ∈ helpersOf l :=
  List.mem_filter.2 ⟨hf, by simpa using h⟩

/-- **A planned gate satisfies `IdentWf`**, when its bucket and its gap exist (`ht`) and the
    contract has the helpers that its printed lines call (`hc`; `m` is the memory map). -/
theorem ident_wf {cfg : QCfg} {prog : List QInstr} {hs : List PFn} {N : String → EvalWord → Prop}
    (H : NamesFit (room cfg prog) N) {e : NExpr} (he : e.All fun k i rot w => N (colVar k i rot) w)
    {t : Target} {gap : Option Nat} {i : QIdent} (hi : boundIdent (gateIdent e t gap) = .ok i)
    (ht : ∀ s, t = .sel s → s < cfg.nsel ∧ (gap.getD 0 ≠ 0 → gap.getD 0 < cfg.npow)) (m : MainMap)
    (hc : ∀ f ∈ optHelpers, f.name ∈ callsL (identPC m i) → f ∈ hs) : IdentWf cfg prog hs i := by
  obtain ⟨h1, h2, h3⟩ := gate_wf H he hi
  refine ⟨h1.sub fun s hs' f hf ho => hc f ho ?_, h2, fun idx g hg => ?_⟩
  · refine callsL_mem (c := identEvalPC m i) (by simp [identPC]) ?_
    rw [identEvalPC, callsP, callsL_append, List.mem_append]
    exact .inl (mem_calls hs' hf _ rfl)
  · rw [h3] at hg
    cases t with
    | main => cases hg
    | sel s => cases hg; exact ht _ rfl

end Midfall.Proofs.Coverage.Qvm
