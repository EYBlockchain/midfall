import Midfall.Proofs.Algebra.Stages.Direct.Prepare
import Midfall.Proofs.Algebra.Stages.Direct.Sums

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Gates: the calls of the gates' identities

## Purpose
The section calls the function of each gate identity, in order. Before the first identity of a gate
it writes the shifted vectors and the tables that this gate is the first to need. This file proves
that every function finds what it reads, and that the calls add all gate identities to the sums.
Layer: algebra (SPEC §10).

## Main definitions
* `Linked`: **the program is clean, its addresses fit, and its functions are in the table.**
* `gateVals`: the identities of some gates: target and value.
* `Walk done`: **the store after the gates `done`**: what they needed is written, and their
  identities are added.

## Main statements
* `before_sem`: what is written before a gate.
* `Walk.gateOk`: the next gate finds everything it reads.
* `gates_sem`: **the calls add the gates' identities.**

## Proof strategy
A shifted vector is written before the first gate that sums over it. If the next gate sums over it,
then this first gate is the next one or an earlier one (`find_user`), so the vector is written. A
table belongs to one gate number, so it is written before the first identity of that number. Nothing
has to be known about the order of the gates' numbers: writing an area again gives the same words.

## Assumptions
`Linked`.

## Not covered
The rest of the section: `Stages/Direct/Section.lean`.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`beforeGate`, `gatesPC`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs.Quotient.Direct
open Midfall.Assumptions (r)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient (batched)

/-- **The program is clean, its addresses fit, and the functions of its gates and the helpers are in
    the table of functions `F`**, as they are printed. -/
structure Linked (F : Fns) (D : Placed r) : Prop extends HelpersIn F D where
  /-- What every program satisfies. -/
  clean : Clean D.P
  /-- The coefficient lists have the right lengths. -/
  fitted : ∀ g ∈ D.P.gates, g.expr.Fitted
  /-- The addresses are below `2^256`. -/
  room : Room D
  /-- The addresses of the evaluations. -/
  addr : AddrOk D
  /-- The functions of the identities. -/
  ids : ∀ j g, D.P.gates[j]? = some g →
    F.lookup (identityName j) = some (identityPF D j g).sig.2

/-- **The identities of the gates `l`**: for each its target and the value of its polynomial. -/
def gateVals (ρ : Read → Scal) (l : List (GateFn Scal)) : List (Target × Scal) :=
  l.map fun g => (g.target, g.expr.den ρ)

/-- **The store after the gates `done`.** -/
structure Walk (D : Placed r) (ρ : Read → Scal) (y : Scal) (done : List (GateFn Scal))
    (σ : Store) : Prop extends Plain D ρ σ where
  /-- The powers of `y`. -/
  pow : ∀ k < D.P.m, σ (.mem "spow" k) = wd (y ^ k)
  /-- The sums. -/
  sums : Sums D y (gateVals ρ done) σ
  /-- Every shifted vector is written whose first gate has the number of a gate that is done. -/
  shifts : ∀ g ∈ done, ∀ v ∈ shiftsOf D g.gate, Made D ρ (.vec v) σ
  /-- So is every table of such a gate. -/
  tables : ∀ g ∈ done, ∀ t ∈ D.P.tables, t.1 = g.gate → Made D ρ (.tab t) σ

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r} {ρ : Read → Scal} {y : Scal}

/-- The code of a list of single statements. -/
private theorem flatMap_one {A : Type} (f : A → PCode) (l : List A) :
    (l.flatMap fun x => [f x]) = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, ih]; rfl

/-- **What is written before a gate**: the shifted vectors that it is the first to sum over, and its
    tables. No other region changes, and all areas that were written before stay. -/
theorem before_sem (hL : Linked C.F D) (g : Nat) {V : Vars} (hr : look V "q_r" = some rW)
    {σ : Store} (hp : Plain D ρ σ) :
    ∃ σ', semL C env ω (toACodeL (beforeGate D g)) V σ = .next V σ' ∧ Plain D ρ σ' ∧
      (∀ v ∈ shiftsOf D g, Made D ρ (.vec v) σ') ∧
      (∀ t ∈ D.P.tables, t.1 = g → Made D ρ (.tab t) σ') ∧
      (∀ b ∈ D.areas, Made D ρ b σ → Made D ρ b σ') ∧
      ∀ s, (∀ i, s ≠ .mem "msm" i) → σ' s = σ s := by
  -- Strategy: `makes_all` twice. No shifted vector is a copied one.
  have hs : ∀ v ∈ shiftsOf D g, v ∈ D.P.shifted := fun v hv => (List.mem_filter.1 hv).1
  have hsc : ∀ v ∈ D.P.shifted, ∀ w ∈ D.copied, Area.vec v ≠ .vec w := by
    rintro v hv w hw h
    cases h
    have := (hL.clean.shifted_base hv).1
    rw [(copied_spec hw).2.1] at this; exact absurd this (by simp)
  obtain ⟨σ₁, e₁, p₁, m₁, k₁, f₁⟩ := makes_all (C := C) (env := env) (ω := ω) (D := D) (ρ := ρ)
    (I := fun V => look V "q_r" = some rW) (Pre := Plain D ρ) (fun v => .vec v)
    (fun v => [shiftPC D v]) (shiftsOf D g) (fun v hv => ⟨shift_area (hs v hv),
      shift_makes hL.clean (hs v hv), fun _ _ hf h =>
        h.area (shift_area (hs v hv)) (hsc v (hs v hv)) hf⟩) V σ hr hp
  obtain ⟨σ₂, e₂, p₂, m₂, k₂, f₂⟩ := makes_all (C := C) (env := env) (ω := ω) (D := D) (ρ := ρ)
    (I := fun _ => True) (Pre := Plain D ρ) (fun t => .tab t) (fun t => [tablePC D t])
    (D.P.tables.filter (·.1 = g)) (fun t ht => by
      have ht := (List.mem_filter.1 ht).1
      obtain ⟨hx, hy⟩ := hL.clean.table_vecs ht
      exact ⟨table_area ht, table_makes hL.toHelpersIn hL.room ht hx hy, fun _ _ hf h =>
        h.area (table_area ht) (by simp) hf⟩) V σ₁ trivial p₁
  refine ⟨σ₂, ?_, p₂, fun v hv => k₂ _ (shift_area (hs v hv)) (m₁ v hv), fun t ht hg => m₂ t
    (List.mem_filter.2 ⟨ht, by simpa using hg⟩), fun b hb h => k₂ b hb (k₁ b hb h), fun s h => ?_⟩
  · rw [flatMap_one] at e₁ e₂
    rw [beforeGate, toACodeL_append, semL_append_next _ e₁, e₂]
  · rw [f₂ s fun t _ ⟨i, _, e⟩ => h _ e, f₁ s fun v _ ⟨i, _, e⟩ => h _ e]

/-- **The next gate finds everything it reads**: `done` are the gates before `g`, and what `g` needs
    first is written too. -/
theorem Walk.gateOk (hL : Linked C.F D) {done rest : List (GateFn Scal)} {g : GateFn Scal}
    (hg : D.P.gates = done ++ g :: rest) {σ : Store} (hp : Plain D ρ σ)
    (hs : ∀ h ∈ done ++ [g], ∀ v ∈ shiftsOf D h.gate, Made D ρ (.vec v) σ)
    (ht : ∀ t ∈ D.P.tables, t.1 = g.gate → Made D ρ (.tab t) σ) : GateOk D ρ g σ := by
  have hm : g ∈ D.P.gates := by rw [hg]; simp
  refine ⟨hp.toBase, fun v hv => ?_, fun t h => ht _ (table_listed hm h) rfl⟩
  cases h : v.shift with
  | none =>
      have := hL.clean.vec_base hm hv
      rw [base_self h] at this
      exact hp.limbs this h
  | some c =>
      have hsh : v ∈ D.P.shifted := vec_shift hm hv (by simp [h])
      have hn : D.P.gates[done.length]? = some g := by simp [hg]
      obtain ⟨u, hu, hf⟩ := find_user (q := fun h => h.expr.sumVecs.contains v) hn
        (by simpa using hv)
      have hu : u ∈ done ++ [g] := by
        have e : D.P.gates.take (done.length + 1) = done ++ [g] := by
          rw [hg]; simp [List.take_append]
        rwa [e] at hu
      exact limbs_ok hp.toBase (.inr (hs u hu v (List.mem_filter.2 ⟨hsh,
        decide_eq_true (by rw [hf]; rfl)⟩)))

/-- **The calls of the gates' identities add their values.**

    In words: let `done` be the first gates of the program and `gs` the others, and let the store be
    the one after `done`. Then the lines for `gs` end normally with the same variables; the store is
    the one after all gates; and only the sums and the region `msm` have changed. -/
theorem gates_sem (hL : Linked C.F D) {V : Vars} (hr : look V "q_r" = some rW)
    (hm : D.P.gates.length ≤ D.P.m) : ∀ (gs done : List (GateFn Scal)),
    D.P.gates = done ++ gs → ∀ last : Option Nat, (∀ n, last = some n → ∃ g ∈ done, g.gate = n) →
    ∀ σ, Walk D ρ y done σ →
      ∃ σ', semL C env ω (toACodeL (gatesPC D last (gs.zipIdx done.length))) V σ = .next V σ' ∧
        Walk D ρ y D.P.gates σ' ∧
        ∀ s, (∀ t, s ≠ accSlot t) → (∀ i, s ≠ .mem "msm" i) → σ' s = σ s
  | [], done, hg, _, _, σ, hw => by
      rw [List.append_nil] at hg
      exact ⟨σ, by simp [gatesPC, toACodeL, semL], hg ▸ hw, fun _ _ _ => rfl⟩
  | g :: gs, done, hg, last, hlast, σ, hw => by
      -- Strategy: what the gate needs is written now, or was written before the last gate, which
      -- has the same number; then the call.
      have hpre : ∃ σ₁, semL C env ω (toACodeL (if last = some g.gate then [] else
            beforeGate D g.gate)) V σ = .next V σ₁ ∧ Plain D ρ σ₁ ∧
          (∀ h ∈ done ++ [g], ∀ v ∈ shiftsOf D h.gate, Made D ρ (.vec v) σ₁) ∧
          (∀ h ∈ done ++ [g], ∀ t ∈ D.P.tables, t.1 = h.gate → Made D ρ (.tab t) σ₁) ∧
          ∀ s, (∀ i, s ≠ .mem "msm" i) → σ₁ s = σ s := by
        by_cases hl : last = some g.gate
        · obtain ⟨u, hu, hn⟩ := hlast _ hl
          refine ⟨σ, by simp [hl, toACodeL, semL], hw.toPlain, fun h hh => ?_, fun h hh => ?_,
            fun _ _ => rfl⟩
          · rcases List.mem_append.1 hh with hh | hh
            · exact hw.shifts h hh
            · obtain rfl := List.mem_singleton.1 hh; rw [← hn]; exact hw.shifts u hu
          · rcases List.mem_append.1 hh with hh | hh
            · exact hw.tables h hh
            · obtain rfl := List.mem_singleton.1 hh; rw [← hn]; exact hw.tables u hu
        · obtain ⟨σ₁, e, p₁, m₁, t₁, k₁, f₁⟩ := before_sem (C := C) (env := env) (ω := ω) hL g.gate
            hr hw.toPlain
          refine ⟨σ₁, by rw [ite_eq_right hl, e], p₁, fun h hh => ?_,
            fun h hh => ?_, f₁⟩
          · rcases List.mem_append.1 hh with hh | hh
            · exact fun v hv => k₁ _ (shift_area (List.mem_filter.1 hv).1) (hw.shifts h hh v hv)
            · obtain rfl := List.mem_singleton.1 hh; exact m₁
          · rcases List.mem_append.1 hh with hh | hh
            · exact fun t ht hn => k₁ _ (table_area ht) (hw.tables h hh t ht hn)
            · obtain rfl := List.mem_singleton.1 hh; exact t₁
      obtain ⟨σ₁, e₁, p₁, s₁, t₁, f₁⟩ := hpre
      have hmem : g ∈ D.P.gates := by rw [hg]; simp
      have hj : done.length < D.P.m := by
        have := congrArg List.length hg
        simp only [List.length_append, List.length_cons] at this; omega
      have hidx : D.P.gates[done.length]? = some g := by simp [hg]
      have hlen : (gateVals ρ done).length = done.length := by simp [gateVals]
      have hok := Walk.gateOk hL hg p₁ s₁ (t₁ g (by simp))
      have hs₁ : Sums D y (gateVals ρ done) σ₁ :=
        hw.sums.keep fun t => f₁ _ (by cases t <;> simp [accSlot])
      have hpow : ∀ k < D.P.m, σ₁ (.mem "spow" k) = wd (y ^ k) := fun k hk =>
        (f₁ _ (by simp)).trans (hw.pow k hk)
      have e₂ := identity_sem (C := C) (env := env) (ω := ω) hL.toHelpersIn hL.room hmem
        (hL.fitted g hmem) (hL.ids _ g hidx) hr hok (y := y) (hpow _ (by omega))
        (hs₁ g.target (hL.clean.target g hmem))
      have hadd := hs₁.add (by rw [hlen]; exact hj) (g.target, g.expr.den ρ)
      rw [hlen] at e₂ hadd
      have f₂ : ∀ s, s ≠ accSlot g.target → (σ₁.set (accSlot g.target) (wd (batched y g.target
          (gateVals ρ done) * y ^ (D.P.m - done.length) + y ^ (D.P.m - 1 - done.length) *
            g.expr.den ρ))) s = σ₁ s := fun s hs => by simp [Store.set, hs]
      generalize σ₁.set (accSlot g.target) _ = σ₂ at e₂ hadd f₂
      have hacc : ∀ (q : RegionName) (i : Nat), q ≠ "numer" → q ≠ "sel" →
          Slot.mem q i ≠ accSlot g.target := by
        intro q i h1 h2 h
        cases h3 : g.target <;> rw [h3] at h <;> simp only [accSlot, Slot.mem.injEq] at h
        · exact h1 h.1
        · exact h2 h.1
      have hmsm : ∀ i, σ₂ (.mem "msm" i) = σ₁ (.mem "msm" i) := fun i =>
        f₂ _ (hacc "msm" i (by decide) (by decide))
      have hw₂ : Walk D ρ y (done ++ [g]) σ₂ :=
        ⟨⟨p₁.toBase.keep (fun i => f₂ _ (hacc "data" i (by decide) (by decide))) (hmsm 1),
            fun v hv => (p₁.copied v hv).keep hmsm⟩,
          fun k hk => (f₂ _ (hacc "spow" k (by decide) (by decide))).trans (hpow k hk),
          by rw [gateVals, List.map_append]; exact hadd,
          fun h hh v hv => (s₁ h hh v hv).keep hmsm,
          fun h hh t ht hn => (t₁ h hh t ht hn).keep hmsm⟩
      obtain ⟨σ₃, e₃, w₃, f₃⟩ := gates_sem hL hr hm gs (done ++ [g]) (by rw [hg]; simp)
        (some g.gate) (fun n hn => ⟨g, by simp, Option.some.inj hn⟩) σ₂ hw₂
      refine ⟨σ₃, ?_, w₃, fun s h1 h2 => by rw [f₃ s h1 h2, f₂ s (h1 _), f₁ s h2]⟩
      rw [List.length_append, List.length_singleton] at e₃
      have hsplit : toACodeL (gatesPC D last ((g :: gs).zipIdx done.length)) =
          toACodeL (if last = some g.gate then [] else beforeGate D g.gate) ++
            (callPC (identityPF D done.length g)).toACode ::
              toACodeL (gatesPC D (some g.gate) (gs.zipIdx (done.length + 1))) := by
        rw [List.zipIdx_cons, gatesPC, toACodeL_append]
        split
        · rfl
        · rw [Qvm.toACodeL_prePC, toACodeL_append, List.append_assoc]; rfl
      rw [hsplit, semL_append_next _ e₁, semL_cons_next _ e₂, e₃]

end

end Midfall.Proofs.Algebra.Stages.Direct
