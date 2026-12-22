import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectSizes
import Midfall.Proofs.Lowering.Assemble
import Midfall.Proofs.Quotient.Gates

/-!
# Midfall.Proofs.Coverage.Sections.OfBuild: what a successful plan is made of

## Purpose
`Plan.build` is a chain of steps that can fail: the plan of the key, the sizes of the quotient, the
quotient itself, the key contract. When it returns the records of the two contracts, each step
returned something, and the records are the ones computed from these. Half C2 of coverage and the
algebra half start from this: every fact about the records is then a fact about a `Plan` and its
quotient. Both options for the quotient have the same record of steps. Layer: coverage (SPEC §3).

## Main definitions
* `BuildOf H I R p₀ c Q`: the steps by which `Plan.build H I` returned `R`: the first plan `p₀`, and
  the quotient's part `c` of the key contract and `Q` of the verifier (`QuotientOf`).

## Main statements
* `build_inv`: **a successful `Plan.build` has such steps.**
* `BuildOf.plan_of`: the final plan is a plan of the input, with the sizes that it has;
  `BuildOf.input`, `BuildOf.protocol`, `BuildOf.sets`, `BuildOf.tail`: its fields.
* `QuotientOf.gate_le`: the words of the quotient's gates are part of its scratch, so the memory
  map's regions do not overlap (`QuotientOf.map_ok`).
* `sizes_of_withSizes`: the sizes of the interpreter's plan are those of its program.
* `compile_parts`: the interpreter's parts come from the planner of the parts (`partsOf`).

## Proof strategy
Unfold the chain and split on the result of each step. For the direct quotient, `directOf` says that
the sizes of the first run are those of the second.

## Assumptions
None.

## Not covered
That the steps succeed (`PlanOk.lean`, `QuotientPlan.lean`).

## References
`Midfall/Gen/Plan/Build.lean`; `docs/COVERAGE.md` §3 (C2); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Proofs.Coverage.QuotientPlan (directOf)

/-! ### The steps of the planner -/

/-- **The steps by which `Plan.build H I` returned the records `R`.** The final plan is `R.plan`;
    `c` and `Q` are the two parts of its quotient, by the option of the input. -/
structure BuildOf (H : Hash) (I : GenInput) (R : Contracts) (p₀ : Plan) (c : QuotientCode)
    (Q : QuotientSection) : Prop where
  /-- The plan of the key, before the quotient's sizes are known. -/
  plan₀ : Plan.of I ⟨0, 0, 0, 0, 0⟩ = .ok p₀
  /-- The accumulator has no scalar for a fixed base. -/
  tail₀ : p₀.accTail = 0
  /-- **The final plan is the first one with other sizes** for the quotient. -/
  plan_eq : ∃ s, R.plan = { p₀ with quotient := s }
  /-- The quotient, at the final addresses. -/
  quot : QuotientOf H R.plan c Q
  /-- The key contract. -/
  key : R.plan.keyPlan c = .ok R.key
  /-- The text around the main block. -/
  shell : R.shell = R.plan.shell (codehashOf H R.key) c.certHash Q.consts
  /-- The main block. -/
  main : R.main = R.plan.main (codehashOf H R.key) c.certHash Q

/-- The records made by `Plan.contracts`. -/
theorem contracts_ok {H : Hash} {p : Plan} {c : QuotientCode} {Q : QuotientSection} {R : Contracts}
    (h : p.contracts H c Q = .ok R) : R.plan = p ∧ p.keyPlan c = .ok R.key ∧
      R.shell = p.shell (codehashOf H R.key) c.certHash Q.consts ∧
      R.main = p.main (codehashOf H R.key) c.certHash Q := by
  obtain ⟨K, hK, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, hK, rfl, rfl⟩

/-- **A successful `Plan.build` has its steps**, and its records are the ones computed from them.
    Used by all of half C2 of coverage. -/
theorem build_inv {H : Hash} {I : GenInput} {R : Contracts} (h : Plan.build H I = .ok R) :
    ∃ p₀ c Q, BuildOf H I R p₀ c Q := by
  -- Strategy: the steps that both options have; then the steps of each. With the direct quotient
  -- the sizes are those of the first run, which `directOf` shows to be those of the second.
  obtain ⟨p₀, h₀, h⟩ := bind_ok h
  have h₀ := mapError_ok h₀
  by_cases ht : p₀.accTail = 0
  swap
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [ht, ne_eq, not_true_eq_false, ite_false] at h
  replace h : p₀.complete H = .ok R := h
  unfold Plan.complete at h
  split at h <;> rename_i hv
  · obtain ⟨⟨p, q⟩, hc, h⟩ := bind_ok h
    obtain ⟨b, hb, h⟩ := bind_ok h
    obtain ⟨p', hs, hc⟩ := bind_ok (mapError_ok hc)
    obtain ⟨q', hq, hc⟩ := bind_ok hc
    cases hc
    obtain ⟨e, h1, h2, h3⟩ := contracts_ok (mapError_ok h)
    have hs' := hs
    obtain ⟨s, -, hs'⟩ := bind_ok hs'
    have hv' : p.input.render.quotientLowering = .vm := by rw [← Except.ok.inj hs']; exact hv
    exact ⟨p₀, q.code, b.section, h₀, ht, ⟨s, e.trans (Except.ok.inj hs').symm⟩,
      e ▸ .vm hs hq (mapError_ok hb) hv', e ▸ h1, e ▸ h2, e ▸ h3⟩
  · obtain ⟨d₀, hd₀, h⟩ := bind_ok h
    obtain ⟨d, hd, h⟩ := bind_ok h
    obtain ⟨e, h1, h2, h3⟩ := contracts_ok (mapError_ok h)
    have hD := directOf (Midfall.Proofs.checked_of_plan h₀) (mapError_ok hd₀) (mapError_ok hd)
    exact ⟨p₀, _, _, h₀, ht, ⟨_, e⟩, e ▸ .direct hD hv, e ▸ h1, e ▸ h2, e ▸ h3⟩

/-! ### The quotient of a plan -/

/-- **The sizes of a plan of the interpreter are those of its program**, compiled at the addresses
    of the plan `p₀` without sizes. -/
theorem sizes_of_withSizes {p₀ p : Plan} (h : p₀.withSizes = .ok p) :
    Quotient.quotientSizes p₀.input.vk.cs p₀.input.vk.csDegree p₀.qWords = .ok p.quotient ∧
      p = { p₀ with quotient := p.quotient } := by
  obtain ⟨s, h1, hs⟩ := bind_ok h
  rw [← Except.ok.inj hs]
  exact ⟨h1, rfl⟩

/-- **The words of the quotient's gates are the first words of its scratch**: there are none with
    the interpreter; with the direct quotient they are the vectors and tables. -/
theorem _root_.Midfall.Proofs.QuotientOf.gate_le {H : Hash} {p : Plan} {c : QuotientCode}
    {Q : QuotientSection} (h : QuotientOf H p c Q) : p.quotient.gate ≤ p.quotient.stack := by
  cases h with
  | vm h _ _ =>
      obtain ⟨_, -, h⟩ := bind_ok (sizes_of_withSizes h).1
      obtain ⟨_, -, h⟩ := bind_ok h
      obtain ⟨_, -, h⟩ := bind_ok h
      rw [← Except.ok.inj h]
      exact Nat.zero_le _
  | direct h => rw [h.sizes]; exact Nat.le_add_right _ _

/-- **The regions of the final plan do not overlap.** -/
theorem _root_.Midfall.Proofs.QuotientOf.map_ok {H : Hash} {p : Plan} {c : QuotientCode}
    {Q : QuotientSection} (h : QuotientOf H p c Q) : p.layout.mainMap.ok = true :=
  Lowering.planMap_ok h.gate_le

namespace BuildOf
variable {H : Hash} {I : GenInput} {R : Contracts} {p₀ : Plan} {c : QuotientCode}
  {Q : QuotientSection}

/-- The final plan is a plan of the input `I`, with the sizes that it has. -/
theorem plan_of (h : BuildOf H I R p₀ c Q) : Plan.of I R.plan.quotient = .ok R.plan := by
  obtain ⟨s, hs⟩ := h.plan_eq
  obtain ⟨P, hP, h'⟩ := bind_ok h.plan₀
  obtain ⟨S, hS, h'⟩ := bind_ok h'
  cases h'
  simp only [Plan.of, hP, bind, Except.bind, hS, hs]
  rfl

/-- The final plan has the generator's input. -/
theorem input (h : BuildOf H I R p₀ c Q) : R.plan.input = I := by
  obtain ⟨P, -, h'⟩ := bind_ok h.plan_of
  obtain ⟨S, -, h'⟩ := bind_ok h'
  rw [← Except.ok.inj h']

/-- The lists read off the key are those of `ProtocolPlan.of`. -/
theorem protocol (h : BuildOf H I R p₀ c Q) : ProtocolPlan.of I = .ok R.plan.protocol := by
  obtain ⟨P, hP, h'⟩ := bind_ok h.plan_of
  obtain ⟨S, -, h'⟩ := bind_ok h'
  rw [← Except.ok.inj h', hP]

/-- The point sets are those of `openingSets`. -/
theorem sets (h : BuildOf H I R p₀ c Q) :
    openingSets I R.plan.protocol = .ok R.plan.sets := by
  obtain ⟨P, hP, h'⟩ := bind_ok h.plan_of
  obtain ⟨S, hS, h'⟩ := bind_ok h'
  rw [← Except.ok.inj h', hS]

/-- The accumulator has no scalar for a fixed base. -/
theorem tail (h : BuildOf H I R p₀ c Q) : R.plan.accTail = 0 := by
  obtain ⟨s, hs⟩ := h.plan_eq
  rw [hs]; exact h.tail₀

end BuildOf

/-- **The generated parts of a compiled quotient come from `partsOf`**, for some gates, permutation
    plan, lookup plans and trash arguments. Used to prove what holds for all of them. -/
theorem compile_parts {H : Hash} {p : Plan} {q : CompiledQuotient} (h : p.compile H = .ok q) :
    ∃ A inl nat perm ls ts tails,
      q.parts = Quotient.partsOf A inl nat perm ls ts tails := by
  obtain ⟨c, -, h⟩ := bind_ok h
  obtain ⟨ch, -, h⟩ := bind_ok h
  obtain ⟨q', hq, h⟩ := bind_ok h
  cases h
  obtain ⟨perm, -, hq⟩ := bind_ok hq
  obtain ⟨ls, -, hq⟩ := bind_ok hq
  obtain ⟨ts, -, hq⟩ := bind_ok hq
  obtain ⟨_, -, hq⟩ := bind_ok hq
  obtain ⟨inl, -, hq⟩ := bind_ok hq
  obtain ⟨nat, -, hq⟩ := bind_ok hq
  exact ⟨_, inl, nat, perm, ls, ts, _, by rw [← Except.ok.inj hq]⟩

end Midfall.Proofs.Coverage
