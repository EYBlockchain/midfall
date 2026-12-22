import Midfall.Gen.Plan.Build
import Midfall.Proofs.Quotient.Gates

/-!
# Midfall.Proofs.Coverage.Sections.OfBuild: what a successful plan is made of

## Purpose
`Plan.build` is a chain of steps that can fail: the plan of the key, the sizes of the quotient, the
quotient itself, its program for the interpreter, the key contract. When it returns the records of
the two contracts, each step returned something, and the records are the ones computed from these.
Half C2 of coverage starts from this: every fact about the records is then a fact about a `Plan`.
Layer: coverage (SPEC §3).

## Main definitions
* `BuildOf H I R p₀ q b`: the steps by which `Plan.build H I` returned `R`: the first plan `p₀`,
  the compiled quotient `q`, and the part `b` of the main block made from it.

## Main statements
* `build_inv`: **a successful `Plan.build` has such steps.**
* `BuildOf.plan_of`: the final plan is a plan of the input, with the sizes of its own quotient
  (`BuildOf.sizes_eq`); `BuildOf.input`, `BuildOf.protocol`, `BuildOf.sets`, `BuildOf.tail`: its
  fields.
* `compile_parts`: the quotient's parts come from the planner of the parts (`partsOf`).

## Proof strategy
Unfold the chain and split on the result of each step.

## Assumptions
None.

## Not covered
That the steps succeed (`PlanOk.lean`, `QuotientPlan.lean`).

## References
`Midfall/Gen/Plan/Build.lean`; `docs/COVERAGE.md` §3 (C2).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Assumptions Midfall.Spec

/-! ### The steps of the planner -/

/-- **The steps by which `Plan.build H I` returned the records `R`.** The final plan is `R.plan`. -/
structure BuildOf (H : Hash) (I : GenInput) (R : Contracts) (p₀ : Plan) (q : CompiledQuotient)
    (b : QuotientBlock) : Prop where
  /-- The plan of the key, before the quotient's sizes are known. -/
  plan₀ : Plan.of I ⟨0, 0, 0, 0⟩ = .ok p₀
  /-- The accumulator has no scalar for a fixed base. -/
  tail₀ : p₀.accTail = 0
  /-- The sizes of the quotient's program. -/
  sizes : p₀.withSizes = .ok R.plan
  /-- The quotient, at the final addresses. -/
  compiled : R.plan.compile H = .ok q
  /-- Its part of the main block. -/
  block : q.block = .ok b
  /-- The key contract. -/
  key : R.plan.keyPlan
    ⟨q.program.consts.map (·.toNat), ⟨q.program.bytes.toArray⟩, q.certHash⟩ = .ok R.key
  /-- The text around the main block. -/
  shell : R.shell = R.plan.shell (codehashOf H R.key) q.certHash
  /-- The main block. -/
  main : R.main = R.plan.main (codehashOf H R.key) q.certHash b

/-- **A successful `Plan.build` has its steps**, and its records are the ones computed from them.
    Used by all of half C2 of coverage. -/
theorem build_inv {H : Hash} {I : GenInput} {R : Contracts} (h : Plan.build H I = .ok R) :
    ∃ p₀ q b, BuildOf H I R p₀ q b := by
  obtain ⟨p₀, h₀, h⟩ := bind_ok h
  by_cases ht : p₀.accTail = 0
  swap
  · simp [ht, throw, throwThe, MonadExceptOf.throw, bind, Except.bind] at h
  simp only [ht, ne_eq, not_true_eq_false, ite_false] at h
  obtain ⟨⟨p, q⟩, hc, h⟩ := bind_ok h
  obtain ⟨b, hb, h⟩ := bind_ok h
  obtain ⟨p', hs, hc⟩ := bind_ok (mapError_ok hc)
  obtain ⟨q', hq, hc⟩ := bind_ok hc
  cases hc
  obtain ⟨K, hK, h⟩ := bind_ok (mapError_ok h)
  cases h
  exact ⟨p₀, q, b, mapError_ok h₀, ht, hs, hq, mapError_ok hb, hK, rfl, rfl⟩

namespace BuildOf
variable {H : Hash} {I : GenInput} {R : Contracts} {p₀ : Plan} {q : CompiledQuotient}
  {b : QuotientBlock}

/-- **The final plan is the first one with other sizes** for the quotient. -/
theorem plan_eq (h : BuildOf H I R p₀ q b) : ∃ s, R.plan = { p₀ with quotient := s } := by
  obtain ⟨s, -, hs⟩ := bind_ok h.sizes
  exact ⟨s, (Except.ok.inj hs).symm⟩

/-- The final plan is a plan of the input `I`, with the sizes that it has. -/
theorem plan_of (h : BuildOf H I R p₀ q b) : Plan.of I R.plan.quotient = .ok R.plan := by
  obtain ⟨s, hs⟩ := h.plan_eq
  obtain ⟨P, hP, h'⟩ := bind_ok h.plan₀
  obtain ⟨S, hS, h'⟩ := bind_ok h'
  cases h'
  simp only [Plan.of, hP, bind, Except.bind, hS, hs]
  rfl

/-- The final plan has the generator's input. -/
theorem input (h : BuildOf H I R p₀ q b) : R.plan.input = I := by
  obtain ⟨P, -, h'⟩ := bind_ok h.plan_of
  obtain ⟨S, -, h'⟩ := bind_ok h'
  rw [← Except.ok.inj h']

/-- The lists read off the key are those of `ProtocolPlan.of`. -/
theorem protocol (h : BuildOf H I R p₀ q b) : ProtocolPlan.of I = .ok R.plan.protocol := by
  obtain ⟨P, hP, h'⟩ := bind_ok h.plan_of
  obtain ⟨S, -, h'⟩ := bind_ok h'
  rw [← Except.ok.inj h', hP]

/-- The point sets are those of `openingSets`. -/
theorem sets (h : BuildOf H I R p₀ q b) :
    openingSets I R.plan.protocol = .ok R.plan.sets := by
  obtain ⟨P, hP, h'⟩ := bind_ok h.plan_of
  obtain ⟨S, hS, h'⟩ := bind_ok h'
  rw [← Except.ok.inj h', hS]

/-- The accumulator has no scalar for a fixed base. -/
theorem tail (h : BuildOf H I R p₀ q b) : R.plan.accTail = 0 := by
  obtain ⟨s, hs⟩ := h.plan_eq
  rw [hs]; exact h.tail₀

/-- **The sizes of the final plan are those of its program**, compiled at the addresses of the first
    plan. -/
theorem sizes_eq (h : BuildOf H I R p₀ q b) :
    Quotient.quotientSizes I.vk.cs I.vk.csDegree p₀.qWords = .ok R.plan.quotient := by
  obtain ⟨s, h1, hs⟩ := bind_ok h.sizes
  have hi : p₀.input = I := by
    have := h.input; rw [← Except.ok.inj hs] at this; exact this
  rw [← Except.ok.inj hs, ← hi]
  exact h1

/-- The generated parts of the main block are those of the compiled quotient. -/
theorem parts (h : BuildOf H I R p₀ q b) : b.parts = q.parts := by
  obtain ⟨_, -, h'⟩ := bind_ok h.block
  rw [← Except.ok.inj h']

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
