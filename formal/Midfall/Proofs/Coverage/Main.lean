import Midfall.Gen.Generator
import Midfall.Proofs.Coverage.Sections.Small
import Midfall.Proofs.Coverage.Sections.Lin
import Midfall.Proofs.Coverage.Sections.Opening
import Midfall.Proofs.Coverage.Sections.Opening.OfPlan
import Midfall.Proofs.Coverage.Sections.Key
import Midfall.Proofs.Coverage.Sections.Sites
import Midfall.Proofs.Coverage.Sections.Transcript.OfPlan
import Midfall.Proofs.Coverage.Sections.Acc.OfPlan
import Midfall.Proofs.Coverage.Sections.Lagrange
import Midfall.Proofs.Coverage.Sections.Pairing
import Midfall.Proofs.Coverage.Sections.Facts
import Midfall.Proofs.Coverage.Sections.HelperTable
import Midfall.Proofs.Coverage.Sections.Quotient
import Midfall.Proofs.Coverage.Sections.Quotient.Plan
import Midfall.Proofs.Coverage.Sections.QuotientPlan
import Midfall.Proofs.Coverage.Text.Main

/-!
# Midfall.Proofs.Coverage.Main: the generator succeeds on every supported input

## Purpose
The coverage theorem (SPEC §2.4, §11), `Statements.Coverage gen`: a key in the class `Supported` is
refused by no step of the generator. Layer: coverage, top.

## Main definitions
* `Built`: what the last stage of the generator tests in the records it gets.
* `supportedChecks`: the class as a list of named tests.

## Main statements
* `gen_coverage : Statements.Coverage gen`.
* `supported_iff`: an input is supported exactly when every test of `supportedChecks` passes.
* `plan_of_supported`, `build_ok`: the planner refuses no supported input.
* `sectionsOk_plan`: the checker accepts every section of a plan's main block.
* `built_ok`: the planner's records have what the last stage tests.

## Proof strategy
The generator is `Plan.build`, then `assemble`. **First half** (`build_ok`): each condition of
`Supported` gives "no refusal" of one step of the planner (`Sections/PlanOk.lean`), up to the
quotient, which is `QuotientPlan.build_of_plan`. **Second half** (`built_ok`): `assemble` checks the
code of the main block with an abstract interpreter. For each section there is a theorem `…_ok`, "a
section whose record has such facts takes the abstract state from one fixed cut to the next", and a
theorem `…Facts.of_plan`, "the records of a plan have these facts". `sectionsOk_plan` puts them
together.

## Assumptions
None beyond `Supported`.

## Not covered
That the conditions are necessary. That the output is the Rust generator's (a test).

## References
`docs/COVERAGE.md`; `Midfall/Spec/Supported.lean`; `Midfall/Gen/Plan/Build.lean`,
`Midfall/Gen/Assemble.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Spec Midfall.Halo2 Midfall.Reference
open Midfall.Assumptions

/-! ### The sections of the main block -/

section plan
variable (p : Plan) (codehash certHash : Nat) (b : QuotientBlock)

/-- **All sections of a plan's main block** (no `sorry`): the hypothesis `hmain` of
    `assemble_ok`, through `main_accepted`. `hq'` and `hb` say that `b` is the record of the plan's
    compiled quotient `Q`; `hK` and `hrom` say that the layout's read-only
    region is the payload of the plan's key contract `K`; `hk` holds for every plan of a key
    (`ProtocolPlan.ofKey`, `rfl`). -/
theorem sectionsOk_plan {I : GenInput} {q : QuotientSizes} (hp : Plan.of I q = .ok p)
    (hs : Sized p) (hq : 2 ≤ p.layout.quotientStateWords) (L : Layout)
    (hL : IsMain L p.layout.mainMap) (ht : L.tabs = (p.main codehash certHash b).tabs)
    {H : Halo2.Hash} {Q : CompiledQuotient} (hq' : p.compile H = .ok Q) (hb : Q.block = .ok b)
    {K : KeyPlan} (hK : p.keyPlan ⟨Q.program.consts.map (·.toNat), ⟨Q.program.bytes.toArray⟩,
      Q.certHash⟩ = .ok K) (hc : Q.certHash = certHash)
    (hrom : L.rom = some ⟨"vk", "vk", (K.runtime.drop 1).toArray⟩)
    (hk : p.protocol.k = p.input.vk.domain.k)
    (hnt : p.accTail = 0)
    (hqF : ∀ f ∈ (p.main codehash certHash b).qHelpers,
      (partsFns (p.main codehash certHash b).parts).lookup f.sig.1 = some f.sig.2)
    (haF : ∀ f ∈ accHelpersPF (p.main codehash certHash b).acc,
      (partsFns (p.main codehash certHash b).parts).lookup f.sig.1 = some f.sig.2) :
    SectionsOk ⟨L, partsFns (p.main codehash certHash b).parts⟩ (p.main codehash certHash b) := by
  have hm := Midfall.Proofs.Lowering.mainMap_ok _ hq
  have hQ := QuotFacts.of_plan hp hq' hb hK hrom hs.top codehash certHash
  have hLi : LinFacts p.layout.mainMap (p.main codehash certHash b).lin := .of_plan p hs.k
  have hlow : (p.main codehash certHash b).pairing.lowMptr = p.layout.mainMap.low := rfl
  have hO := OpenFacts.of_plan hp hs.sets codehash certHash b ht
  have hA : ∀ A, (p.main codehash certHash b).acc = some A → AccFacts p.layout.mainMap A :=
    fun _ h => .of_plan p (.of_ok hp) hnt h
  have hT : TrFacts p.layout.mainMap (p.main codehash certHash b).transcript :=
    .of_plan p hs.firstRun hs.calldata
  have hK : KeyFacts L p.layout.mainMap (p.main codehash certHash b).key :=
    hc ▸ .of_plan p _ codehash hK hrom hk ht hs.top
  have hlow' : lowBase (p.main codehash certHash b).mode ≤ p.layout.mainMap.low := Nat.le_refl _
  have hLg := LagFacts.of_plan p codehash certHash b hs.lagrange hs.calldata hs.k
  have hP := PairFacts.of_plan p codehash certHash b
  generalize p.main codehash certHash b = M at *
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := helpers_lookup M
  have hn : ∀ x ∈ tNames M.transcript, x ∈ allNames := fun x hx => mem_allNames hx
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [sec]
  · exact guard_ok hL hm _
  · exact rs_ok hL _
  · exact key_ok hL hm _ hlow' _ hK
  · exact acc_ok hL hm _ hA haF
  · exact tr_ok hL hm _ hT f2 f3 f4 f5
  · exact lag_ok hL hm _ hLg _ _ hn (by simp [tNames, baseNames]) (by simp [tNames, baseNames]) f6
  · exact quot_ok hL hm _ hQ hqF
  · exact lin_ok hL hm _ hLi _ hn (by simp [tNames, baseNames])
  · exact open_ok hL hm _ hO f1
  · exact pair_ok hL hm _ hP _ _ _ hn (by simp [tNames, baseNames])
      (by simp [tNames, baseNames]) f7
  · exact fin_ok hL hm hlow rfl

end plan

/-! ### The first half: the planner refuses no supported input -/

/-- The three facts on the domain are the planner's test. -/
theorem domainOk_of {p : ℕ} [Fact (Nat.Prime p)] {d : EvaluationDomain (Fr p)}
    (h : orderExactly d.omega (2 ^ d.k) ∧ d.omega * d.omegaInv = 1 ∧
      d.barycentricWeight * ((2 ^ d.k : ℕ) : Fr p) = 1) : domainOk d = true := by
  obtain ⟨⟨-, h1, h2⟩, h3, h4⟩ := h
  have h5 : d.k = 0 ∨ d.omega ^ 2 ^ (d.k - 1) ≠ 1 := by
    rcases Nat.eq_zero_or_pos d.k with h | h
    · exact .inl h
    · exact .inr (h2 _ (Nat.two_pow_pos _) (Nat.pow_lt_pow_right (by omega) (by omega)))
  simp only [domainOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,
    repeatSquare_eq]
  exact ⟨⟨⟨h1, h5⟩, h3⟩, h4⟩

/-- **Before the quotient**: `Plan.of` returns a plan, for any sizes `q` of the quotient; it has no
    scalar for a fixed base, and at most eight point sets. -/
theorem plan_of_supported {I : GenInput} (hS : Supported I) (q : QuotientSizes) :
    ∃ p, Plan.of I q = .ok p ∧ p.accTail = 0 ∧ p.sets.length ≤ 8 := by
  have hd := domainOk_of hS.domain
  obtain ⟨sets, h1, h2⟩ := openingSets_ok hd hS.rotations hS.opening hS.adviceOpened
    hS.pointSetsFixed
  have h3 := protocol_ok
    (checkInput_ok hS.inV1 hS.advice.ne' hS.instanceColumns
      (by simpa [← Array.any_toList] using hS.instanceQueriesCur) hS.accumulator hS.keyShape hd
      (by simpa [← Array.any_toList] using hS.challengePhase) hS.permutation hS.lagrange)
    (checkCounts_ok hS.degree (List.all_eq_true.2 hS.lookups) hS.blinding hS.counts) hS.rotations
  exact ⟨_, plan_ok q h3 h1, accTail_zero hS.accNoTail, h2⟩

/-- **The planner refuses no supported input.** Before the quotient: `plan_of_supported`; the
    quotient: `QuotientPlan.build_of_plan`. -/
theorem build_ok (H : Halo2.Hash) {I : GenInput} (hS : Supported I) :
    ∃ R, Plan.build H I = .ok R := by
  obtain ⟨p, hp, -, -⟩ := plan_of_supported hS ⟨0, 0, 0, 0⟩
  obtain ⟨b, -, hb⟩ := hS.lagrange
  exact QuotientPlan.build_of_plan H hp hS.accNoTail (by omega) hS.quotient

/-! ### The second half: the planner's records have what the last stage tests -/

/-- **What the last stage tests in the records of `Plan.build`**: the hypotheses of `assemble_ok`,
    with the sections' triples and counts in place of the two facts about the main block. -/
structure Built (I : GenInput) (R : Contracts) : Prop where
  /-- The test of the records passes (`recordsAgree_ok`). -/
  records : recordsAgree I.render.layout R.main R.shell R.key
    (shellLines R.shell (partsCst R.main.parts)) = .ok ()
  /-- The interpreter's state has its two words (`Plan.addresses`: `2 + powers`, `rfl`). -/
  state : 2 ≤ R.shell.layout.quotientStateWords
  /-- Memory ends below `2^32`. -/
  top : R.shell.layout.traceMptr < 2 ^ 32
  /-- At most eight point sets (`Supported.opening`). -/
  sets : R.main.opening.sets.length ≤ 8
  /-- The precompile calls are counted (`sitesOk_build`, for every successful build). -/
  sites : SitesOk R.main
  /-- The sections are accepted (`sectionsOk_plan`). -/
  sections : ∀ L : Layout, IsMain L R.shell.layout.mainMap → L.tabs = R.main.tabs →
    L.rom = some ⟨"vk", "vk", (R.key.runtime.drop 1).toArray⟩ →
    SectionsOk ⟨L, partsFns R.main.parts⟩ R.main

/-- **The planner's records have what the last stage tests**, for a supported input. -/
theorem built_ok (H : Halo2.Hash) (I : GenInput) (R : Contracts)
    (hS : Supported I) (hR : Plan.build H I = .ok R) : Built I R := by
  obtain ⟨p₀, q, b, h⟩ := build_inv hR
  have hs := h.sized hS.gateReads hS.size hS.opening.sets hS.firstRun
  have hlay : R.shell.layout = R.plan.layout := by rw [h.shell]; rfl
  refine ⟨h.records hs.calldata (Text.textOk_build hR) _, h.state, hlay ▸ hs.top, ?_,
    sitesOk_build hR, fun L hL ht hr => ?_⟩
  · rw [h.main]
    show (R.plan.sets.map _).length ≤ 8
    rw [List.length_map]; exact hs.sets
  · rw [hlay] at hL
    obtain ⟨g, hg⟩ := h.qHelpers
    have hq := quot_lookup R.main g hg
    have ha := acc_lookup R.main
    have hk : R.plan.protocol.k = R.plan.input.vk.domain.k := by
      rw [(checked_of_plan h.plan_of).protocol, h.input]; rfl
    have hst : 2 ≤ R.plan.layout.quotientStateWords := hlay ▸ h.state
    rw [h.main] at ht hq ha ⊢
    exact sectionsOk_plan R.plan _ _ b h.plan_of hs hst L hL ht h.compiled h.block h.key rfl hr hk
      h.tail hq ha

/-! ### The statement -/

/-- **Coverage for the certified generator** (`Statements.Coverage Midfall.gen`). In words: for
    every hash and every input in the class `Supported`, the generator returns two contracts. -/
theorem gen_coverage : Statements.Coverage gen := by
  intro H I hS
  obtain ⟨R, hR⟩ := build_ok H hS
  have hB := built_ok H I R hS hR
  simp only [gen, hR]
  exact assemble_ok hB.records hB.state hB.top hB.sets (main_sites hB.sites)
    fun L hL ht hr => main_accepted (hB.sections L hL ht hr)

/-! ### The class as a test -/

/-- **The conditions of `Supported` as named tests**, one for each field, in the same order. So the
    class can be computed for a key, and a test says which condition fails
    (`midfall-corpus --supported`). -/
def supportedChecks (I : GenInput) : List (String × Bool) :=
  let cs := I.vk.cs
  let F := Features.of I.render
  let acc (q : AccumulatorEncoding → Bool) := I.config.accumulator.all q
  [("inV1", I.render.inV1),
   ("advice", decide (0 < cs.numAdviceColumns)),
   ("instanceColumns", decide (cs.numInstanceColumns = 2)),
   ("instanceQueriesCur", decide (∀ q ∈ cs.instanceQueries.toList, q.2.int = 0)),
   ("accumulator", acc fun enc => decide (AccSupported enc I.ni I.vk.fixedCommitments.size
      I.vk.permutation.commitments.size)),
   ("accNoTail", acc fun enc => decide (I.ni = enc.offset + accPayloadWords enc.kind)),
   ("keyShape", (keyChecks I).all (·.2)),
   ("domain", domainOk I.vk.domain),
   ("challengePhase", decide (∀ ph ∈ cs.challengePhase.toList, ph.val < cs.phases.length)),
   ("permutation", decide (PermutationRead cs)),
   ("degree", decide (cs.degree.toOption = some I.vk.csDegree)),
   ("lookups", cs.lookups.toList.all fun l => (l.chunkByDegree I.vk.csDegree).toOption.isSome),
   ("blinding", cs.blindingFactors.toOption.isSome),
   ("counts", decide (CountsAgree I.vk F)),
   ("rotations", decide (RotationsApart I.vk.domain.k (openingQueries I))),
   ("opening", decide (OpeningFits (openingQueries I))),
   ("adviceOpened", decide (AdviceOpened cs)),
   ("pointSetsFixed", decide (PointSetsFixed I.vk F)),
   ("lagrange", cs.blindingFactors.toOption.any fun b => decide (max I.ni 1 + b + 2 ≤ 175)),
   ("firstRun", decide (I.ni ≤ 67 ∨ cs.phases.length ≤ 1 ∨ phaseChallenges cs ⟨0⟩ ≠ [])),
   ("gateReads", decide (GatesRead cs)),
   ("size", decide (keySize I.vk ≤ 2 ^ 15)),
   ("quotient", Quotient.compilableCheck I)]

/-- **The tests are the class**: an input is supported exactly when every named test passes. -/
theorem supported_iff (I : GenInput) :
    Supported I ↔ ∀ c ∈ supportedChecks I, c.2 = true := by
  simp only [supportedChecks, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true,
    and_true, decide_eq_true_eq, List.all_eq_true, Option.all_eq_true, Option.any_eq_true,
    Quotient.compilableCheck_iff]
  constructor
  · intro h
    exact ⟨h.inV1, h.advice, h.instanceColumns, h.instanceQueriesCur, h.accumulator, h.accNoTail,
      h.keyShape, domainOk_of h.domain, h.challengePhase, h.permutation, h.degree, h.lookups,
      h.blinding, h.counts, h.rotations, h.opening, h.adviceOpened, h.pointSetsFixed, h.lagrange,
      h.firstRun, h.gateReads, h.size, h.quotient⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
      h20, h21, h22, h23⟩
    have h8' : I.vk.domain.barycentricWeight * ((2 ^ I.vk.domain.k : ℕ) : Fr r) = 1 := by
      simp only [domainOk, Bool.and_eq_true, decide_eq_true_eq] at h8
      exact h8.2
    exact ⟨h1, h2, h3, h4, h5, h6, h7, ⟨(domainOk_facts h8).1, (domainOk_facts h8).2.1, h8'⟩, h9,
      h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩

end Midfall.Proofs.Coverage
