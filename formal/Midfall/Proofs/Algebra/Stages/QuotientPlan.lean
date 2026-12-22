import Midfall.Proofs.Algebra.Stages.QuotientCommon

/-!
# Midfall.Proofs.Algebra.Stages.QuotientPlan: what the planner gives about the quotient block

## Purpose
The statements about the quotient block (groups W4, V4 and V5 of docs/STAGES.md) are about the block
that the planner computes for a key. This file has their common hypotheses, and derives the facts
about numbers that their proofs need: the interpreter's memory is the memory map's, the buckets are
the key's selectors, every power of `y` is in the table, the program is well-formed. Layer: algebra
(SPEC §10).

## Main definitions
* `QSteps`: what the quotient's planner computes on the way. `QuotOf`: its steps, each with its
  equation.
* `QPlanned`, `QSetting`: **the hypotheses of the statements about the block.**
* `QuotFacts`: the facts about numbers.

## Main statements
* `exists_quotOf`: from the success of `Plan.compile` to `QuotOf`. (`QPlanned` for the plan of a
  generated contract: `typedFacts`, `Stages/Glue/Facts.lean`.)
* `quotFacts`: the facts, from the hypotheses.
* `QPlanned.dataAt`: the interpreter's region `data` is the one of the memory map.
* `QPlanned.common`: **the part that the direct quotient has too** (`QCommon`), on which the
  theorems on the families and on the values of the identities depend.
* `wf_of_plan`: the program passes the interpreter's test, if the contract's memory ends below
  `2^32` and the key has a commitment.

## Proof strategy
Each step of the planner that succeeded is an equation. `quotFacts` reads the test of the memory map
(`checkMap`) and the compiler's theorems (`compiled`, `gap_le`); `wf_of_plan` is `compile_wf`.

## Assumptions
None. `QSetting.wf`, that the program is well-formed, is a hypothesis of the statements.
`wf_of_plan` gives it from two facts: the contract's memory ends below `2^32`, and the key has at
least one commitment. Both hold for every generated contract (`RunFacts.memory`,
`RunFacts.commitment` in `Stages/Glue/Facts.lean`).

## Not covered
That the words at these addresses are the evaluations: `evalWords_of_quotIn`
(`Stages/Quotient/GatesWords.lean`).

## References
`Midfall/Gen/Plan/Build.lean`, `Midfall/Gen/Plan/Quotient/Parts.lean`,
`Midfall/Proofs/Quotient/Wf.lean`; SPEC §7.4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan QuotientSizes QuotientBlock CompiledQuotient ProtocolPlan g1Bytes keyChecks
  checkInput permQueried domainOk)
open Midfall.Gen.Quotient
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### The plan of a key -/

/-- **The planned buckets are the selectors' columns.** -/
theorem plan_selectors {I : GenInput} {z : QuotientSizes} {p : Plan} (h : Plan.of I z = .ok p) :
    p.protocol.selectors = selectorCols I.vk.cs := by
  rw [(checked_of_plan h).protocol]; rfl

/-! ### What the quotient's planner computed -/

/-- **What the quotient's planner computes on the way to its result.** -/
structure QSteps where
  /-- The hash of the certificate, a word of the key's header. -/
  certHash : Nat
  /-- The compiled program, and what the compiler knows of it. -/
  program : Midfall.Gen.Quotient.Program r
  /-- How each gate is evaluated, in the order of the gates' identities. -/
  forms : List Form
  /-- The gates' polynomials, for generated code. -/
  exprs : List NExpr
  /-- The permutation. -/
  perm : PermPlan
  /-- The lookups. -/
  lookups : List LookupPlan
  /-- The trash arguments. -/
  trash : List QTrash
  /-- The inline gates. -/
  inline : List QIdent
  /-- The native gates. -/
  native : List QIdent

/-- **The steps of the quotient's planner** for the plan `p`, each with its equation, up to the
    quotient's part `Q` of the main block (`Plan.compile`, `quotientProgram`, `quotientParts`,
    `QuotientParts.block`). -/
structure QuotOf (p : Plan) (Q : QuotientBlock) (D : QSteps) : Prop where
  /-- The compiler. -/
  program : compile p.input.vk.cs p.input.vk.csDegree p.qWords.toQLayout D.forms = .ok D.program
  /-- The polynomials of the gates. -/
  exprs : gateExprs p.input.vk.cs p.qWords = .ok D.exprs
  /-- Their addresses have four digits. -/
  range : gatesInRange D.exprs = .ok ()
  /-- The permutation. -/
  perm : permPlan p.input.vk.cs p.input.vk.csDegree p.qWords = .ok D.perm
  /-- The lookups. -/
  lookups : lookupPlans p.input.vk.cs p.input.vk.csDegree p.qWords = .ok D.lookups
  /-- The trash arguments. -/
  trash : trashTerms p.input.vk.cs p.qWords = .ok D.trash
  /-- The interpreter's memory. -/
  cfg : Q.cfg = interpCfg D.program p.quotientMap (p.keyRest D.certHash)
  /-- The test of the addresses. -/
  map : checkMap Q.cfg D.program.bytes.length (sizesOf D.program D.perm D.lookups) p.quotientMap =
    .ok ()
  /-- The inline gates. -/
  inline : identsOf D.program (D.forms.zip D.exprs) .inline = .ok D.inline
  /-- The native gates. -/
  native : identsOf D.program (D.forms.zip D.exprs) .native = .ok D.native
  /-- The generated parts. -/
  parts : Q.parts = partsOf p.quotientMap D.inline D.native D.perm D.lookups D.trash D.program.tails
  /-- The helpers. -/
  helpers : Q.helpers = helpersOf (QParts.lines Q.parts D.program.natives)
  /-- The program for the interpreter: every instruction is one of the interpreter's. -/
  prog : toQL D.program.code = some Q.prog

/-- **When the quotient's planner succeeds, each of its steps did.**

    In words: let `Plan.compile` succeed on the plan `p` with the result `q`, and let `Q` be the
    part of the main block made from it. Then every computation on the way succeeded, the test of
    the memory map included, and `Q` is built from the results. The hash `H` enters only through
    the certificate's hash. Used by every statement about the block. -/
theorem exists_quotOf {p : Plan} {H : Hash} {q : CompiledQuotient} {Q : QuotientBlock}
    (h : p.compile H = .ok q) (hb : q.block = .ok Q) :
    ∃ D, QuotOf p Q D ∧ D.certHash = q.certHash ∧ D.program = q.program := by
  obtain ⟨⟨P, gs⟩, h1, h⟩ := bind_ok h
  obtain ⟨ch, -, h⟩ := bind_ok h
  obtain ⟨⟨P', cfg, parts, helpers⟩, h2, h⟩ := bind_ok h
  cases h
  obtain ⟨prog, h3, hb⟩ := bind_ok hb
  cases hb
  obtain ⟨es, e1, h1⟩ := bind_ok h1
  obtain ⟨⟨⟩, e2, h1⟩ := bind_ok h1
  obtain ⟨ids, -, h1⟩ := bind_ok h1
  obtain ⟨nat, -, h1⟩ := bind_ok h1
  obtain ⟨P'', e3, h1⟩ := bind_ok h1
  cases h1
  obtain ⟨pp, f1, h2⟩ := bind_ok h2
  obtain ⟨ls, f2, h2⟩ := bind_ok h2
  obtain ⟨ts, f3, h2⟩ := bind_ok h2
  obtain ⟨⟨⟩, f4, h2⟩ := bind_ok h2
  obtain ⟨inl, f5, h2⟩ := bind_ok h2
  obtain ⟨nat, f6, h2⟩ := bind_ok h2
  cases h2
  refine ⟨⟨ch, P, _, es, pp, ls, ts, inl, nat⟩,
    ⟨e3, e1, e2, f1, f2, f3, rfl, f4, f5, f6, rfl, rfl, ?_⟩, rfl, rfl⟩
  unfold baseProg at h3
  split at h3
  · cases h3; assumption
  · cases h3

/-! ### The setting of the statements -/

/-- **The planner's results for a typed key**: the plan `p`, the quotient's part `Q` of the main
    block with the steps `D` to it, and the key `vk` whose constraint system was planned. The common
    hypothesis of the theorems on the code, with more in `QSetting`. For the comparison with the
    Reference `QPlanned.common` takes from it what does not depend on the interpreter (`QCommon`).

    `queried` follows from `plan` and `cs` (`Checked.permutation`, `PlanError.permutationQuery`); it
    is a field because every theorem on the permutation uses it. Without it the Reference has no
    value for the permutation's identities, `quotientT` counts none, and the block adds them. -/
structure QPlanned {G : Type} (p : Plan) (vk : VerifyingKey (Fr r) G) (Q : QuotientBlock)
    (D : QSteps) : Prop where
  /-- The plan is the planner's. -/
  plan : ∃ I z, Plan.of I z = .ok p
  /-- The quotient's part of the main block, and the steps to it. -/
  parts : QuotOf p Q D
  /-- The typed key has the planned constraint system. -/
  cs : p.input.vk.cs = vk.cs
  /-- And its degree. -/
  deg : p.input.vk.csDegree = vk.csDegree
  /-- Every column of the permutation has its query. -/
  queried : permQueried vk.cs = true

/-- **The setting of the statements about the block**: the planner's results for a typed key, and
    the code's context `C`.

    Two more hypotheses:
    * `wf`: the interpreter's theorem asks for it. It is a decidable fact about the planned program;
      `wf_of_plan` derives it.
    * `helpers`: the assembled contract declares the helpers that the block calls; true of
      `MainPlan.parts` by construction.

    `QuotientOf.refines` (`Stages/Glue/Quotient.lean`) builds it for every generated contract with
    the interpreter. -/
structure QSetting {G : Type} (C : Ctx) (p : Plan) (vk : VerifyingKey (Fr r) G) (Q : QuotientBlock)
    (D : QSteps) : Prop extends QPlanned p vk Q D where
  /-- The interpreter's memory and program are well-formed. -/
  wf : Midfall.Ir.Qvm.wf Q.cfg Q.prog = true
  /-- The helpers are in the table of functions, as printed. -/
  helpers : ∀ f ∈ Q.helpers, C.F.lookup f.name = some (PFn.sig f).2

/-- The length of the interpreter's program in bytes. -/
abbrev qLen (Q : QuotientBlock) : Nat := (encodeProg Q.prog).length

/-! ### The numbers of the block -/

/-- **What the planner's checks give about the block's numbers.** All fields are equalities and
    bounds of numbers. -/
structure QuotFacts {G : Type} (p : Plan) (vk : VerifyingKey (Fr r) G) (Q : QuotientBlock)
    (D : QSteps) : Prop where
  /-- The interpreter's program has the bytes of the compiled one. -/
  len : qLen Q = D.program.bytes.length
  /-- **The region `data` starts at the map's address**: the hypothesis of `gateIdent_sem`. -/
  base : Q.cfg.dataAddr (qLen Q) = p.quotientMap.dataBase
  /-- So does the region `sel`, which ends the region `data`. -/
  sel : Q.cfg.selAddr (qLen Q) = p.quotientMap.sel
  /-- So does the stack region. -/
  stack : Q.cfg.stackAddr (qLen Q) = p.quotientMap.stack
  /-- `Y_MPTR`. -/
  yIdx : Q.cfg.yIdx = slotIx p .y
  /-- One bucket for each selector. -/
  nsel : Q.cfg.nsel = p.protocol.selectors.length
  /-- The buckets are those of the typed key. -/
  cols : p.protocol.selectors = selectorCols vk.cs
  /-- One tail for each bucket. -/
  tails : D.program.tails.length = Q.cfg.nsel
  /-- The stack region has room for the tables of the permutation and of the lookups. -/
  scratch : scratchWords D.perm D.lookups ≤ Q.cfg.nstack
  /-- Every gap is in the table of powers. -/
  gaps : ∀ g ∈ D.program.gaps, g.getD 0 = 0 ∨ g.getD 0 < Q.cfg.npow
  /-- So is every tail. -/
  tailPow : ∀ g ∈ D.program.tails, g = 0 ∨ g < Q.cfg.npow
  /-- Without a bucket there is no table of powers: then its loop is not printed. -/
  nopow : Q.cfg.nsel = 0 → Q.cfg.npow = 0
  /-- The interpreter's table of constants is the program's. -/
  consts : D.program.consts <+: Q.cfg.pre.drop Q.cfg.chead

/-- A number of at most the largest power is 0 or in the table of powers. -/
private theorem lt_powerWords {g m : Nat} (h : g ≤ m) : g = 0 ∨ g < powerWords m := by
  unfold powerWords; split <;> omega

/-- A tail is at most the largest power. -/
private theorem le_maxPower {gs : List (Option Nat)} {tl : List Nat} {g : Nat} (h : g ∈ tl) :
    g ≤ maxPower gs tl := by
  have hm : ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
    intro l
    induction l with
    | nil => simp
    | cons b l ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (max a b)
      exact ⟨by simp only [List.foldl_cons]; omega,
        List.forall_mem_cons.2 ⟨by simp only [List.foldl_cons]; omega, h2⟩⟩
  exact (hm _ 0).2 g (List.mem_append_right _ h)

/-- Without a bucket no power is needed: the main accumulator has no gap. -/
private theorem maxPower_main {ts : List Target} (h : ∀ t ∈ ts, t = .main) :
    ∀ (l : Last) (n : Nat), maxPower (gaps l n ts) [] = 0 := by
  induction ts with
  | nil => intros; rfl
  | cons t ts ih =>
    obtain ⟨rfl, h2⟩ := List.forall_mem_cons.1 h
    intro l n
    simpa [maxPower, gaps, Last.gap, Last.set] using ih h2 l (n + 1)

/-- **The facts about the block's numbers**, from the planner's results.

    In words: every field of `QuotFacts`. The addresses are those that `checkMap` compared; the
    sizes are those that `interpCfg` takes from the compiled program; the compiler counts the
    buckets, the gaps and the tails with the key's selectors (`compiled`, `gap_le`). -/
theorem quotFacts {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock}
    {D : QSteps} (S : QPlanned p vk Q D) : QuotFacts p vk Q D := by
  obtain ⟨n, code, C, -⟩ := compiled S.parts.program
  have hlen : qLen Q = D.program.bytes.length := by rw [qLen, toQL_encode S.parts.prog]; rfl
  have hA := S.parts.map
  unfold checkMap at hA
  split at hA <;> [cases hA; skip]
  next hf =>
  split at hA <;> [skip; cases hA]
  next hroom =>
  simp only [List.find?_eq_none, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not, not_not] at hf
  obtain ⟨m1, m2, -, -, m5⟩ := hf
  obtain ⟨I, z, hp⟩ := S.plan
  have hc : p.protocol.selectors = selectorCols vk.cs := by
    rw [plan_selectors hp, ← plan_input hp, S.cs]
  have ht : D.program.tails.length = (selectorCols vk.cs).length := by
    simp [C.tail, Midfall.Gen.Quotient.tails, S.cs]
  have hcfg := S.parts.cfg
  have hnst : Q.cfg.nstack = (p.quotientMap.top - p.quotientMap.stack) / 32 := by rw [hcfg]; rfl
  have hnsel : Q.cfg.nsel = D.program.tails.length := by rw [hcfg]; rfl
  have hnpow : Q.cfg.npow = powerWords D.program.maxPower := by rw [hcfg]; rfl
  refine ⟨hlen, by rw [hlen, m1], by rw [hlen, m2], by rw [hlen, m5], by rw [hcfg]; rfl,
    by rw [hnsel, ht, hc], hc, hnsel.symm, ?_, fun g hg => ?_, fun g hg => ?_, fun h0 => ?_, ?_⟩
  · have : scratchWords D.perm D.lookups ≤ (sizesOf D.program D.perm D.lookups).stack :=
      le_max_right ..
    omega
  · rw [hnpow]; exact lt_powerWords (gap_le C hg)
  · rw [hnpow]; exact lt_powerWords (by rw [C.power]; exact le_maxPower hg)
  · rw [hnsel, ht] at h0
    have h1 : D.program.tails = [] := List.length_eq_zero_iff.1 (ht.trans h0)
    rw [hnpow, C.power, h1, C.gap, maxPower_main, powerWords, ite_eq_left rfl]
    intro t hm
    rcases List.mem_append.1 hm with hm | hm
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hm
      cases e : g.target with
      | main => rfl
      | sel s => have := gateIds_sel C.gate g hg s e; rw [S.cs] at this; omega
    · exact List.eq_of_mem_replicate hm
  · rw [hcfg]; simp [interpCfg]

/-- The interpreter's region `data` is the one of the memory map. -/
theorem QPlanned.dataAt {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock}
    {D : QSteps} (S : QPlanned p vk Q D) : DataAt p Q.cfg (qLen Q) :=
  ⟨(quotFacts S).base, (quotFacts S).sel⟩

/-- **The part of the interpreter's plan that both quotients have**: the constraint system, the
    addresses, the gates, the plans of the three families. -/
theorem QPlanned.common {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock}
    {D : QSteps} (S : QPlanned p vk Q D) : QCommon p vk D.perm D.lookups D.trash where
  plan := S.plan
  cs := S.cs
  deg := S.deg
  queried := S.queried
  gates := by
    obtain ⟨n, code, K, -⟩ := Midfall.Proofs.Quotient.compiled S.parts.program
    exact ⟨_, S.cs ▸ K.gate⟩
  perm := S.cs ▸ S.deg ▸ S.parts.perm
  lookups := S.cs ▸ S.deg ▸ S.parts.lookups
  trash := S.cs ▸ S.parts.trash

/-! ### The planned program is well-formed -/

/-- **The planned program is well-formed.**

    In words: `QSetting.wf` follows from the planner's success and two more facts:
    * `htop`: the memory that the contract uses ends below `2^32`. The last stage of the generator
      makes a layout with this bound (`traceMptr_lt`, `Stages/Glue/Facts.lean`).
    * `hkey`: the key has a commitment. The interpreter reads whole words of its program, also at
      the last bytes, so a word must follow the program in the key's payload. A key without a fixed
      column and without a permutation has none; the planner refuses it (`PlanError.keyShape`, "no
      commitment").

    This is `compile_wf` for the memory that the planner lays out. -/
theorem wf_of_plan {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {Q : QuotientBlock}
    {D : QSteps} (S : QPlanned p vk Q D) (htop : p.layout.traceMptr < 2 ^ 32)
    (hkey : 0 < (p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).size) :
    Midfall.Ir.Qvm.wf Q.cfg Q.prog = true := by
  -- Strategy: `compile_wf`; the sizes and addresses are those that `checkMap` compared.
  have F := quotFacts S
  have hcfg := S.parts.cfg
  have ha := places_plan p
  have hd := fun a h => InMap.inData S.dataAt (a := a) h
  have hA := S.parts.map
  unfold checkMap at hA
  split at hA <;> [cases hA; skip]
  split at hA <;> [skip; cases hA]
  next hroom =>
  have h1 : D.program.maxStack ≤ (sizesOf D.program D.perm D.lookups).stack := le_max_left ..
  have h2 : Q.cfg.nstack = (p.quotientMap.top - p.quotientMap.stack) / 32 := by rw [hcfg]; rfl
  have ht : p.quotientMap.top = p.layout.traceMptr := rfl
  have ok : Q.cfg.ok (qLen Q) = true := by
    simp only [QCfg.ok, Bool.and_eq_true, decide_eq_true_eq]
    have hy : InMap p.quotientMap p.quotientMap.y := by
      have h4 : p.quotientMap.y = p.quotientMap.dataBase +
        32 * p.protocol.challengePhases.flatten.length + 32 * 4 := rfl
      have h5 : p.quotientMap.sel = p.quotientMap.dataBase +
        32 * p.protocol.challengePhases.flatten.length + 32 * Gen.Window.evals.word +
        32 * p.protocol.evals.length + g1Bytes * p.addresses.commitmentG1s := rfl
      have h6 : 4 < Gen.Window.evals.word := by decide
      unfold InMap
      omega
    have h3 : Q.cfg.tail.size =
        128 * (p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).size := by
      obtain ⟨I, z, hp⟩ := S.plan
      rw [hcfg]
      change ((p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).flatMap
        (·.data)).size = _
      rw [plan_input hp]
      exact size_flatMap fun c hc => (checked_of_plan hp).key.comSize c hc
    refine ⟨⟨⟨?_, ?_⟩, by omega⟩, by omega⟩
    · rw [QCfg.endAddr, F.stack, h2]; omega
    · have h4 := (hd _ hy).high
      have h5 : Q.cfg.yIdx = (p.quotientMap.y - p.quotientMap.dataBase) / 32 := by rw [hcfg]; rfl
      rw [F.base] at h4
      omega
  refine compile_wf (by decide) S.parts.program S.parts.prog F.consts
    ⟨fun c r a e => hd a (ha.fixed c r a e), fun c r a e => hd a (ha.advice c r a e),
      fun c r a e => hd a (ha.committed c r a e), fun i a e => hd a (ha.challenge i a e)⟩ ok
    (by rw [F.nsel, F.cols, S.cs]) (by rw [hcfg]; exact le_rfl) ?_ (by rw [hcfg]; exact le_rfl)
  omega

end Midfall.Proofs.Algebra.Stages
