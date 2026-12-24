# 12 - Baseline mining: what the earlier attempt (branch `formal/baseline`) designed, proved and learned about security statements

Scope: read-only mining of `B = /Users/juliencoolen/midfall` (branch `formal/baseline`), compared with the
current tree `W = /Users/juliencoolen/midfall/.claude/worktrees/reference-lean4-verifier-spec-8ff011`.
All paths below are relative to `B/formal` unless prefixed with `W/`.
Line numbers are those of the files as read on 2026-12-24.

Status of this report: complete (sections 1 to 8 as briefed, section 9 gives the limits). Entries marked
**[mine]** in section 3 are defects found during this reading that the baseline documents do not record:
A15 (usable rows off by one), A16 (lookup selector ignored), A17 (theta, beta, gamma counts too small), C4.

---

## 1. The statements designed for soundness and completeness (plan Section 9, S1 to S7)

### 1.0 Where they live

* The security statements S1 to S7 exist ONLY as pseudo-Lean in `docs/PLAN.md` section 9.4 (lines 341-423).
  They were never turned into compiled Lean. `grep` for `halo2_knowledgeSound`, `halo2PIOP_rbrKS`,
  `kzgMultiOpen_binding`, `keccakChain_simulates_fs`, `alpha_batching_sound`, `halo2_complete`,
  `contract_knowledgeSound` under `Midfall/` finds no declaration (see section 2).
* The frozen file `Midfall/Statements.lean` (127 lines) holds only three statements, none of which is a
  security statement: `verifyNative_iff_msgs` (proved), `verifyMsgs_iff_spec` (`sorry`), `contractRef_noAcc`
  (`sorry`, superseded).
* The plan's directory layout promised `Security/{ROM,AGM,Games,PIOP,KZG,FiatShamir,Batching,Completeness,Main}.lean`
  and `Halo2/Spec/{Relation,Keygen,Degrees,Piop,Refinement}.lean` (`docs/PLAN.md:126-127`). What exists:
  `Security/{Challenges,SRS}.lean` and `Halo2/Spec/{Relation,Degrees,Piop,Lemmas}.lean`. No `Keygen`, no
  `Refinement`, no `ROM`, `AGM`, `Games`, `PIOP`, `KZG`, `FiatShamir`, `Batching`, `Completeness`, `Main`.

### 1.1 The proof architecture the plan drew (`docs/PLAN.md:36-48`)

```
RV[Rust verifier] -->|port + conformance| L0[L0 Exec]
L0 -->|refinement| L1[L1 Spec]
L1 -->|rbrKS+KZG+FS| S1[halo2_ks]
...
CR -->|alpha batching| S7[contract_ks]
S1 --> S7
```

Trusted-base rows relevant to security (`docs/PLAN.md:76-78`):

> | Keccak-256 | concrete for execution; a random oracle in the security proofs; known-answer tests. The lowering proofs work for **any** hash `H` |
> | q-DLOG in AGM (and/or ArkLib ARSDH and KZG function binding) | assumption |
> | AGM | modelled as a restriction on adversaries: they must output representations |

Out of scope there (`docs/PLAN.md:83`): "exact gas, prover code (the honest prover exists only as a mathematical
spec), keygen code (the VK is imported from Rust and `transcript_repr` is taken as given)".

### 1.2 The L0/L1 interface statements (plan 9.2, `docs/PLAN.md:284-306`)

Pseudo-Lean as planned:

```lean
theorem verifyNative_iff_msgs : verifyNative F p vk inst π = .ok () ↔
  ∃ ms, decodeRust E F vk inst π = some ms ∧ verifyMsgs E keccak256 F p vk inst ms = .ok ()
theorem verifyMsgs_iff_spec (hwf : vk.WellFormed F) :
  (verifyMsgs E H F p vk inst ms).isOk ↔ Spec.accepts H F p vk inst ms
```

As compiled and frozen (`Midfall/Statements.lean:66-70` and `:93-95`), after amendment D-P27:

```lean
theorem verifyNative_iff_msgs (hc : E.g1.compressedRoundtrip) :
    verifyNative (Gₜ := Gₜ) E F params vk inst π = .ok () ↔
      ∃ ms, decodeRust (Gₜ := Gₜ) E F vk inst π = some ms ∧
        verifyMsgs (Gₜ := Gₜ) E keccak256 F params vk inst ms = .ok () :=
  Midfall.Lowering.verifyNative_iff_msgs_codec E F params vk inst π hc
```

```lean
theorem verifyMsgs_iff_spec (hwf : vk.WellFormed F) :
    (verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms).isOk ↔
      Spec.accepts E H F params vk inst ms := by sorry
```

with the right-hand side a hole (`Midfall/Halo2/Spec/Piop.lean:64-67`):

```lean
def accepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) : Prop := sorry
```

So the refinement theorem (operational verifier to mathematical verifier), the keystone for S1, was `sorry` on
BOTH sides: the theorem and the predicate it is about. See section 2.

### 1.3 The relation (plan 9.3, `docs/PLAN.md:321-339`)

```lean
namespace Midfall.Halo2.Spec
structure CircuitIndex where
  cs : ConstraintSystem Fr;  k : ℕ
  fixed : Fin cs.numFixedColumns → Fin (2^k) → Fr
  perm  : PermutationAssembly cs k;  repr : Fr                 -- transcript_repr as given by Rust
def keygenVK (s : SRS N) (idx) : VerifyingKey                  -- commitments [p(τ)]₁ of interpolated columns / σ
structure Witness (idx) where advice : Fin idx.cs.numAdviceColumns → Fin idx.n → Fr
def Satisfies (idx) (inst : Array Fr) (w : Witness idx) : Prop :=
  CommittedInstanceZero idx                                     -- identity commitment (assessment F3)
  ∧ (∀ g ∈ idx.cs.gates, ∀ p ∈ g.polys, ∀ i ∈ idx.usable, evalRow idx inst w p i = 0)
  ∧ (∀ c ∈ idx.perm.cycles, ∀ a ∈ c, ∀ b ∈ c, cell idx inst w a = cell idx inst w b)
  ∧ (∀ L ∈ idx.cs.lookups, ∀ inp ∈ L.inputs, ∀ i ∈ idx.usable, ∃ j ∈ idx.usable,
        rowTuple idx inst w inp i = rowTuple idx inst w L.table j)
  ∧ (∀ T ∈ idx.cs.trashcans, ∀ i ∈ idx.usable, evalRow idx inst w T.selector i = 1 →
        ∀ c ∈ T.constraints, evalRow idx inst w c i = 0)
def Rel (idx) : Set (Array Fr × Witness idx) := {p | Satisfies idx p.1 p.2}
```

The compiled version is in section 4.

### 1.4 The security statements (plan 9.4, `docs/PLAN.md:341-423`), verbatim

```lean
namespace Midfall.Security
abbrev roSpec := (ByteArray →ₒ H256)
structure SRS (N) where g1Pow : Fin N → G1; g2 sg2 : G2
def SRS.gen (N) (τ : Fr) : SRS N := ⟨fun i => (τ ^ i.val) • G1.gen, G2.gen, τ • G2.gen⟩
structure Rep (N) where pt : G1; coeff : Fin N → Fr                   -- AGM representation
def Rep.Valid (s : SRS N) (r : Rep N) : Prop := r.pt = ∑ i, r.coeff i • s.g1Pow i
structure AlgProof (N) where
  inst : Array Fr;  msgs : List (Fr ⊕ Rep N);  accReps : Option (Rep N × Rep N)
abbrev Adversary (N) := SRS N → OracleComp roSpec (AlgProof N)
abbrev Extractor (idx N) := SRS N → AlgProof N → QueryLog roSpec → Witness idx   -- straight-line
def verifyRO (F) (p) (vk) (inst) (ms) : OracleComp roSpec Bool          -- verifyMsgs with H := query

def ksGame (F idx N) (A : Adversary N) (E : Extractor idx N) : ProbComp Bool := do
  let τ ← $ᵗ Fr;  let s := SRS.gen N τ;  let vk := keygenVK s idx
  let ((π, ok), log) ← (simulateQ randomOracle.withLogging (do
      let π ← A s;  let ok ← verifyRO F s.params vk π.inst π.msgs';  pure (π, ok))).run ∅
  pure (ok && π.repsValid s && !((π.inst, E s π log) ∈ Rel idx))

def qdlogGame (N) (B : SRS N → ProbComp Fr) : ProbComp Bool := do
  let τ ← $ᵗ Fr;  pure ((← B (SRS.gen N τ)) == τ)

def chalMass (F : Features) (s : ℕ) : ℝ≥0 :=                          -- ⌈2^256/r⌉ = 3
  if F.truncatedChallenges then s / 2^128 else 3 * s / 2^256
inductive Chal | theta | beta | gamma | trash | y | x | x1 | x2 | x3 | x4
def roundErr (F idx) : Chal → ℝ≥0                      -- degrees defined in Spec/Degrees (paper proof first)
  | .theta => chalMass F (degTheta idx) | .beta => chalMass F (degBeta idx)
  | .gamma => chalMass F (degGamma idx) | .trash => chalMass F (degTrash idx)
  | .y => chalMass F (numConstraints idx) | .x => chalMass F (idx.cs.degree * idx.n + idx.n)
  | .x1 => chalMass F (maxPolysPerSet idx) | .x2 => chalMass F (numPointSets idx)
  | .x3 => chalMass F (maxSetSize idx * idx.n) | .x4 => chalMass F (numPointSets idx + 1)
def ksErr (F idx qH) : ℝ≥0 := (qH + 1) * ∑ c, roundErr F idx c + (qH + verifierQueries idx)^2 / 2^256

/-- S1 MAIN: knowledge soundness of the native verifier, AGM + ROM, reducing to q-DLOG. -/
theorem halo2_knowledgeSound (idx) (hwf : idx.WellFormed .solidity) (h1 : idx.cs.numChallenges = 0)
    (N) (hN : idx.srsBound ≤ N) (A : Adversary N) (qH) (hq : A.queryBound qH) :
    Pr[= true | ksGame .solidity idx N A (halo2Extractor idx)]
      ≤ ksErr .solidity idx qH + Pr[= true | qdlogGame N (qdlogReduction idx A)]
-- halo2Extractor: advice column j := evaluations on the domain of the polynomial given by the AGM
-- coefficients of the j-th advice commitment.

/-- S2: the PIOP in ArkLib (polynomial oracles; challenges are H256, mapped by frOfDigest). -/
theorem halo2PIOP_rbrKS (idx) (hwf) (h1) :
  (halo2PIOP .solidity idx).verifier.rbrKnowledgeSoundness (init := pure ()) (impl := idImpl)
    (Rel idx) acceptRejectOracleRel (fun i => roundErr .solidity idx (chalOf i))

/-- S3: KZG multi-open evaluation binding in AGM (multi_prepare + DualMSM.check). -/
theorem kzgMultiOpen_binding (N) (A) (hq) :
  Pr[multiOpenAccepts ∧ ∃ q ∈ queries, q.eval ≠ (polyOf q.rep).eval q.point]
    ≤ (qH + 1) * (roundErr F idx .x1 + roundErr F idx .x2 + roundErr F idx .x3 + roundErr F idx .x4)
      + Pr[= true | qdlogGame N (kzgReduction A)]
-- alternative instantiation: ArkLib KZG.CommitmentScheme.function_binding under ARSDH

/-- S4: the Keccak hash chain in the ROM simulates ArkLib's FS oracle on the injective encoding
    (repr, instances, prefix), up to chain collisions. -/
theorem keccakChain_simulates_fs : ∀ A E, Pr[E | chainGame A] ≤ Pr[E | fsGame A] + (qH + V)^2 / 2^256
theorem verifyRO_eq_compiled : verifyRO F p vk inst ms = (fsKeccak (compileKZG (halo2PIOP F idx))).verify …

/-- S5: accumulator α batching (exact preimage = baseline FinalPairing.yul, incl. vk_digest). -/
def alphaOf (H) (vkd : Fr) (g : DualMSM) (a : KzgAcc) : Fr :=
  let α := frOfDigest (H (tag ++ vkd.toBE ++ g.right.toEip ++ g.left.toEip ++ a.right.toEip ++ a.left.toEip))
  if α = 0 then 1 else α
def batchedCheck (p α g a) : Bool := e (g.right + α • a.right) p.g2 * e (g.left + α • a.left) (-p.sg2) = 1
theorem batched_complete (h : g.check p ∧ a.check p) : ∀ α, batchedCheck p α g a
theorem batched_atMostOneRoot (h : ¬(g.check p ∧ a.check p)) : {α | batchedCheck p α g a}.Subsingleton
theorem alpha_batching_sound (A : OracleComp roSpec (DualMSM × KzgAcc)) (hq : A.queryBound qH) :
  Pr[do let (g,a) ← A; let α ← alphaRO vkd g a; pure (batchedCheck p α g a && !(g.check p && a.check p))]
    ≤ 6 * (qH + 1) / 2^256

/-- S6: completeness against a spec-level honest prover. -/
theorem halo2_complete (idx hwf h1 inst w) (hw : (inst, w) ∈ Rel idx) (N hN) :
  Pr[= true | do let τ ← $ᵗ Fr; let s := SRS.gen N τ; let ms ← honestProve .solidity s idx inst w
                 verifyRO .solidity s.params (keygenVK s idx) inst ms] ≥ 1 - complErr .solidity idx

/-- S7 MAIN: deployed contract. The adversary outputs calldata plus AGM representations; KECCAK256 is
    the RO inside yul-semantics. This follows from S1, S5, L1 and lazy sampling (Security/ROM). -/
theorem contract_knowledgeSound (g o L) (hL : g.lower o = .ok L) (hsup : Supported g o) (A qH hq) :
  Pr[= true | contractKsGame g L N A (contractExtractor g)]
    ≤ ksErr .solidity g.idx qH + (if g.cfg.accumulator.isSome then 6 * (qH + 1) / 2^256 else 0)
      + Pr[= true | qdlogGame N (B A)]
-- success event: verifier returns abiTrue ∧ reps valid ∧ ¬(decodes to (ms, inst) ∧ (inst, E…) ∈ Rel ∧ AccOK)
```

### 1.5 The prose plan attached to these statements

* Proof order (`docs/PLAN.md:560-561`): "Write the paper proof first in `docs/security.tex`: PLONK, plookup/logUp,
  the Halo2 book, the foreign-field paper (for accumulator limbs), and ArkLib KZG function binding." then
  "... → S5 → S2 (one sub-argument at a time: gates/vanishing, permutation, logUp, trash) → S3 → S4 → S1 → S7 ...".
* Milestone M9 (`docs/PLAN.md:582`): "Security | S1–S7 with no `sorry`; axioms limited to the trusted base", blocked
  by R-22 (`docs/PLAN.md:666`).
* The AGM: "modelled as a restriction on adversaries: they must output representations" (`docs/PLAN.md:78`);
  the adversary type is `SRS N → OracleComp roSpec (AlgProof N)` and `AlgProof.msgs : List (Fr ⊕ Rep N)`; the game
  conjoins `π.repsValid s`. The extractor is straight-line: `SRS N → AlgProof N → QueryLog roSpec → Witness idx`,
  "advice column j := evaluations on the domain of the polynomial given by the AGM coefficients of the j-th
  advice commitment".
* The use of ArkLib: S2 is stated as `(halo2PIOP .solidity idx).verifier.rbrKnowledgeSoundness (init := pure ())
  (impl := idImpl) (Rel idx) acceptRejectOracleRel (fun i => roundErr .solidity idx (chalOf i))`; S4 identifies
  the Keccak chain with "ArkLib's FS oracle on the injective encoding (repr, instances, prefix)" and
  `verifyRO_eq_compiled` identifies `verifyRO` with `(fsKeccak (compileKZG (halo2PIOP F idx))).verify`.
  Risk note (`docs/PLAN.md:619`): "the status of ArkLib's AGM and FS theorems (AGM `run` is currently `sorry`).
  Mitigation: our own `Security/AGM` plus specialised FS and PCS lemmas."
* The round errors: one `chalMass` per challenge in `Chal = theta | beta | gamma | trash | y | x | x1 | x2 | x3 | x4`,
  with bad-set sizes `degTheta, degBeta, degGamma, degTrash, numConstraints, cs.degree*n + n, maxPolysPerSet,
  numPointSets, maxSetSize*n, numPointSets+1`; total `ksErr = (qH+1) * Σ roundErr + (qH + verifierQueries)^2 / 2^256`.
  The per-round corrections made later are in sections 5 and 6 of this report.
* Risk notes that touch the statements (`docs/PLAN.md:625-632`): R-22 truncated batching coefficients "BLOCKS S1/S3";
  "F2 (truncation) is handled by `chalMass`"; "F3 becomes `CommittedInstanceZero`"; "Multi-phase circuits are
  excluded (`numChallenges = 0`)".

---

## 2. What was actually proved, what was `sorry`, what was abandoned, and why

### 2.1 One-paragraph verdict

No security theorem was ever stated in compiled Lean, and none was proved. S1 to S7 stayed pseudo-Lean in
`docs/PLAN.md`. The security track produced (a) the relation and the degree and count definitions, (b) arithmetic
facts about the challenge distribution, (c) two definitions for the SRS and the AGM representation, (d) algebra
lemmas, and (e) the deterministic half of the alpha-batching argument. Everything probabilistic (a game, an
adversary type, an oracle, an extractor, a PIOP, a round-by-round bound, a Fiat-Shamir step) is absent.
`grep -rn -E "halo2_knowledgeSound|halo2PIOP|kzgMultiOpen_binding|keccakChain_simulates|alpha_batching_sound|
halo2_complete|contract_knowledgeSound|ksGame|qdlogGame|AlgProof" --include=*.lean Midfall` returns nothing
(checked 2026-12-24). The only ArkLib/VCVio/CompPoly imports in all of `B/formal/Midfall` are
`ArkLib.Data.GroupTheory.PrimeOrder`, `ArkLib.Commitments.Functional.KZG.Basic` (in `Common/Curve.lean` and a
two-line `Probe/ArkLibProbe.lean`), `VCVio.Algorithms.Keccak`, `CompPoly.Fields.BLS12_381.Basic` and
`CompPoly.Fields.PrattCertificate`. No file imports `OracleComp`, `ProtocolSpec`, `ArkLib.Interaction` or any
ArkLib security definition.

### 2.2 Table: designed object -> state at the end of the baseline

| Plan object | Compiled Lean? | State | Where |
|---|---|---|---|
| `Spec.Rel`, `Satisfies`, `CircuitIndex`, `Witness`, `evalRow` | yes | definitions, with KATs; one conjunct is `True` (section 4) | `Midfall/Halo2/Spec/Relation.lean` |
| `keygenVK` (plan 9.3) | no | never written; `Halo2/Spec/Keygen.lean` does not exist | - |
| `Spec.accepts` (the abstract verifier, plan 9.2) | yes, as a hole | `: Prop := sorry` | `Midfall/Halo2/Spec/Piop.lean:64-67` |
| `verifyMsgs_iff_spec` (L0/L1 refinement) | yes | `:= by sorry`; old text refuted, statement amended (D-P27) | `Midfall/Statements.lean:93-95` |
| `verifyNative_iff_msgs` (bytes vs messages) | yes | PROVED, after the codec-law hypothesis was added | `Midfall/Statements.lean:66-70` |
| `Chal`, `chalMass`, mass constant 3, truncation factor | yes, twice (R-24) | arithmetic PROVED | `Midfall/Security/Challenges.lean`, `Midfall/Halo2/Spec/Degrees.lean` |
| `roundErr`, `ksErr` | yes | definitions only, never used by a theorem; two inputs flagged NOT JUSTIFIED (`verifierQueries`, `srsBound`) | `Degrees.lean:824-877` |
| `CircuitIndex.WellFormed` | yes | definition + KAT witness; known to be incomplete (section 5) | `Degrees.lean:916-929` |
| `SRS`, `SRS.gen`, `Rep`, `Rep.Valid` | yes | definitions only | `Midfall/Security/SRS.lean` |
| `AlgProof`, `Adversary`, `Extractor`, `ksGame`, `qdlogGame`, `roSpec` | no | never written | - |
| S2 `halo2PIOP`, `halo2PIOP_rbrKS` | no | never written; paper proof has an open problem at its core | `docs/security.tex` |
| S3 `kzgMultiOpen_binding` | no | never written; assumption changed from q-DLOG to ARSDH on paper (D-P22) | - |
| S4 `keccakChain_simulates_fs` | no | never written; re-planned onto ArkLib `Interaction` (D-P29), not executed | - |
| S5 alpha batching | partly | deterministic halves PROVED (`batched_complete`, `batched_atMostOneRoot`, `alpha_atMostOne`, `at_most_one`); the probability bound `6(qH+1)/2^256` is a paper sketch | `Midfall/Lowering/Accumulator.lean:1245,1260`, `Midfall/LoweringV3/Widening.lean:312`, `Midfall/Compiler/Decider/Preparation.lean:97` |
| S6 `halo2_complete` | no | never written | - |
| S1 `halo2_knowledgeSound` | no | never written; "conditional" theorem on paper only | `docs/security.tex:229-236` |
| S7 `contract_knowledgeSound` | no | never written; R-62: "Nothing schedules that bridge" | `docs/REVIEW.md:2194-2196` |

### 2.3 What is proved, verbatim (the reusable facts)

Arithmetic of the challenge distribution (`Midfall/Security/Challenges.lean`, all closed by `decide` or short
`ENNReal` arithmetic):

```lean
def truncPreimageCount : Nat := 0x73eda753299d7d483339d80809a1d806
theorem truncPreimageCount_ceiling :
    truncPreimageCount = (Midfall.Assumptions.r + 2 ^ 128 - 1) / 2 ^ 128 := by decide
noncomputable def chalMass (F : Halo2.Features) (c : Chal) (s : Nat) : ENNReal :=
  3 * ((chalFactor F c * s : Nat) : ENNReal) / (2 : ENNReal) ^ 256
theorem chalMassUniform_lt_x3_mass :
    chalMassUniform 1 < chalMass Halo2.Features.solidity Chal.x3 1
theorem challenge_mass_constant : 2 * r_literal < 2 ^ 256 ∧ 2 ^ 256 < 3 * r_literal := by decide
```

and in `Midfall/Halo2/Spec/Degrees.lean`: `scalarOrder_prime`, `scalarOrder_bits`, `scalarOrder_bracket`
(`2r < 2^256 < 3r`), `chal_mass_ceiling : (2 ^ 256 + scalarOrder - 1) / scalarOrder = 3`, `truncPreimageCount_eq`,
`roundErrDegrees_wiring` (all `rfl`).

Algebra (`Midfall/Halo2/Spec/Lemmas.lean`): `pairing_reorder`, `rustEq_iff`, `contractEq_iff`,
`zH_vanishes (h : ω ^ n = 1) : (ω ^ i) ^ n = 1`, `rotate_omega_eq` (unreduced form only), `dualMsm_scale_check
(hc : c ≠ 0)`, `contractEq_scale`, and `example`s over `ZMod 17` showing that `hc` is necessary.

The deterministic core of the alpha batching (`Midfall/Lowering/Accumulator.lean:1245-1266`), which is the
only piece of S5 that exists in Lean:

```lean
theorem batched_complete (params : ParamsVerifierKZG G₁ G₂) (d : DualMSM (Fr p) G₁ G₂ Gₜ)
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (tbl : Array (String × G₁))
    (hWf : d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size)
    (hd : DualMSM.check d params = true) (ha : KzgAcc.check a params tbl = true)
    (alpha : Fr p) : batchedCheck params alpha d a tbl = true

theorem batched_atMostOneRoot (params : ParamsVerifierKZG G₁ G₂)
    (d : DualMSM (Fr p) G₁ G₂ Gₜ) (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (tbl : Array (String × G₁))
    (hWf : d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size)
    (hbad : DualMSM.check d params = false \/ KzgAcc.check a params tbl = false)
    (alpha beta : Fr p) (hα : batchedCheck params alpha d a tbl = true)
    (hβ : batchedCheck params beta d a tbl = true) : alpha = beta
```

The later compiler track restated it at the reference level and removed the `hWf` hypothesis by proving it
(`prep_wf`), `Midfall/Compiler/Decider/Preparation.lean:97-103`:

```lean
theorem at_most_one {H : Hash} {a : KzgAcc (Fr r) G₁ G₂ Gₜ}
    {ms : List (Msg (Fr r) G₁)} {α β : Fr r}
    (hp : prepareMsgs (Gₜ := Gₜ) R.E H Features.solidity R.vk u ms = .ok d)
    (bad : d.check R.params = false ∨ a.check R.params accBases = false)
    (hα : batchedCheck R.params α d a accBases = true)
    (hβ : batchedCheck R.params β d a accBases = true) : α = β
```

and the two-directional shape that the accumulator statement finally took
(`Midfall/LoweringV3/Widening.lean:236-289`): `RustAcceptsBoth -> LeanAcceptsAcc` (exact, for every hash), and
`LeanAcceptsAcc -> RustAcceptsBoth ∨ AlphaCollision`, where `AlphaCollision` is the named bad event. The last
public summary says of it (`docs/certified-verifier-spec.tex:262`): "Lean attaches no probability to hitting
it. `docs/security.tex` sketches a random-oracle bound on paper."

### 2.4 What stayed `sorry`

From `SORRY.md` (security-relevant rows only): `Midfall.Halo2.Spec.accepts | def | OPEN | removed by Phase 4
(spec layer)`; `Midfall.Statements.verifyMsgs_iff_spec | OPEN | frozen statements (S1..S7 land later)`;
`Midfall.Statements.contractRef_noAcc | OPEN` (superseded, derivable, kept as a hole on purpose, D-P27);
`Midfall.Lowering.end_to_end_acc_complete | VACUOUS`. The same file lists "Upstream sorries we must not depend
on": ArkLib `AGM/Basic.lean:189`, `FiatShamir/Basic.lean:173`, `Implications.lean:49/:189`, all `liftContext_*`,
all `append_*`.

### 2.5 What was abandoned, and the recorded reasons

1. **The whole security track (milestone M9).** Scope was cut to the lowering theorem by D-P44 (V2) and D-P60
   (V3). The last public summary (`docs/certified-verifier-spec.tex:65`): "nothing here is proved about `solc`,
   bytecode, or the cryptographic soundness of Halo2"; (`:394`) "Protocol soundness | The theorem says the
   contract agrees with the reference, not that accepted statements are true. The paper argument in
   `docs/security.tex` is a draft. It has no error bound for the truncated batching challenges used in the
   deployed profile, and leaves the nonzeroness of the batched identities open."
2. **Blocker R-22 (truncated powers)**, `docs/REVIEW.md:481-531`: "The x1 batching equation the verifier checks
   is `sum_j truncate(x1^j) * C_j = 0` in Fr. That is **not a polynomial equation in x1** ... So the
   Schwartz-Zippel step that justifies `roundErr .x1 = chalMass(maxPolysPerSet)` and `roundErr .x4 =
   chalMass(numPointSets + 1)` does not apply". Decided option (b) (keep truncation, re-derive the rows; D-P14);
   the re-derivation was never produced. D-P22 then scoped S1/S3 to the UNTRUNCATED profile
   (`docs/design.md:894-901`) and D-P29 proposed "the truncation bound as a **named, parameterised assumption**"
   (`docs/design.md:1105-1109`). Neither was written in Lean.
3. **The paper proof stops at its core step.** `docs/security.tex` section 3 carries `Open problem
   [nonzeroness]`: showing that a false statement makes the batched identity a NONZERO polynomial in the
   challenge is "the actual content of the proof" and is unproved; section 8 lists the open problems
   (nonzeroness, truncation, accumulator divergence R-10/R-26, malleability R-25, the delta hypothesis R-3 ext,
   `srsBound` R-23, the optimizer).
4. **The abstract verifier was never defined.** `Spec.accepts := sorry` (`Piop.lean:64-67`), so the refinement
   `verifyMsgs_iff_spec` had no right-hand side, and S2 (which is a statement about `halo2PIOP`) had no object.
5. **The assumption was never settled in the plan text.** R-61 item 6 (`docs/REVIEW.md:2132-2134`): "PLAN 9.4
   still states S1 at `.solidity` (truncated) against q-DLOG while `D-P22` says untruncated and ARSDH; sections
   13 and 14.6 still say R-22 'needs a decision'."
6. **The library route was mis-inventoried for 60 rounds.** The first inventory concluded that ArkLib had no
   Fiat-Shamir soundness and sorry'd composition; R-61 found the sorry-free `ArkLib/Interaction/` layer.
   D-P29 moved the plan there; nothing was built on it (section 7).
7. **No owner.** R-62 (`docs/REVIEW.md:2192-2196`): "If `PROOF-PLAN` is treated as retired, **the security track
   has no maintained plan.** Worse, S7 needs `lowering_equivalence` *composed with* the refinement
   `verifyMsgs_iff_spec` - which P-SE's own finding 2 says is unprovable as written, and `Spec.accepts` is still
   `sorry`. Nothing schedules that bridge."

### 2.6 Things I could not verify

* I did not run `lake build` or `#print axioms` (forbidden by my brief). "PROVED" above means: the declaration
  has a proof term with no `sorry` in its own body as read, and the baseline's own gates
  (`#assert_axioms ... [propext, Classical.choice, Quot.sound]` at `Preparation.lean:105-109`) claim the three
  standard axioms. R-62 warns that three theorems "look proved but inherit" a `sorry`; I did not re-audit the
  closure of each theorem I list.
* The `agm` entry in the bibliography of `docs/security.tex` cites "Katz, Krenn, Thaler, Zaveri. On the Source
  of Statistical Parameters ..." for the algebraic group model. I could not verify that this paper exists, and
  it is not the AGM paper I know (Fuchsbauer, Kiltz, Loss, CRYPTO 2018, ePrint 2017/620). Treat it as a suspect
  citation; the baseline already found two invented or wrong citations in the same file (`PROOF-PLAN.md`,
  bibliography corrections).

---

## 3. Every vacuity finding and review lesson that bears on writing non-vacuous security statements

This is the most important section. Each entry gives: the statement that was vacuous or false, how it was
noticed, and the rule that would have prevented it. The entries come from `docs/VACUITY.md`, `docs/REVIEW.md`
(R-numbers), `docs/design.md` (D-P numbers) and `Midfall/Instances/StatementsRepair.lean`. Entries marked
**[mine]** are defects I found while reading for this report; the baseline documents do not record them.
Entries about the lowering track are kept when the failure pattern transfers to a security statement.

The baseline's own count, for scale: by R-63 it had recorded "the eighth false-as-written finding"
(`docs/REVIEW.md:2212`), and R-69 calls `identityCorrespondence_of_bridge` "the fifth headline hypothesis the
project has had to refute rather than prove" (`docs/REVIEW.md:2674-2675`). All of them had passed the build and
every mechanical gate.

### 3.A Statements that were FALSE as written

**A1. `verifyMsgs_iff_specOld`: the abstract verifier did not take a parameter the executable verifier reads.**
* Statement (pinned as a named proposition, `Midfall/Instances/StatementsRepair.lean:254-262`):
  ```lean
  def verifyMsgs_iff_specOld : Prop :=
    ∃ (S : Hash → Features → ParamsVerifierKZG (Exp 17) (Exp 17) →
          VerifyingKey (Fr 17) (Exp 17) → Array (Fr 17) →
          List (Msg (Fr 17) (Exp 17)) → Prop),
      ∀ (E : VerifierEnv 17 (Exp 17) (Exp 17) (Exp 17)) (H : Hash) (F : Features)
          (params : ParamsVerifierKZG (Exp 17) (Exp 17)) (vk : VerifyingKey (Fr 17) (Exp 17))
          (inst : Array (Fr 17)) (ms : List (Msg (Fr 17) (Exp 17))),
        vk.WellFormed F →
          ((verifyMsgs (Gₜ := Exp 17) E H F params vk inst ms).isOk = true ↔ S H F params vk inst ms)
  ```
  Refutation (`:284-293`): `theorem repair2_old_refuted : ¬ verifyMsgs_iff_specOld`. Mechanism (docstring
  `:279-283`): "no E-independent predicate can agree with verifyMsgs for every environment, because the same
  message stream at the same key is accepted under the fixture codec and rejected under the degenerate one."
* How noticed: a plan review (P-SE finding 2), then nobody reported it for 26 rounds; R-62
  (`docs/REVIEW.md:2178-2179`): "the SHA-256 freeze on `Statements.lean` currently protects a statement known
  to be false, hidden behind its own `sorry`."
* Rule: **the abstract verifier must be a function of every parameter the executable verifier reads** (codec,
  field constants, `delta`, feature switches, hash). For W: the abstract verifier of `Reference.verify` takes
  the whole `VerifierEnv` (or the theorem fixes the fields it ignores by a hypothesis). Check by listing the
  arguments of `verify` and of the spec side by side.

**A2. `verifyNative_iff_msgsOld`: false for a codec whose encoder loses the point.**
* Statement (`StatementsRepair.lean:195-200`): `verifyNative ... E F params vk inst pi = .ok () ↔ ∃ ms,
  decodeRust ... = some ms ∧ verifyMsgs ... = .ok ()`, with no hypothesis on `E.g1`. Refutations:
  `repair1_old_false_at_degEnv` (`:222`), `repair1_old_universal_refuted` (`:238`). The repair added
  `hc : E.g1.compressedRoundtrip`; `repair1_law_is_not_free` (`:387`) shows the model codec the KATs ran on
  FAILS the new law, so "the amended statement has no executable instance at n2Env, only at canonEnv".
* Rule: **every abstract structure with free function fields (codecs, encoders) needs its laws as
  hypotheses, and a witness that satisfies the laws at a non-degenerate instance** (the witness codec has the
  real width: `repair1_witness_has_the_right_width`). W already carries `G1CodecLaws` in `Setting.Faithful`.

**A3. The degenerate-codec trap (R-27, `docs/REVIEW.md:684-689`).** "A degenerate `G1Codec` for an abstract
group (every read returns `none`, every absorb the empty input) *is* writable and *does* compile, so
`verifyNative_iff_msgs` would elaborate while the verifier rejects every proof."
* Rule: this is exactly why the user asked for verifier-side completeness. **A soundness theorem over an
  abstract environment must be paired with an acceptance witness in that same environment class.**

**A4. `decodeAcc_injective` (R-25, `docs/REVIEW.md:564-604`).** False for the contract's decoder: "when the
identity flag word is 1, the coordinate words are **neither decoded nor range-checked**". "This is
malleability of the public input, not a soundness break in the proof system."
* Rule: **the accumulator relation must be stated on the decoded group elements, not on the instance words**,
  or on words modulo an explicit normalisation. Do not claim that the public-input encoding is injective.

**A5. `KzgPartitionBridge` false at `x = 0` (`docs/VACUITY.md:262-268`).** "`kzgPartitionBridge_false_at_x0`
proves at `x = 0` the Halo2 partition has 1 point set while the generator's has 2."
* Rule: **any statement about the multi-open point sets needs `x ≠ 0` and the distinctness of the rotated
  points `x·ω^rot`** (which needs ω of exact order n and rotations distinct mod n). In a security proof these
  are bad-challenge events with a counted mass, never silent assumptions.

**A6. `identityCorrespondence_of_bridge` (R-69, `docs/REVIEW.md:2674-2686`).** "The conclusion ... has a VALUE
conjunct ... about the SECOND projection of 'exprs', and NO hypothesis mentions it."
* Rule: **every object in the conclusion must be constrained by some hypothesis.** A mechanical check: list
  the free variables and projections of the conclusion, and find each in a hypothesis.

**A7. Ten `*_spec` theorems false because `Surface.blk` was a free field (R-62, `docs/REVIEW.md:2149-2156`).**
"a Surface with `blk .finalPairing := return(0, 0)` satisfies every hypothesis and refutes the conclusion ...
it was introduced by the statements being correct-looking."
* Rule: **no free function-valued field in a structure a theorem quantifies over, unless a hypothesis pins it
  to the real object.** For the new spec: the "circuit predicate" linking a circuit to a VK (the user's answer
  "Predicate, no keygen port") must pin every field of the VK the verifier reads; otherwise the KS theorem is
  about a circuit unrelated to the key.

**A8. `Eip2537.Holds` provably unsatisfiable (R-63, `docs/REVIEW.md:2212-2236`).** "`g1Decodes` quantifies over
every `b : Bytes` such that `g1Of? b` succeeds, and demands `c.toEip Q = b` ... Infinitely many distinct
strings required to be the encoding of one element". "**Every theorem taking `Holds` as a binder is currently
vacuous.** `finalPairing_spec` could be proved today and the proof would be real - of an implication no object
can ever satisfy."
* Rule: **every hypothesis structure gets an inhabitant at the intended instance before any theorem consumes
  it**, checked by Lean, not by prose. The gap wording was wrong "for many rounds" because the missing witness
  was blamed on the missing curve model.

**A9. The first draft of `dualMsm_scale_check`** (`Midfall/Halo2/Spec/Lemmas.lean`): without `hc : c ≠ 0` it
"was simply false"; the file keeps `example`s over `ZMod 17` showing `hc` is necessary.
* Rule: **each side condition ships with a counterexample showing it is needed** (the falsifiability half of
  D-P23).

**A10. The x3 row of the error budget was too small (R-23, R-51 F5, D-P21).** `docs/REVIEW.md:535-541`: "For
`x3`, which IS truncated ... the true per-value mass is `3*ceil(r/2^128)/2^256 ~ 1.5/2^128`, so `s/2^128` is
**short by a factor of about 1.5** - i.e. not an upper bound." D-P21 (`docs/design.md:841-852`): "wrong in
different directions for different rounds ... **`s/2^128` is too small there - unsound.**" Adopted in round 51,
still not implemented in round 68 (R-61 item 2), executed later by P-CHALMASS; the exact factor is
`1.3585351690`, and the gap is exhibited both ways (`chalMassUniform_lt_x3_mass`,
`uniform_admits_new_refuses`).
* Rule: **an error term that is too small makes the theorem false; "pessimistic" and "unsound" are different
  directions and must be checked per round.** State the challenge distribution exactly (digest mod r, then
  truncation where the code truncates) and derive the mass from it.

**A11. The x3 bad set was too small (R-23, `docs/REVIEW.md:542-547`).** "x3 must avoid both the n-th roots of
unity (n points) and every distinct opening point (the denominator factors at kzg/mod.rs:478). With
all-singleton point sets the plan gives `n` and the truth is `n + numPointSets`."
* Rule: **derive each bad set from the code path (every inversion, every division, every degenerate
  Lagrange basis), not from the paper protocol.**

**A12. `srsBound` possibly too small (R-23, `docs/REVIEW.md:548-552`).** "if the proof needs
`N >= n*(cs_degree+1)` then for d=3, n=16 the plan's bound is 32 while 64 is needed, and S1's
`hN : idx.srsBound <= N` would not guarantee enough SRS."
* Rule: **the SRS-size hypothesis of the KS theorem must come out of the proof (the degree of every committed
  polynomial the extractor reads), not out of the prover's code.**

**A13. `ksErr` is not an upper bound for other primes (R-61 item 3, `docs/REVIEW.md:2115-2117`).** "The budget
hard-codes `ceil(2^256/r) = 3` and 16-byte truncation while everything is generic over `p`, and **nothing
states `p = r`** - so for other primes `ksErr` is not an upper bound and S1 would be false as stated."
* Rule: **a theorem with field-specific constants is stated at that field** (W's `Setting` already fixes `r`;
  the Reference functions are generic in `p`, so the security layer must instantiate `p := r` or parameterise
  the mass by `⌈2^256/p⌉`).

**A14. R-22: the x1 and x4 rows are not provable under truncation (`docs/REVIEW.md:481-531`).** Quoted in
section 2.5. The statement was not shown false; the proof idea (root counting) does not apply.
* Rule: **do not write a degree-based round error for a batching whose coefficients are not polynomial in the
  challenge.** Options kept by the baseline: untruncated profile only (D-P22), or a "named, parameterised
  assumption" with its own non-vacuity checks (D-P29: "`B = r` satisfies it; `c = (1,-1)` refutes any `B`
  below about 2^126"). I could not verify that last numerical claim.

**A15. [mine] `CircuitIndex.usable` is off by one against the Rust.**
`Midfall/Halo2/Spec/Relation.lean:54-57`: `| .ok bf => (List.range (idx.n - bf)).toArray`, documented as
"Rows the identities are checked on: `0 .. n - blinding_factors`". The Rust has
`usable_rows: 0..domain.n as usize - (cs.blinding_factors() + 1)` (`proofs/src/plonk/keygen.rs:262`, `:317`),
and `l_last[n - cs.blinding_factors() - 1] = F::ONE` (`keygen.rs:387`); the LogUp identity is gated by
`active_rows = F::ONE - (l_last + l_blind)` (`proofs/src/plonk/logup.rs:415`). So the baseline's `usable`
contains the `l_last` row, on which neither the permutation nor the lookup recurrence constrains anything.
Consequence: `lookupsContained` demands containment on a row the verifier does not check, so a knowledge
soundness theorem against `Rel` would be false. The KAT (`relKats_ok`) did not catch it, because it pinned the
Lean definition against itself. Confirmed in B's own checkout as well: `B/proofs/src/plonk/keygen.rs:262` and
`:317` have the same `usable_rows`, `B/proofs/src/plonk/logup.rs:415` the same `active_rows`, and the Lean
port `ConstraintSystem.blindingFactors` (`Midfall/Halo2/Exec/Circuit.lean:1620-1633`) returns the Rust value
unchanged, so the `+ 1` is missing in `usable` and nowhere compensated.
* Rule: **the relation must be derived from the verifier's identities (which rows each identity is active
  on), with a cited line for each row set.** Three different row sets occur: all `n` rows (gates, trash),
  active rows `0 .. n-bf-2` (permutation and LogUp recurrences), boundary rows (`l_0`, `l_last`).

**A16. [mine] `lookupsContained` ignores the lookup selector.**
`Relation.lean:149-151` quantifies over every usable row and every input tuple. The Rust LogUp argument has a
selector that gates the input side only (`logup.rs:396-397`: "`(Z(ωx) - Z(x) - selector·h(x))·(t(x) + β) +
m(x) = 0` where the selector gates only the input side (`h`)"; `:473`). The baseline's own port has the field
(`Midfall/Halo2/Exec/Circuit.lean:948`: `selector : Expression F`) and `Satisfies` never mentions it. For any
lookup with a real selector the relation is too strong, so KS against it is false. And the selector is an
arbitrary expression: what the argument enforces is a selector-WEIGHTED sum
`Σ_i s(i)·[f_i = v] = Σ_j m(j)·[t_j = v]` in the field, which gives containment only if `s(i) ∈ {0,1}` on
active rows and the counts stay below the characteristic.
* Rule: **read the argument's identity before writing the relation; a field the verifier multiplies by must
  appear in the relation.** The new relation needs either a hypothesis in the circuit predicate ("the lookup
  selector is 0 or 1 on active rows") or the weighted form.

**A17. [mine] The theta, beta and gamma counts look too small by a factor of about the number of rows.**
`Degrees.lean:305-344`: `degTheta = Σ_L (numParallel+1)*(lookupWidth-1)`, `degBeta = perm.columns.size +
Σ_L (numParallel+1)`, `degGamma = perm.columns.size`. The docstrings derive them as the degree in the
challenge of ONE identity at one evaluation point ("each of the two products is linear in `γ` per column").
The bad event of the permutation round is that the product over ALL active rows and columns of
`(a + β·id + γ)/(a + β·σ + γ)` equals 1 for a witness that violates a copy constraint, a polynomial identity
of degree about `n·columns` in the challenge; the theta compression needs a union over table rows
(`n·(width-1)`); the LogUp β identity after clearing denominators has degree about `n·(inputs+1)`. The
baseline's own docstring concedes the count "needs the paper proof" (`Degrees.lean:300-304`) and
`docs/security.tex:121-128` leaves the step open, so nothing in the baseline contradicts this; but the
numbers in `roundErr` for these three rounds should be treated as wrong until re-derived. I did not find a
baseline review that flags this. This is my analysis, not a checked proof.
* Rule: **a round error is the mass of the set of challenges for which the round's claim transfers wrongly,
  computed on the claim over the whole domain, not the degree of the verifier's expression in the challenge.**
  Write the paper lemma for each round before fixing the count in Lean.

### 3.B Statements that were VACUOUS (true for the wrong reason)

**B1. `CommittedInstanceZero (idx) : Prop := True`** (`Relation.lean:137`; R-61 item 3,
`docs/REVIEW.md:2111-2112`): "takes only `idx`, so it cannot say the committed column is zero."
* Rule (D-P23, `docs/design.md:780-781`): "**A `True` or trivially-discharged field.** ... the same applies to
  any field whose proof does not depend on its subject." A predicate must mention its subject (`inst`, `w`).
  If the fact cannot be stated yet, defer it with a named blocker.

**B2. `Spec.accepts` defined through the executable verifier would make the refinement a tautology**
(`Midfall/Halo2/Spec/Piop.lean:23-51`; `StatementsRepair.lean:295-300`: "defining the spec through Exec is what
Spec/Piop.lean:22-30 forbids, because it would make the refinement a tautology").
* Rule: **the abstract verifier is declarative (polynomial objects, challenge derivation as an equation for an
  arbitrary hash); the refinement theorem must be falsifiable by perturbing either side.**

**B3. R-51 F1: a `∀` over an empty set of runs** (`docs/REVIEW.md:1753`): "`end_to_end_noAcc`'s right-hand side
holds **vacuously** when no contract run exists". "the vacuity would have survived a Lean check, and only a
reader asking 'can the right-hand side be true for the wrong reason?' would catch it" (`:1762-1764`).
* Rule: **when a conclusion quantifies universally over runs, transcripts or openings, add the existence
  conjunct or prove totality.** For KS: the game's success event must not be satisfiable by an adversary whose
  output fails to parse; define the verdict as a total Boolean function of bytes.

**B4. R-72: the non-vacuity gate was itself vacuous** (`docs/REVIEW.md:2984-3045`). "`SoundSide` (:223) and
`CompleteSide` (:232) are both of the shape `∀ ms instW, decodeCalldata … cd = some (ms, instW) → …` — so they
go **true** exactly when nothing decodes." Reproducers: `sel_nondecode`, `gate_weak`, `no_accept_at_gate_cd`,
`headline_of_no_runs` ("the frozen headline is satisfiable with **zero runs**").
* Rule: **a satisfiability witness must reach the antecedent of every implication in the hypothesis set.** For
  the security spec: the non-vacuity witness for a soundness or completeness statement must be an ACCEPTED
  proof (or an explicit accepted transcript), not merely a well-typed input.

**B5. R-60 S1: a hypothesis bundle individually inhabited and jointly empty** (`docs/REVIEW.md:1992-2005`).
"gate 6 checks `RunContractIR` alone and never the conjunction with `irCheck`. A hypothesis bundle can be
individually inhabited and jointly empty."
* Rule: **one joint witness for the whole hypothesis set of each headline theorem**, as a single Lean term.
  For KS: one term exhibiting (well-formed circuit, VK linked to it by the predicate, setting, SRS of the
  required size) simultaneously.

**B6. `end_to_end_acc_complete` VACUOUS** (`docs/VACUITY.md:46`, `:381-399`): its hypothesis
`hc : LoweringCorrect S product` "is refuted for every instance by `LegacyVacuity.not_LoweringCorrect`".
* Rule: **scan each theorem's hypotheses for a proved negation** (the baseline's `#leaf_status` does this),
  and treat a hit as an error, not a report.

**B7. A hypothesis with no inhabitant is invisible to that scan** (`docs/VACUITY.md:48-50`): "the register only
looks for a *proved negation of a hypothesis*. A hypothesis with no inhabitant at all is invisible to that
scan. That is the central gap this report records." And `:457-463`: "The claim '0 REFUTED / 1 VACUOUS' is
factually true and is not a non-vacuity certificate ... add a **hypothesis-inhabitation gate** ... (joint
witness or named gap)".
* Rule: **the register needs three states per hypothesis set: inhabited (with the term), refuted, unknown;
  "unknown" must be visible in the status of the theorem.**

**B8. `lowering_correct` at the only real fixture: VACUOUS** (`docs/VACUITY.md:30-41`): the headline was
"non-vacuous in the generic sense, but still vacuous at F1"; `exists_validV3` holds only "at a synthetic
render".
* Rule: **say at which instance a witness lives; a synthetic witness does not certify the deployed instance.**
  For the security spec: a witness over `ZMod 17` and an exponent pairing shows consistency of the hypotheses,
  not that BLS12-381 at `k = 19` satisfies them (for example `nBelowField`, two-adicity, `srsBound ≤ N`).

**B9. Row preconditions never inhabited** (`docs/VACUITY.md:132-134`): "no row has a proved *empty*
`StageInv`, and no row has a proved *inhabited* `StageInv` at a real render either. The W12 family currently
establishes non-triviality and falsifiability, not non-vacuity."
* Rule: **"the predicate is not `True`" and "the predicate can fail" do not show that it can hold.** Three
  separate obligations: satisfiable, falsifiable, and satisfiable together with the other hypotheses.

**B10. An invariant that is empty on a whole class** (`docs/VACUITY.md:134-136`): "`stageInv_false_of_acc` ...
proves `StageInv` is empty at every checkpoint after `.start` for accumulator renders, so the four
accumulator-eligible base rows are **VACUOUS on that class**".
* Rule: **exhibit a witness on each branch of every case split the theorem is meant to cover** (with and
  without accumulator; with and without lookups; with and without trashcans; one and several permutation
  chunks; single-phase and multi-phase if the general statement is kept).

**B11. A hypothesis that becomes empty once another theorem lands** (`qvm_validated_noBoundsFault`; from my
earlier reading of `docs/VACUITY.md` section 6, not re-quoted here): the hypothesis "a fault `f` occurs" is
uninhabited once totality is proved.
* Rule: **re-run the inhabitation check after every new theorem**; a statement "if the verifier faults then
  ..." is vacuous as soon as the verifier is shown not to fault.

**B12. R-58: ten statement defects, six demonstrated in Lean** (`docs/REVIEW.md:1952-1968`). The ones that
transfer:
  * F1 "`points_subgroup_checked`'s conclusion holds **unconditionally** - the witness call is not tied to the
    run". Rule: an existential in a conclusion must be tied to the objects of the hypotheses.
  * F2 "`PlanView.hasAccumulator` is a free Bool, so **11 of 13 `PartialSpecs` fields discharge on a one-Bool
    lie**". Rule: "Every copy without a pin is a vacuity." (`:1968`). For the security spec: the number of
    instances, the accumulator switch, the feature flags, `n`, `k`, `csDegree`, the number of permutation
    chunks must each be derived from one source or pinned by an equation in the hypotheses.
  * F4/F5/F9 decorative fields (free `Prop`, derivable field, binder used only in its own hypothesis). Rule:
    each hypothesis must be used by the proof; delete or defer the others.
  * F7 "`accFixedBases_producer` **cannot fail** for any table lacking a `-G` row - including the empty table".
    Rule: universally quantified statements over a table need the table non-empty or the row present.
  * F8 "a Surface with `irCheck := fun _ => false` satisfies `ir_refines` trivially". Rule: a Boolean checker
    in a hypothesis needs a witness where it returns `true`.
  * F10 "`verifier_sound`/`only_two_outcomes` carry no `EnvAgrees`, so they quantify over Surfaces where
    contract and Lean work in **different fields**". Rule: both sides of a comparison must be pinned to the
    same field and group.

**B13. R-60 S3-S5: pins that do not pin** (`docs/REVIEW.md:2024-2028`). "`encG2_eip` is satisfied by a
**constant** function ...; `render_eq_print`, as restated, is satisfied by `rfl` because the fixture *defines*
`astOfMain` from `lower` - the original defect in different clothing".
* Rule: **a repair must be attacked again**; D-P23 standing practice 3 (`docs/design.md:789-790`): "Repeat after
  each repair round, because a repair can introduce a new vacuity - it has happened here."

**B14. R-32: a KAT conjunct that was vacuously true** (`docs/REVIEW.md:867-870`): "the case I picked was
rejected by the shape check for an unrelated reason - so each conjunct is now evaluated on its own".
* Rule: **evaluate each conjunct of a test separately, and check that a rejection happens for the intended
  reason** (which check failed), not just that it happens.

**B15. R-48: a degenerate fixture makes comparisons vacuous** (`docs/REVIEW.md:1597-1601`): every PCS memory
base 0, so three commitments were "the **same pointer**" and any gate comparing points "is satisfied
trivially".
* Rule: **assert that the fixture is non-degenerate (pairwise distinct points, non-identity commitments,
  non-zero evaluations) before relying on it.** R-33's exponent-model fixture does this: "Both channels are
  non-identity points and the right channel is a 7-term sum that genuinely cancels" (`docs/REVIEW.md:899-901`).

**B16. R-30: bugs invisible on the supported profile** (`docs/REVIEW.md:779-783`): "**both bugs were
undetectable by any test on the supported profile.** A KAT built on the smallest well-formed input cannot
distinguish 'one' from 'all'. Where the Rust has a loop over a dimension that our supported configuration
collapses to one - phases, proofs, chunks, columns - a test needs that dimension to have size at least two".
* Rule: **witnesses and tests use size at least two in every loop dimension** (two phases, two proofs, two
  permutation chunks, two lookups, two inputs per lookup, two trashcans, two point sets, two instance
  columns). This matters doubly here because the user chose the general multi-phase statement.

**B17. `repair2_side_condition_satisfiable` and the "load-bearing" question** (`StatementsRepair.lean:371-379`):
`vk.WellFormed F` is satisfiable, but "What this package could NOT establish ... is that it is LOAD-BEARING:
`verifyMsgs` does not consume it ... there is no way to show the equivalence fails for an ill-formed key."
* Rule: **for each hypothesis, either a counterexample without it or a recorded reason why it is kept.**

### 3.C Hidden hypotheses (true facts the statements silently needed)

**C1. R-2, three manifestations of "the challenge misses a finite bad set"** (`docs/REVIEW.md:71-84`,
`:300-319`): (1) `l_i_range` "silently returns **all zeros** at a domain point"; (2) `multi_prepare`:
"`den.invert().unwrap()` **aborts the process** if x3 coincides with a point of a point set"; (3)
`logup.rs:460`: "`product * f.invert().unwrap()` **aborts the process** when any `f_j(x) + beta = 0`". "a
malicious prover can aim at it, and on the native path that is a process abort rather than a rejection."
* Rule: **each is a bad-challenge event in the soundness budget AND a failure case of verifier-side
  completeness.** In W these already have names: A1 `LookupZeroDenominator`, A2 `EvalChallengeInDomain`
  (`W/formal/Midfall/Spec/Setting.lean:126-135`). A2 is the dangerous one for soundness: W documents that in
  A2 "the Rust verifier accepts the proof, and its evaluation challenge satisfies `x ^ n = 1`"
  (`Setting.lean:131`), so `x ^ n = 1` must be charged to the x round (the `+ n` in the baseline's
  `degX = csDegree * n + n`).

**C2. R-3 and R-47: field constants nobody checks** (`docs/REVIEW.md:88-95`, `:367`, `:1556-1591`).
"`rootOfUnity` must be a primitive `2^S`-th root and `zeta` must have order 3 ... Neither is verified anywhere
in the Rust"; `delta` is a fourth unchecked constant; "`grep -rn orderOf Midfall/` returns nothing"; the
Lagrange lemma, "the permutation grand-product telescoping and the logUp rational identity (M9/S2) all
quantify over the domain and all need omega to be a primitive n-th root." `docs/security.tex:287` adds that
with a wrong `delta` the column cosets "coincide identically and the β,γ degree argument collapses".
* Rule: **the PIOP lemmas take a named structure with exact orders** (`orderExactly`, not "`ω^n = 1`"), and
  the permutation lemma takes the disjointness of the cosets `δ^j·H`. The baseline wrote
  `FieldConsts.IsWellFormed` (`Midfall/Assumptions/TwoAdicity.lean:226-229`: `root_order`, `zeta_order`,
  `numBits_gt_s`); W has it and PROVES it for the real field
  (`W/formal/Midfall/Spec/Assumptions/TwoAdicity.lean:416`: `theorem frFc_isWellFormed : frFc.IsWellFormed`).
  The `delta` clause (order and coset disjointness) is not in `IsWellFormed`; W's `Setting.Faithful.constants :
  RustConstants S.E` pins `F::DELTA` as a value (`Setting.lean:102-104`), so the coset property has to be
  derived from that value in the security layer.

**C3. `x ≠ 0` and rotation distinctness** (A5 above) and **`n ≤ p`, `3 ≤ csDegree`, lookup rectangularity,
sigma count** (`CircuitIndex.WellFormed`, section 5).

**C4. [mine] LogUp needs the characteristic to exceed the multiplicity counts** (multiplicities are field
elements). The baseline never states it; `WellFormed.nBelowField : idx.n ≤ p` is the nearest clause and is
not justified as sufficient (the count of inputs equal to one table value can reach `inputs·n`).
* Rule: derive the bound from the LogUp lemma's proof.

**C5. R-10 and R-26: the Rust and the contract check different accumulator predicates**
(`docs/REVIEW.md:172-205`, `:606-647`). "In accumulator mode the contract and the Rust verify different
predicates. Each is individually sound ... but they are not the same single root ... Pick any Y ≠ 1 and set
X := Y^{−r}: the Rust accepts and, since α ≠ r, the contract rejects." R-26 adds truncation in the Rust
accumulator path, the collapsed-shape assumption of the decoder, opposite negation conventions, subgroup
checks only on the contract side, and non-canonical words not representable in `ZMod p`.
* Rule: **accumulator soundness is stated for one implementation at a time, naming its batching scalar, its
  hash and its encoding.** For W the object is `Reference.accumulatorOk` (Rust's separate
  `Accumulator::check`, per `W/formal/Midfall/Reference/Accepts.lean:67-68`), so the IVC theorem is about two
  separate pairing checks; the batched variant is the contract's and belongs to the lowering statement
  (event A3, `AccPairingCancels`).

**C6. R-13: two reachable panics before a proof byte is read** (`docs/REVIEW.md:268`: `logup.rs:237` division
by a zero input degree; zero chunk count), and the `i32::MAX` fault in `blinding_factors`. If
`blindingFactors` faults, `usable = #[]` and (`Relation.lean:48-52`) "That makes `Satisfies` degenerate to True
on such a system".
* Rule: **a relation defined through a partial function must not default to the empty constraint set; the
  well-formedness hypothesis must exclude the fault, and a theorem should show the relation is not trivially
  true** (for example: there is an instance with no witness).

**C7. R-15 and R-16: silent truncation by lazy zips and ordering traps** (`docs/REVIEW.md:333`, `:345`):
identities silently dropped when two vectors have different lengths; the first trash constraint carries the
highest power of the challenge.
* Rule: **the abstract verifier states the lengths as equalities (in the circuit predicate) and the proof of
  refinement must show no identity is dropped.** A length mismatch that drops a constraint is a soundness bug
  hidden in a well-typed program.

### 3.D Process lessons (how false statements survived)

**D1. D-P23, the standing non-vacuity obligation** (`docs/design.md:761-771`), to be reused verbatim: "For
every theorem, and for every field of a structure that a theorem consumes, a package must provide **both**:
1. **A satisfiability witness** - a concrete object meeting the hypotheses. If no witness exists in the tree,
the statement is vacuous and must say so. ... 2. **A falsifiability demonstration** - a perturbation that
breaks the conclusion while keeping the hypotheses true. If no such perturbation exists, the field cannot
fail and is decorative: defer it with its blocker rather than ship it." What does NOT satisfy it
(`:775-781`): text-fragment gates ("A gate over fragments is not a gate over meaning"), prose claims, `True`
fields. Standing practice 2 (`:786-788`): "run a **statement-only adversarial review** - read-only, hunting
vacuity, wrong-direction, wrong-reason, arity drift, decorative fields, and duplicated-fact-without-a-pin."

**D2. Gates that cannot fail** (R-60, `docs/REVIEW.md:2007-2022`, `:2048`): the duplicate-fact gate was
"beatable six ways"; "The fingerprint gate accepts `render_eq_print : True := trivial -- <real text here>`";
"**A gate that cannot fail is worse than no gate**". R-41 (`docs/REVIEW.md:1304`) showed the KAT gate able to
fail with four red controls.
* Rule: every check ships with a perturbation that turns it red.

**D3. The falsification-deletion gap** (D-P27 corollary, `docs/design.md:1064-1066`): "Deleting the codec law
from the repaired statement left the build and all three structural gates green, so the frozen normative
file had no semantic coverage at all."
* Rule: the witnesses and refutations are imported by the default build target and named in a gate; removing
  one must fail the build.

**D4. A freeze must not protect a false statement** (D-P27, `docs/design.md:1025-1026`, `:1064-1065`): "a hash
freeze protects against silent drift. It is not a licence to leave a known falsehood frozen." "A hash proves
the file *is the file*, never that the file is *correct*."

**D5. Statement drift** (R-69, `docs/REVIEW.md:2688-2694`): "`qvm_validated_noBoundsFault` had drifted weaker
than its own sketch ... the narrowing was asymmetric and silent".
* Rule: each compiled statement is compared with the spec text after every edit; never weaken silently
  (`docs/PLAN.md:599`: "stop and report a counterexample. Never weaken the statement silently.").

**D6. Counting proved theorems** (R-62, `docs/REVIEW.md:2141-2147`): "73 fully proved, 58 end in `sorry`, and 3
look proved but inherit one ... `#print axioms` per theorem, not declaration counting, is the metric."

**D7. Inventories by name** (R-61, `docs/REVIEW.md:2098-2099`): "the Phase-1 inventory searched by name
(`fiatShamir_soundness`) and concluded no Fiat-Shamir theorem exists. **A name-based absence check is not an
inventory.**" Also `docs/PLAN.md:606`: "**Verify existence with #check, not grep.**" And R-66
(`docs/REVIEW.md:2358`): "the package brief's key lemma was false as written".

**D8. Decisions recorded and not executed** (R-61 item 2, `docs/REVIEW.md:2107-2108`; D-P21,
`docs/design.md:880-881`): "A decision annotated as done is not a decision done."

**D9. Unreviewed author-written code held both late bugs** (R-31, `docs/REVIEW.md:806-823`): "**No agent was
ever tasked with attacking a module.**" "*a sign-off is void if the reviewer is the author of the change*".

**D10. Acceptance at a real SRS is not computable** (D-P45, `docs/design.md:1776-1787`): "at any render whose
SRS is a real setup, `verifyMsgs … = .ok ()` reduces through bilinearity and non-degeneracy to a G1 equation
`P₁ + s·P₂ = 0` between computed points, `s` the setup secret. Proving it means computing with `s`, which
KZG's binding assumption says no one can do ... They do NOT certify that some calldata is accepted at the
deployment".
* Rule for verifier-side completeness: **state it algebraically** (for all transcripts whose messages are
  commitments to polynomials satisfying the identities and whose openings are the true quotients, and whose
  challenges avoid the listed bad sets, `verify = .ok ()`), with the SRS trapdoor universally quantified.
  Do not state it as "this byte string is accepted at the production SRS".

**D11. Instances that are fine for consistency and useless for hardness** (R-33, `docs/REVIEW.md:903-907`): the
exponent model shows "the `AdmissiblePairing` hypotheses are *satisfiable* ... It is a model of exponent
arithmetic, NOT of BLS12-381: every element is its own discrete log, so it can say nothing about DL hardness,
binding". D-P62 replaced the pairing axioms by the constructed pairing `e(P, k) = k • P` on
`(G₁z, G2fold, G₁z)` (`docs/design.md:2212-2214`); D-P63 uses a test SRS with exported trapdoor and states: "no
soundness of the proof system is claimed for this SRS" (`:2243-2244`). W's `Setting.lean:40-43` says the same
of its witness: "a pairing defined from discrete logarithms, not the one that the precompile computes".
* Rule: **a security theorem conditional on a hardness game must never be "discharged" at such an instance,
  and the witness for its hypotheses must not include "the adversary's advantage is small".** Keep hardness as
  an explicit term in the bound (the advantage of a constructed reduction), which needs no instance.

**D12. A parse trap in Lean** (`StatementsRepair.lean:25-29`, `:264-269`): "in a binder body, `h -> a <-> b`
parses as `(h -> a) <-> b`, not `h -> (a <-> b)`, and the pretty-printer does not show the difference."
* Rule: parenthesise every `↔` under a `→` in a statement; a statement review reads the elaborated term
  (`#print`), not only the source.

### 3.E Checklist distilled from the above (for the reviewers of the new spec)

For each security statement:
1. One joint Lean witness for all hypotheses, at size at least two in every dimension, non-degenerate
   (B4, B5, B15, B16), and on each branch of each case split (B10).
2. One perturbation per hypothesis that breaks the conclusion (A9, B17), or the hypothesis is removed.
3. The conclusion mentions only objects pinned by hypotheses (A6, A7, B12 F1/F2/F10).
4. No `True`, no free `Prop` or function field, no default on fault (B1, A7, C6).
5. The abstract side takes every parameter of the executable side (A1) and is not defined through it (B2).
6. Each bad-challenge set is derived from the code path and from the paper lemma, with the row set and the
   degree justified (A10, A11, A15, A16, A17, C1).
7. Field-specific constants are stated at the field (A13); truncation is either out of the statement or an
   explicit named assumption (A14).
8. The error bound is checked in both directions on a small instance: an exhibited case that a smaller bound
   would wrongly admit (A10), and where possible an explicit attack reaching a stated fraction of the bound.
9. Hardness appears as an advantage term, not as a hypothesis discharged at a toy instance (D11).
10. `#print axioms` on every headline theorem and on every library theorem it uses (D6, D7); existence of
    library lemmas checked by `#check` at the pinned revision.
11. A second reviewer who did not write the statement attacks it; repeat after each repair (B13, D9).
12. Every `↔` under `→` parenthesised; the elaborated statement is what is reviewed (D12).

REVIEW entries I did not read in detail (headings only): R-34 to R-40, R-42 to R-46, R-49, R-50, R-52 to
R-57, R-65, R-67, R-68, R-70, R-71. They are about the lowering and the tooling. If one of them holds a
further vacuity pattern, this section misses it.

---

## 4. The relation as the baseline defined it, and an assessment of each part

File: `Midfall/Halo2/Spec/Relation.lean` (274 lines). Namespace `Midfall.Halo2.Spec`, over
`variable {p : Nat} [Fact (Nat.Prime p)]`, `Fr p := ZMod p`.

### 4.1 Definitions, verbatim

```lean
structure CircuitIndex (Fr : Type) where            -- :24-29
  cs : ConstraintSystem Fr
  k : Nat
  fixed : Nat -> Nat -> Fr
  perm : PermutationAssembly cs k
  repr : Fr

def CircuitIndex.n (idx : CircuitIndex (Fr p)) : Nat := 2 ^ idx.k                       -- :37

def CircuitIndex.rowAt (idx : CircuitIndex (Fr p)) (i : Nat) (r : Rotation) : Nat :=    -- :42-43
  Int.toNat (((i : Int) + r.int).emod (idx.n : Int))

def CircuitIndex.usable (idx : CircuitIndex (Fr p)) : Array Nat :=                      -- :55-58
  match idx.cs.blindingFactors with
  | .error _ => #[]
  | .ok bf => (List.range (idx.n - bf)).toArray

structure Witness (idx : CircuitIndex (Fr p)) where                                     -- :61-62
  advice : Nat -> Nat -> Fr p

def instanceAt (idx : CircuitIndex (Fr p)) (inst : Array (Fr p)) (c r : Nat) : Fr p :=  -- :77-78
  inst.getD (c * idx.n + r) 0

def instLen (idx : CircuitIndex (Fr p)) : Nat :=                                        -- :82-83
  idx.cs.numInstanceColumns * idx.n

def evalRow (idx : CircuitIndex (Fr p)) (inst : Array (Fr p)) (w : Witness idx)         -- :98-113
    (e : Expression (Fr p)) (i : Nat) : Fr p :=
  match e with
  | .constant c => c
  | .selector s =>
      match idx.cs.selectorFlags[s.index]?.bind (fun f => f.colIdx) with
      | some c => idx.fixed c (idx.rowAt i Rotation.cur)
      | none => 0
  | .fixed q => idx.fixed q.columnIndex (idx.rowAt i q.rotation)
  | .advice q => w.advice q.columnIndex (idx.rowAt i q.rotation)
  | .instance q => instanceAt idx inst q.columnIndex (idx.rowAt i q.rotation)
  | .challenge _ => 0
  | .negated a => -evalRow idx inst w a i
  | .sum a b => evalRow idx inst w a i + evalRow idx inst w b i
  | .product a b => evalRow idx inst w a i * evalRow idx inst w b i
  | .scaled a s => evalRow idx inst w a i * s

def cell (idx : CircuitIndex (Fr p)) (inst : Array (Fr p)) (w : Witness idx)            -- :119-124
    (c : Cell) : Fr p :=
  match c.column.columnType with
  | .advice _ => w.advice c.column.index c.row
  | .fixed => idx.fixed c.column.index c.row
  | .instance => instanceAt idx inst c.column.index c.row

def rowTuple (idx : CircuitIndex (Fr p)) (inst : Array (Fr p)) (w : Witness idx)        -- :130-132
    (exprs : Array (Expression (Fr p))) (i : Nat) : Array (Fr p) :=
  exprs.map (fun e => evalRow idx inst w e i)

def CommittedInstanceZero (idx : CircuitIndex (Fr p)) : Prop := True                    -- :137

structure Satisfies (idx : CircuitIndex (Fr p)) (inst : Array (Fr p))                   -- :142-155
    (w : Witness idx) : Prop where
  committedInstanceZero : CommittedInstanceZero idx
  gatesVanish : ∀ g ∈ idx.cs.gates, ∀ p' ∈ g.polys,
    ∀ i ∈ idx.usable, evalRow idx inst w p' i = 0
  permutes : ∀ c ∈ idx.perm.cycles, ∀ a ∈ c,
    ∀ b ∈ c, cell idx inst w a = cell idx inst w b
  lookupsContained : ∀ L ∈ idx.cs.lookups,
    ∀ inp ∈ L.inputExpressions, ∀ i ∈ idx.usable, ∃ j ∈ idx.usable,
      rowTuple idx inst w inp i = rowTuple idx inst w L.tableExpressions j
  trashcansHold : ∀ T ∈ idx.cs.trashcans,
    ∀ i ∈ idx.usable,
      evalRow idx inst w T.selector i = 1 → ∀ c ∈ T.constraintExpressions,
        evalRow idx inst w c i = 0

def Rel (idx : CircuitIndex (Fr p)) : Set (Array (Fr p) × Witness idx) :=               -- :158-159
  { q | Satisfies idx q.1 q.2 }
```

The permutation data (`Midfall/Halo2/Exec/Permutation.lean:68-80`):

```lean
structure Cell where
  column : Column
  row : Nat

structure PermutationAssembly {F : Type} (cs : ConstraintSystem F) (k : Nat) where
  cycles : Array (Array Cell)
  sigmaCommitments : Array Column
```

The lookup and trash arguments it quantifies over (`Midfall/Halo2/Exec/Circuit.lean:944-952`, `:1075-1081`):

```lean
structure LogupBatchedArgument (F : Type) where
  name : String
  selector : Expression F
  inputExpressions : Array (Array (Expression F))
  tableExpressions : Array (Expression F)

structure TrashArgument (F : Type) where
  name : String
  selector : Expression F
  constraintExpressions : Array (Expression F)
```

The plan's version (`docs/PLAN.md:321-339`, copied in section 1.3) differs from the compiled one: the plan
typed the witness and the fixed columns by `Fin`, and the compiled file uses `Nat → Nat → Fr`.

### 4.2 Assessment, part by part

| Part | Correct? | Complete? | Comment |
|---|---|---|---|
| `CircuitIndex` | usable shape | no | `fixed` and `perm.cycles` are free data with no link to any verifying key: `keygenVK` was never written. `perm : PermutationAssembly cs k` is a dependent field (blocks record update, and `k` is a phantom parameter of the assembly). `repr` is imported, not computed. |
| `n`, `rowAt` | yes | yes | `rowAt` wraps modulo `n`, which matches evaluating a rotated polynomial on the domain. Needs `ω` of exact order `n` to be linked to the polynomial side (R-47). |
| `usable` | **no** | - | Off by one against the Rust (finding A15): the Rust usable rows are `0 .. n - (bf+1)`, the baseline has `0 .. n - bf`. Defaults to `#[]` on a fault, making `Satisfies` trivially true (C6). |
| `Witness` | acceptable | no | Untyped (`Nat → Nat → Fr p`): values outside the column and row range are unconstrained junk, so `Rel` is not a finite object and two witnesses that agree on the trace are different terms. No multi-phase structure. |
| `instanceAt`, `instLen` | questionable | no | Flat layout with one block of `n` per column (D-P11). `Satisfies` does not require `inst.size = instLen idx`, and `getD … 0` silently pads. D-P11 left open whether the Rust emits `[committed..., public...]`; I did not find that closed. The real verifier takes instance columns shorter than `n` and pads with zero, so a relation over a flat array of `numInstanceColumns * n` values is a different statement type from `verify`'s `inst`. |
| `evalRow` | yes for single-phase | no | `.challenge _ => 0` (multi-phase excluded). A virtual selector evaluates to 0 instead of being excluded. |
| `cell` | yes | no | Reads `c.row` with no bound; nothing says cells lie in usable rows (the Rust keygen rejects a copy outside usable rows, `keygen.rs:150`). |
| `CommittedInstanceZero` | **vacuous** | - | `:= True` (R-61). What the verifier relies on is a fact about the committed-instance commitment in the proof or key, so it belongs to the key predicate, not to the relation. |
| `gatesVanish` | sound, weaker than what is enforced | yes | The quotient identity forces the gates on all `n` rows of the domain, not only usable rows. For knowledge soundness the weaker conjunct is implied. For verifier-side completeness the "all rows" form is the one needed. |
| `permutes` | right idea | no | Stated on `cycles`, which nothing ties to the sigma commitments in the key. The natural statement is `∀ active cell c, value c = value (σ c)` for the permutation `σ` that the key's sigma polynomials encode (`σ_j(ω^i) = δ^{j'}·ω^{i'}`). |
| `lookupsContained` | **no** | no | Ignores `L.selector` (finding A16) and uses the off-by-one row set (A15). Containment as a set is the right conclusion only when the selector is 0/1 on active rows and the characteristic bound holds (C4). |
| `trashcansHold` | sound | yes | The identity `compressed - (1 - q)·trash = 0` (`proofs/src/plonk/trash.rs:82-87`) is not gated by `l_active`, so it holds on all `n` rows; restricting to usable rows and to `q = 1` is implied. For `q ∉ {0,1}` nothing is enforced, and the relation correctly says nothing. |
| `Rel` | - | - | A plain `Set (inst × witness)`. Adequate only for single-phase circuits. |

What the reviews said about it: R-61 (the `True` conjunct); the header of the file itself (an earlier
revision "read column 0 for EVERY instance query, so a circuit with two instance columns was silently misread
rather than rejected", `Relation.lean:73-75`); R-58's class "a Lean record can admit a state the Rust cannot"
applies to `fixed`, `cycles` and `Witness`. I found no review of `Satisfies` against the three arguments'
identities; findings A15, A16 and the row-set remarks above are mine.

KATs present: `relKats_ok`, `instColumns_kats_ok` (they evaluate the definitions on a small index; they do
not compare the relation with the verifier, so they cannot detect A15 or A16).

### 4.3 What a relation for the new spec must add (consequence of the user's answers)

* A challenge valuation for multi-phase circuits ("General, plus plain corollary"): `evalRow` takes
  `chal : Nat → Fr`, and the relation becomes a predicate on (instances, advice by phase, challenges) where the
  phase-`j` challenges are produced after the phase-`j` advice. The plain corollary is the case
  `cs.numChallenges = 0`, where the valuation is irrelevant (to be proved, not assumed).
* A key predicate (no keygen port): `KeyFor srs circuit vk` stating, at least, that each fixed commitment and
  each sigma commitment of `vk` is the KZG commitment under `srs` of the interpolant of the circuit's column,
  that the sigma columns encode a permutation of the permutation columns' active cells, that `vk.n`, `k`,
  `csDegree`, the domain constants and the counts agree with the circuit, and that the committed-instance
  convention holds. Every field `verify` reads from `vk` must be pinned by it (rule A7).
* Row sets derived from the identities: all rows (gates, trash), active rows (permutation, lookup),
  boundary rows.
* The lookup selector, with the 0/1 hypothesis in the key predicate or the weighted form.
* An explicit instance layout matching `Reference.verify`'s `inst` argument, with the length as a conjunct.

---

## 5. `Midfall/Halo2/Spec/Degrees.lean` (1185 lines): what it defines and proves, and what is reusable

### 5.1 Contents

Nothing probabilistic is proved in this file. It is a set of counting functions over the ported constraint
system, the shape of the error budget, a well-formedness structure, and KATs over a small index.

1. **Ported counts** (each cites the Rust line it mirrors): `csDegree`, `blindingFactors` (totalised, with a 0
   fallback), `numPermSets = divCeil perm.columns.size (csDegree - 2)`, `numPermEvalChunks`,
   `LogupBatchedArgument.{numChunksTotal, lookupWidth, numParallel}`.
2. **Challenges** (a DUPLICATE of `Security/Challenges.lean`, R-24): `Chal` (ten variants), `Chal.all`,
   `Chal.truncatedValue` (x3 only), `chalFactor`, and (`:282-283`)
   ```lean
   noncomputable def chalMass (F : Features) (c : Chal) (s : Nat) : ℝ≥0 :=
     3 * ((chalFactor F c * s : Nat) : ℝ≥0) / (2 : ℝ≥0) ^ 256
   ```
   with the arithmetic theorems `scalarOrder_prime`, `scalarOrder_bits`, `scalarOrder_bracket`
   (`2r < 2^256 < 3r`), `chal_mass_ceiling : (2 ^ 256 + scalarOrder - 1) / scalarOrder = 3`,
   `truncPreimageCount_eq`.
3. **Bad-point counts per round**: `degTheta = Σ_L (numParallel+1)*(lookupWidth-1)`,
   `degBeta = perm.columns.size + Σ_L (numParallel+1)`, `degGamma = perm.columns.size`,
   `degTrash = Σ_T (|constraints|-1)`, `numGateIdentities`,
   `numPermIdentities = if nsets = 0 then 0 else 1 + nsets + min nsets numPermEvalChunks`,
   `numLogupIdentities = Σ (numChunksTotal + 2)`, `numTrashIdentities`, `numConstraints` (the y round),
   `degX = csDegree * n + n` (the x round; the `+ n` is the domain).
4. **A shape model of the multi-open**: `ShapeCom`, `rotationClass`, `queryShapes` (`:522-579`), `shapeSets`
   (which calls the PORTED `constructIntermediateSets`), `numPointSets`, `maxSetSize`, `maxPolysPerSet`,
   `badPointsX (x) := x ^ n == 1`, `badPointsX3`, `badPointsX3Denominator`,
   `badPointsX3Count = n + denominator`, `badPointsBetaCount` (the `f_j(x) + β = 0` abort set).
5. **Two quantities flagged NOT JUSTIFIED in the file itself**: `verifierQueries = 10 + numChallenges` and
   `srsBound = nextPowerOfTwo (n * (csDegree - 1))` (R-23).
6. **The budget** (`:800-877`), verbatim:
   ```lean
   def Degrees.x3BadPoints (d : Degrees) : Nat :=
     max (d.maxSetSize * d.n) (d.n + d.badPointsX3Denominator)

   noncomputable def roundErrDegrees (F : Features) (d : Degrees) : Chal → ℝ≥0
     | .theta => chalMass F .theta d.degTheta
     | .beta => chalMass F .beta d.degBeta
     | .gamma => chalMass F .gamma d.degGamma
     | .trash => chalMass F .trash d.degTrash
     | .y => chalMass F .y d.numConstraints
     | .x => chalMass F .x d.degX
     | .x1 => chalMass F .x1 d.maxPolysPerSet
     | .x2 => chalMass F .x2 d.numPointSets
     | .x3 => chalMass F .x3 d.x3BadPoints
     | .x4 => chalMass F .x4 (d.numPointSets + 1)

   noncomputable def ksErrDegrees (F : Features) (d : Degrees) (qH : Nat) : ℝ≥0 :=
     ((qH + 1 : Nat) : ℝ≥0) * (roundErrAll F d).sum +
       (((qH + d.verifierQueries : Nat) ^ 2 : Nat) : ℝ≥0) / (2 : ℝ≥0) ^ 256
   ```
   and `theorem roundErrDegrees_wiring` (ten `rfl` conjuncts). Its docstring (`:836-842`) records why it
   exists: "the perturbation 'change the `.x3` row back to `maxSetSize * n`' left every `#eval` gate green:
   `x3Row_kats_ok` checks `Degrees.x3BadPoints`, which the row then no longer used." The docstring of
   `ksErrDegrees` says (`:869-870`): "NO PROBABILISTIC CONTENT is claimed by this definition - it is the shape
   S1 will be stated against."
7. **`CircuitIndex.WellFormed`** (`:916-929`), verbatim:
   ```lean
   structure CircuitIndex.WellFormed (idx : CircuitIndex (Fr p)) (F : Features) : Prop where
     csDegreeOk : idx.cs.degree = .ok idx.csDegree
     blindingFactorsOk : idx.cs.blindingFactors = .ok idx.blindingFactors
     chunkLenPositive : 3 ≤ idx.csDegree
     singlePhase : idx.cs.numChallenges = 0
     committedInstancesOn : F.committedInstances = true
     fewerPointSetsOff : F.outerFewerPointSets = false
     nBelowField : idx.n ≤ p
     lookupRectangular : ∀ L ∈ idx.cs.lookups, 1 ≤ L.inputExpressions.size ∧
       1 ≤ L.tableExpressions.size ∧
       ∀ inner ∈ L.inputExpressions, inner.size == L.tableExpressions.size
     sigmaCountMatches : idx.perm.sigmaCommitments.size == idx.cs.permutation.columns.size
     shapesGroup : (idx.shapeSets).toOption.isSome
     usableNonempty : idx.blindingFactors + 3 < idx.n
   ```
   The docstring gives one reason per field (`:888-915`); for example `chunkLenPositive`: "`divCeil a 0 = 0`
   would silently report zero permutation identities"; `usableNonempty`: "if that is empty the relation is
   vacuously true and extraction has nothing to say."
8. **KATs over `Fr 17`** (`katIdx`: csDegree 3, blindingFactors 9, n 16, degTheta 4, degBeta 6, degGamma 2,
   degTrash 1, numConstraints 11, degX 64, srsBound 32, numPointSets 3, maxSetSize 3, maxPolysPerSet 9,
   x3BadPoints 48): `degrees_kats_ok`, `logup_kats_ok`, `pointSet_kats_ok`, `badPointsX_kats_ok`,
   `roundErr_kats_ok`, `x3Row_kats_ok`, `chalMass_kats_ok`, `wellFormed_kats_ok`.

### 5.2 Blinding factors

The file ports `blinding_factors` (the Rust at `proofs/src/plonk/circuit.rs:2472-2512`: maximum number of
advice queries, at least 3, plus one per trashcan, plus one per LogUp chunk, plus three: the multi-open, a
margin "against off-by-one errors", and a margin for opening the linearization polynomial; the port is
`f3 + 1 + 1 + 1` at `Midfall/Halo2/Exec/Circuit.lean:1629`) as a count used for the usable rows and the
permutation's `l_last` rotation. It proves nothing about
zero-knowledge (out of scope anyway). For the security spec the only roles of `blindingFactors` are: the
active row set, rows `0` to `n - blindingFactors - 2` inclusive (see A15: the baseline got this wrong in
`Relation.lean`), the
`l_last` row `n - blindingFactors - 1`, and the minimum-rows condition (`usableNonempty`, where the comment
correctly says "`blinding_factors + 3` rows, circuit.rs:2517-2524").

### 5.3 What `WellFormed` lacks (from the reviews and from this reading)

* `p = r` (R-61 item 3): needed by the constant 3 and by the truncation factor.
* `ω` a primitive `n`-th root and `ζ` of order 3 (R-47), `δ` and the disjointness of the cosets (R-3
  extended).
* `x ≠ 0` and distinct rotated points are properties of challenges, not of the index; they belong to the bad
  sets (the file has `badPointsX`, and `VACUITY.md:262-268` shows the missing `x = 0` case).
* The characteristic bound for LogUp (C4), the 0/1 lookup selector (A16).
* Any link to a verifying key (it is a predicate on `CircuitIndex` only; `VerifyingKey.WellFormed` is a
  separate structure at `Midfall/Halo2/Exec/VerifyingKey.lean:133-211` with 16 fields about the read
  schedule, and nothing relates the two).
* `singlePhase` contradicts the user's choice of the general multi-phase statement.

### 5.4 Reusable, and not

Reusable with small changes:
* The ported counts (`csDegree`, `numPermSets`, chunk counts, `numConstraints`) and the multi-open shape
  model through the ported `constructIntermediateSets`. The idea "compute the point-set shape by running the
  ported function on shapes" avoids re-deriving it by hand.
* `chal_mass_ceiling`, `scalarOrder_bracket`, `truncPreimageCount_eq`: closed arithmetic, valid as is.
* `x3BadPoints` as "max of two derivations until the paper decides" and the `badPoints*` predicates, as a
  starting list of bad sets tied to code lines.
* `roundErrDegrees_wiring`: the technique of pinning the wiring by `rfl` so that a perturbation reddens.
* The docstring style of `WellFormed` (one cited reason per field).

Not reusable as is:
* `degTheta`, `degBeta`, `degGamma`: unjustified and, by my analysis (A17), too small.
* `srsBound`, `verifierQueries`: flagged NOT JUSTIFIED by the file.
* The x1 and x4 rows under truncation (R-22).
* `ksErr`'s shape `(qH+1)·Σ`: D-P29 notes ArkLib's per-round theorem gives a tighter `Q*max + Sum`; and the
  docstring's justification "the reduction rewinds the transcript once per adversary query" (`:867-868`) does
  not describe a straight-line extractor. Take the shape from the library theorem that is actually applied.
* The duplicate `Chal`/`chalMass` (R-24): keep one, over one codomain (`ℝ≥0∞` if the bound is fed to VCVio
  probabilities).
* Dependence on `CircuitIndex` from `Relation.lean` (to be replaced by the new circuit type).

---

## 6. `Midfall/Security/Challenges.lean` and `Midfall/Security/SRS.lean`

### 6.1 `Security/Challenges.lean` (222 lines), verbatim declarations

```lean
inductive Chal where                                                         -- :57-58
  | theta | beta | gamma | trash | y | x | x1 | x2 | x3 | x4

def Chal.truncatedValue : Chal → Bool                                        -- :71-73
  | .x3 => true
  | .theta | .beta | .gamma | .trash | .y | .x | .x1 | .x2 | .x4 => false

def truncPreimageCount : Nat := 0x73eda753299d7d483339d80809a1d806           -- :80
theorem truncPreimageCount_ceiling :                                         -- :82
    truncPreimageCount = (Midfall.Assumptions.r + 2 ^ 128 - 1) / 2 ^ 128 := by decide

def chalFactor (F : Halo2.Features) (c : Chal) : Nat :=                      -- :90
  if F.truncatedChallenges && c.truncatedValue then truncPreimageCount else 1

noncomputable def chalMass (F : Halo2.Features) (c : Chal) (s : Nat) : ENNReal :=   -- :102
  3 * ((chalFactor F c * s : Nat) : ENNReal) / (2 : ENNReal) ^ 256

noncomputable def chalMassUniform (s : Nat) : ENNReal :=                     -- :108
  (s : ENNReal) / (2 : ENNReal) ^ 128

theorem chalMassUniform_lt_x3_mass :                                         -- :142
    chalMassUniform 1 < chalMass Halo2.Features.solidity Chal.x3 1
theorem uniform_admits_new_refuses :                                         -- :158
    chalMassUniform 48 ≤ chalMassUniform 50
      ∧ ¬ (chalMass Halo2.Features.solidity Chal.x3 48 ≤ chalMassUniform 50)
theorem chalMass_untruncated_le_uniform (c : Chal) (h : c.truncatedValue = false) (s : Nat) :   -- :175
    chalMass Halo2.Features.solidity c s ≤ chalMassUniform s
theorem challenge_mass_constant :                                            -- :193
    2 * r_literal < 2 ^ 256 ∧ 2 ^ 256 < 3 * r_literal := by decide
```

Assessment.
* Correct as arithmetic: a challenge is `digest mod r` for a 256-bit digest, so each field value has at most
  `⌈2^256/r⌉ = 3` preimages and mass at most `3/2^256`; a set of `s` values has mass at most `3s/2^256`. For
  x3 the value is then truncated to 128 bits, so each truncated value has at most `⌈r/2^128⌉` field preimages.
* This is a bound on the mass of a SET OF VALUES OF THE CHALLENGE under a uniformly random digest. It is the
  right ingredient for the random-oracle step. It is not itself a statement about any game; no theorem links
  `chalMass` to a probability in VCVio.
* The list `Chal` hard-codes the single-phase schedule of ten challenges; with multi-phase circuits there are
  additional user challenges between the advice phases (and R-30 shows the interleaving is by phase).
* `Chal.truncatedValue` covers only the challenge whose VALUE is truncated. The x1 and x4 challenges are not
  truncated but their POWERS are (`truncate(x^j)`), which this model cannot express (file header; R-22).
  Under the untruncated profile `chalFactor = 1` everywhere and the file is fully adequate.
* W note: `Reference.verify` takes `F : Features`, and `Features.of I.render` is what the deployed contract
  uses (`W/formal/Midfall/Spec/Setting.lean:124`). Whether truncation is on in W's supported profile decides
  whether R-22 is still a blocker; I did not check `Features.of` (see section 8).

### 6.2 `Security/SRS.lean` (58 lines), verbatim

```lean
structure SRS (G₁ G₂ : Type) (N : Nat) where
  g1Pow : Fin N → G₁
  g2 : G₂
  sg2 : G₂

def SRS.gen (N : Nat) (τ : ZMod p) : SRS G₁ G₂ N where
  g1Pow := fun i => Additive.toMul ((τ ^ i.val) • Additive.ofMul P.g₁)
  g2 := P.g₂
  sg2 := Additive.toMul (τ • Additive.ofMul P.g₂)

structure Rep (p : Nat) (G₁ : Type) (N : Nat) where
  pt : G₁
  coeff : Fin N → ZMod p

def Rep.Valid {N : Nat} (s : SRS G₁ G₂ N) (r : Rep p G₁ N) : Prop :=
  Additive.toMul (∑ i : Fin N, (r.coeff i) • Additive.ofMul (s.g1Pow i)) = r.pt
```

Assessment.
* Definitions only; no theorem, no game. They are the correct textbook objects: a power SRS and an algebraic
  representation of a `G₁` element in the SRS basis.
* `SRS.gen` uses the generators `P.g₁`, `P.g₂` of `AdmissiblePairing`. The verifier's `ParamsVerifierKZG`
  (fields such as `sG2Prepared`, `nG2Prepared` in the baseline lemmas) is a different structure; nothing
  relates an `SRS` to the `params` that `verify` takes. The new spec needs `params = paramsOf (SRS.gen N τ)`
  as a definition or a hypothesis, including the sign convention for `-G₂`.
* The AGM as designed gives representations in the `G₁` SRS basis only. For this protocol that is the natural
  choice (all prover messages are in `G₁`), but the representation basis must also include the verifying
  key's commitments and any `G₁` elements the adversary sees (they are themselves in the span of the SRS when
  the key is honestly generated from it, which is exactly what the key predicate asserts). For the IVC
  theorem the adversary also sees accumulator points, which must be in the span as well.
* ArkLib has its own `Groups.PowerSrs.{tower, generate}` and KZG `commit` over them (section 7). Stating the
  security layer with a private `SRS` type forces a bridge lemma to every ArkLib theorem; prefer ArkLib's
  type directly and derive `ParamsVerifierKZG` from it.

---

## 7. Ecosystem findings about ArkLib at the earlier pin, and decision D-P1

### 7.1 Pins

Baseline (`B/formal/lake-manifest.json`, `docs/ecosystem.md`): ArkLib `d023c5d31d7611ad772588b2da3286a7f3f0628b`,
VCVio `88efe9715a9fa9e7d89635c38cf70259836766c2`, CompPoly `06686e4c70939af82203af21516f8ab8a21a8051`, mathlib
`56a005855ea17e0b0958f73ec801ae140b0a1679`, Lean `v4.35.0`.

Current tree (`W/formal/lake-manifest.json`, `lakefile.toml`): ArkLib `608f550b89b881cc1c9c6c32825fcc61b53c96ab`,
VCVio `f1e63c780de398fb62206dd5890f27e1ad64e0e6`, CompPoly `afb9b1363984a70f10e24bd597f6ff40ebc8afbb`, mathlib
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, Lean `v4.36.0`. **Every ArkLib line number in the baseline documents
is therefore stale for W.**

### 7.2 What `docs/ecosystem.md` found at the earlier pin

Caveat stated by the document itself: the survey was by reading sources; "Nothing was built", and
`#print axioms` on the KZG theorems was not observed at that time.

| Area | Finding at the earlier pin | Usable? |
|---|---|---|
| Curves | No BLS12-381 groups or pairing in ArkLib; only CompPoly `BLS12_381.ScalarField` with a Pratt certificate; BN254 experimental | field only |
| KZG definitions | `KZG.commit` (`KZG/Basic.lean:58`), `generateOpening` (`:63`), `verifyOpening` (`:72`), `verify_opening_equation` (`:164`), `CommitmentScheme.kzg` (`:234`), `Groups.PowerSrs.{tower,generate}`, `PrimeOrderWith` (`ArkLib/Data/GroupTheory/PrimeOrder.lean:40`) | yes |
| KZG security | `correctness` (`Correctness.lean:169`), `binding` (`Binding.lean:751`, t-SDH), `function_binding` (`FunctionBinding/Basic.lean:635`, under ARSDH `Groups.arsdhAssumption`, `HardnessAssumptions.lean:127`); KZG directory had 0 `sorry`; hypotheses `hp : p ≥ n + 2`, `hpair`, `[SampleableType G1]` | yes, single-point opening only; the multi-open bridge is ours |
| AGM | `AGM.GroupRepresentation` (`AGM/Basic.lean:35`); `Adversary.run` is `sorry` (`:189-190`); no pairing-setting AGM | no |
| Oracle reductions (old layer) | `ProtocolSpec` (`ProtocolSpec/Basic.lean:31`), `OracleReduction` (`Basic.lean:663`), `Verifier.knowledgeSoundness` (`Security/Basic.lean:343`), `rbrKnowledgeSoundness` (`RoundByRound.lean:457`); `rbrKnowledgeSoundness_implies_knowledgeSoundness` `sorry` (`Implications.lean:49`, `:189`); `append_*`, `liftContext_*` `sorry`; `fiatShamir_completeness` `sorry` (`FiatShamir/Basic.lean:173`); no FS soundness; DuplexSponge mostly `sorry` | definitions yes, glue no |
| ArkLib Plonk | 3-wire, wrong shape; `Plonk/Basic.lean` a stub; `Plonk.ConstraintSystem.perm` `sorry` (`PROOF-PLAN.md`, conclusions) | no |
| VCVio | `OracleSpec`, `randomOracle` (`RandomOracle/Basic.lean:24`), `loggingOracle` (`LoggingOracle/Core.lean:311`), `QueryLog` (`Structures.lean:382`), `simulateQ` (`SimulateQ.lean:30`), probability notation `Pr{ do … }[ event ]` (`ProbabilityNotation.lean:39,63`; no bare `Pr[...]`), pure-Lean `keccak256` (`Algorithms/Keccak.lean:127`); one `sorry` (`euf_cma_bound`) | yes |
| Census | 112 in-code `sorry` in ArkLib; `axiom_baseline.json` lists 205 tainted declarations; 0 non-standard axioms | - |

The correction that came 60 rounds later (R-61, `docs/REVIEW.md:2085-2103`; R-62, `:2198-2202`; D-P29): the
same pin has an `ArkLib/Interaction/` layer, "39 files, 0 `sorry`, 0 `admit`, 0 `native_decide`", with
`stateRestoration_knowledge_soundness` (`Interaction/Oracle/Security/StateRestorationGame.lean:102`), whose
docstring the review quotes: "Round-by-round knowledge bounds imply state-restoration knowledge soundness for
the actual native verifier. The adversary chooses the input adaptively and supplies the terminal witness; the
named backwards extractor fails on a valid output with probability at most `(Q+k)*error`." A per-round
variant `..._privateCoins` "takes one error per round ... with a tighter `Q*max + Sum` bound", and
`KnowledgeComposition.lean` proves sequential composition. R-62: "`#print axioms` on
`stateRestoration_knowledge_soundness`, its `_nonuniform` variant, `restored_extraction_round_bound`,
`native_badChallenge_bound` and Sumcheck's `roundByRound_soundness` shows **only `propext`,
`Classical.choice`, `Quot.sound`**." I did not re-run that.

Why it was missed (`docs/REVIEW.md:2098-2099`): "the Phase-1 inventory searched by name
(`fiatShamir_soundness`) and concluded no Fiat-Shamir theorem exists."

The baseline never used any of this in Lean (section 2.1). The mapping it planned (D-P29,
`docs/design.md:1097-1109`): "S4 is NOT entirely ours - it reduces to showing the Keccak hash chain simulates
the Interaction layer oracle up to collisions. S1-S5 are restated in that framework." Whether the state-
restoration game of that layer matches a transcript that is a Keccak CHAIN (state := digest) rather than a
random oracle on the whole prefix was not examined in what I read.

### 7.3 What I checked at W's pin (source grep only; nothing built, no `#print axioms`)

In `W/formal/.lake/packages/ArkLib` (HEAD `608f550b…`):
* `ArkLib/Interaction/Oracle/Security/StateRestorationGame.lean:102: theorem
  stateRestoration_knowledge_soundness` and `StateRestorationCoins.lean:35: theorem
  stateRestoration_knowledge_soundness_privateCoins` still exist. `ArkLib/Interaction` now has 62 `.lean`
  files (a `Core` directory was added) and no file in it contains the word `sorry`.
* KZG: `Correctness.lean:163: theorem correctness`, `Binding.lean:785: theorem binding`,
  `FunctionBinding/Basic.lean:650: theorem function_binding`. No file under the KZG directory contains
  `sorry`.
* 11 files in all of `ArkLib/` contain the word `sorry` (the count includes comments).
* The names `rbrKnowledgeSoundness_implies_knowledgeSoundness` and `fiatShamir_completeness` no longer match
  a `theorem` line; the old layer was reorganised. Top-level directories now: `AGM, Commitments, Data,
  Interaction, OracleReduction, ProofSystem, Relation, ToCompPoly, ToMathlib`.
* W's Lean code imports from these libraries only `ArkLib.Data.GroupTheory.PrimeOrder`,
  `VCVio.Algorithms.Keccak`, `CompPoly.Fields.BLS12_381.Basic`, `CompPoly.Fields.PrattCertificate`.

So the inventory of ArkLib must be redone at W's pin, by `#check` and `#print axioms` in a compiled probe
file (rule D7), before any statement is written against it.

### 7.4 Decision D-P1 (abstract pairing) and its descendants

* D-P1 (`docs/design.md:7`, approved by the human): do not construct BLS12-381; state everything over a class
  shaped like ArkLib's KZG parameters. The class, verbatim (`Midfall/Common/Curve.lean:37-68`):
  ```lean
  class AdmissiblePairing {p : outParam ℕ} [Fact (Nat.Prime p)] (G₁ G₂ : Type*)
      (Gₜ : outParam Type*)
      [Group G₁] [Group G₂] [Group Gₜ]
      [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
      [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
      [Module (ZMod p) (Additive Gₜ)] where
    e : (Additive G₁) →ₗ[ZMod p] (Additive G₂) →ₗ[ZMod p] (Additive Gₜ)
    g₁ : G₁
    g₂ : G₂
    hG₁ : g₁ ≠ 1
    hG₂ : g₂ ≠ 1
    hNonDeg : e (Additive.ofMul g₁) (Additive.ofMul g₂) ≠ 0
    decEqG₁ : DecidableEq G₁
    decEqGₜ : DecidableEq Gₜ
  ```
  "Bilinearity is carried by the *type*" (a curried linear map); non-degeneracy is stated on the generators,
  "which is all KZG needs (ArkLib's own hypothesis is `hpair : pairing g₁ g₂ ≠ 0`)" (`Curve.lean:18-22`).
  Decidable equality is carried as fields so that `DualMSM.check : Bool` is computable (`:56-66`).
* Consequence 3 of D-P1 (exhibit a model) was met by the exponent model (R-33): `Exp p := Multiplicative
  (ZMod p)`, which proves the class is inhabited and nothing about hardness.
* D-P34: take `G₁ := Subgroup.zpowers G` so that prime order is derived, not assumed from a torsion count.
* D-P36 / D-P36a: assume an `AdmissiblePairing` on the exhibited real groups as five named axioms
  (`Midfall/Assumptions/CurvePairing.lean`: `blsGT`, `blsGT_group`, `blsGT_primeOrder`, `blsGT_module`,
  `bls12_381Pairing`), enforced by an axiom gate.
* D-P62 (`docs/design.md:2211-2225`): the five axioms were then REPLACED by "the constructed pairing
  `e(P, k) = k • P` on `(G₁z, G2fold, G₁z)`", where the second group is an exponent carrier; "It is a
  mathematical pairing, not a Miller loop" (`docs/certified-verifier-spec.tex:341`).
* W keeps the class unchanged at `W/formal/Midfall/Reference/Common/Curve.lean:51` and bundles it into
  `Spec.Setting` at the fixed prime `r` (`W/formal/Midfall/Spec/Setting.lean:66-88`); its existence witness is
  "a pairing defined from discrete logarithms, not the one that the precompile computes" (`:41-42`).

Assessment for the security spec: D-P1 is the right decision and is compatible with ArkLib's KZG theorems
(same shape). Two cautions. (1) A security theorem conditional on ARSDH or q-DLOG is meaningful only as a
reduction; it must be stated as a bound by the advantage of an explicit adversary against the game in the
same abstract groups, never as "assume the advantage is 0", and never instantiated at the exponent-style
models (rule D11). (2) `AdmissiblePairing` gives non-degeneracy on the generators only; a KS proof in the AGM
needs "pairing equation implies exponent equation", which follows from bilinearity, prime order and
`hNonDeg`, and must be proved once as a lemma rather than assumed per use.

---

## 8. Concrete recommendations for the new spec

### 8.1 Facts about W that condition the recommendations (read on 2026-12-24)

1. **The object.** `W/formal/Midfall/Reference/Verdict.lean:88-94`:
   ```lean
   def verify (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
       (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
       (inst : Array (Fr p)) (π : Bytes) : Except Fault Unit := do
     let (g, t) ← (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
       (Transcript.initWithHash H π)
     t.assertEmpty
     unless DualMSM.check g params do throw (Fault.error Error.opening)
   ```
   One proof, one committed instance equal to the identity point (`[[1]]`), one public-input column holding
   `inst`. The message-level form exists and is proved equivalent under one codec law:
   `verify_iff_msgs` (`Verdict.lean:228`), with `verifyMsgs` at `Reference/Exec/Native.lean:239`.
2. **What W did NOT take from the baseline.** No `Spec/Relation`, `Spec/Degrees`, `Spec/Piop`,
   `Security/Challenges`, `Security/SRS`: `grep` for `Satisfies`, `CircuitIndex`, `chalMass`, `SRS`, `Rep` as
   declaration names in `W/formal/Midfall` finds nothing. `W/formal/docs/SPEC.md:2187-2189`: "The one `sorry`
   was a placeholder definition for a soundness statement that nothing used; the file is removed." and "Left
   out: `Assumptions/CurvePairing.lean` (five axioms, unused by the port)."
3. **What W already has that the baseline lacked.**
   * The field is fixed: `Spec.Setting` is over `r` (`W/formal/Midfall/Spec/Setting.lean:66-88`); the
     Reference functions stay generic in `p`. This closes R-61's "nothing states `p = r`" for statements
     phrased on a `Setting`.
   * `frFc_isWellFormed` proved for the real field (`Spec/Assumptions/TwoAdicity.lean:416`), and
     `Supported.domain : orderExactly I.vk.domain.omega (2 ^ I.vk.domain.k) ∧ …`
     (`Spec/Supported.lean:327-329`) closes R-47 at the key level.
   * `Supported.rotations : RotationsApart I.vk.domain.k (openingQueries I)` (`Supported.lean:350`) is the
     rotation-distinctness clause that `VACUITY.md` found missing.
   * The bad events have names and proved relations: A1 `LookupZeroDenominator`, A2
     `EvalChallengeInDomain`, A3 `AccPairingCancels` (`Spec/Setting.lean:126-145`, `Spec/Exclusions.lean`),
     the zero-safe verdict (`Reference/ZeroSafe.lean:352`), `zeroSafe_accepts_of_accepts`
     (`Proofs/ZeroSafe/Bridges.lean:295`), and the batching algebra (`Spec/Exclusions.lean:461-514`:
     `pairingDefect_batched`, `batchedPairingCheck_of_both`, `batchedPairingCheck_not_of_exactly_one`,
     `batched_cancels_both_fail`).
   * A consistency witness for the assumptions: `Midfall.Witness.exists_faithful`
     (`Proofs/Witness/Main.lean:293`), with "a pairing defined from discrete logarithms"
     (`Setting.lean:41-42`).
   * `Reference/Theory/Lemmas.lean` is the baseline's `Spec/Lemmas.lean` (same nine declarations).
   * The accumulator verdict is Rust's separate check (`Reference/AccumulatorVerdict.lean:338-345`):
     ```lean
     def accumulatorOk (E : VerifierEnv p G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
         (vk : VerifyingKey (Fr p) G₁) (acc : Option AccumulatorEncoding) (inst : Array (Fr p)) :
         Prop :=
       match acc with
       | none => True
       | some enc => ∃ a : KzgAcc (Fr p) G₁ G₂ Gₜ,
           readAcc E.g1 vk enc inst = some a ∧
             KzgAcc.check a params (selfVkFixedBases (P := P) vk) = .ok true
     ```
     with `kzgAcc_check_iff`, `rustPairingCheck_iff_spec`, and the malleability stated as a theorem
     (`readAccA_flag_one_congr`: "under A, flag 1 makes the coordinate words irrelevant").
4. **Three facts that keep baseline blockers alive in W.**
   * **Truncation is on in the deployed profile.** `Reference/Exec/Features.lean:84-88`:
     `Features.solidity` has `truncatedChallenges := true`; the field's docstring says it is "Read by the
     verifier (the x1, x3 and x4 truncations in `poly/kzg/mod.rs`)"; `docs/SPEC.md:278`: "The Nightfall build
     enables `truncated-challenges` and `keccak-transcript` only"; `Supported.inV1`'s comment: "Truncated
     challenges and the layout mode are free." So R-22 applies unchanged to a KS theorem about
     `Reference.verify … F …` with `F.truncatedChallenges = true`.
   * **`VerifyingKey.WellFormed.singlePhase : vk.cs.numChallenges = 0`** is still a field
     (`Reference/Exec/VerifyingKey.lean:162`), while `Supported.challengePhase` (`Supported.lean:332`) admits
     keys with challenges. The security layer must not take `VerifyingKey.WellFormed` as a hypothesis if the
     general multi-phase statement is wanted.
   * **The ArkLib pin moved** (section 7.1 and 7.3): every library fact must be re-established at
     `608f550b…`.

### 8.2 What to port, with the changes needed

| # | From B | To W | Changes required |
|---|---|---|---|
| P1 | `Halo2/Spec/Relation.lean`: `rowAt`, `evalRow`, `cell`, `rowTuple`, the five-conjunct shape of `Satisfies` | a new relation file under `W/formal/Midfall/Spec/` | (a) row sets from the identities: all rows for gates and trash, active rows `0 .. n-bf-2` for permutation and lookup (A15); (b) lookup conjunct gated by `L.selector`, with the 0/1 clause or the weighted form (A16); (c) `evalRow` takes a challenge valuation (multi-phase); (d) witness and fixed columns typed by `Fin`, advice grouped by phase; (e) copy constraints stated through the permutation `σ` that the key encodes, not through free `cycles`; (f) delete `CommittedInstanceZero`; move the committed-instance fact to the key predicate; (g) instance layout matching `verify`'s `[[1]]` and `[[inst.toList]]` (committed column fixed to zero values, public column = `inst` padded by zero), with the length as a conjunct; (h) no `#[]` default on a fault. |
| P2 | `Halo2/Spec/Degrees.lean`: ported counts, multi-open shape model through `constructIntermediateSets`, `x3BadPoints`, `badPoints*`, the `rfl` wiring theorem, the documented `WellFormed` | a counts file next to the relation | Re-derive `degTheta`, `degBeta`, `degGamma` (A17), `srsBound` (A12), `verifierQueries`; add phase challenges to the schedule; replace `CircuitIndex.WellFormed` by a predicate that reuses W's `Supported` clauses where they exist (`domain`, `rotations`, `lookups`, `blinding`, `degree`) and adds the missing ones (C2 delta, C4 characteristic, A16 selector). |
| P3 | `Security/Challenges.lean`: `chalMass` with the explicit `⌈2^256/r⌉ = 3` and `⌈r/2^128⌉` factors; `chalMassUniform_lt_x3_mass`, `uniform_admits_new_refuses`, `challenge_mass_constant` | one file, one codomain (`ℝ≥0∞`) | Remove the duplicate in `Degrees` (R-24). Index rounds by the real schedule (phases). Add the theorem the baseline never had: the mass bound as a statement about the distribution of `digest mod r` under a uniform digest, in VCVio's probability notation, so that `chalMass` is proved to bound something. |
| P4 | `Security/SRS.lean`: `Rep`, `Rep.Valid` (the AGM representation) | the game file | Prefer ArkLib's `PowerSrs` and KZG `commit` as the SRS type; define `ParamsVerifierKZG` from it (including the `-G₂` sign); the representation basis must cover every `G₁` element the adversary receives (SRS powers; key commitments are in their span by the key predicate). |
| P5 | `Lowering/Accumulator.lean:1245-1266` `batched_complete`, `batched_atMostOneRoot` | accumulator and IVC lemmas | W already has the two-term algebra in `Spec/Exclusions.lean:461-514`. What is needed in addition is the m-term version (a batch `Σ_j ρ^j·D_j = 0` with some `D_j ≠ 0` has at most `m-1` roots `ρ`), for the in-circuit accumulation and for the multi-open batching in the untruncated profile. |
| P6 | `Instances/StatementsRepair.lean`: the pattern (old text kept as a named `Prop`, refutation theorem, satisfiability witness, "law is not free" theorem, `#print axioms` block) and the `Instances/` wall (D-P17: no theorem-bearing file imports the toy model) | the skeleton's non-vacuity files | Use it for every security statement from the first version. |
| P7 | D-P23 text (`docs/design.md:761-792`), the R-58 report shape, the `VACUITY.md` table format (statement, file:line, hypotheses, status, witness, falsifier, exact missing witness) | the spec's review chapter | Add the status "no inhabitant known" (B7) and the joint-witness rule (B5). |
| P8 | `docs/security.tex`: the definition of rounds, the bad-point method, the at-most-one-alpha lemmas with proofs, the list of open problems (section 8) | the new paper proof | Treat the open problems as the work list: nonzeroness per argument, truncation, `srsBound`, delta. Rebuild the bibliography from the sources (the `agm` entry is suspect). |
| P9 | `docs/PLAN.md` 9.4: the layering S2 (PIOP round-by-round), S3 (KZG multi-open), S4 (Fiat-Shamir on the Keccak chain), S5 (batching), S1 (composition), with `π.repsValid s` in the success event | the theorem skeleton | Restate on the ArkLib layer that is actually sorry-free at W's pin; one fixed assumption per statement; scope each statement by `F.truncatedChallenges`. |

### 8.3 What to drop

* `Spec.accepts : Prop := sorry` and any placeholder definition (W already removed it).
* `CommittedInstanceZero := True`; `usable` as defined; `lookupsContained` as defined; `cycles` as free data.
* `degTheta`, `degBeta`, `degGamma`, `srsBound`, `verifierQueries` as numbers (keep the names, re-derive).
* The duplicate `Chal`/`chalMass`; the `(qH+1)·Σ` shape justified by "rewinding".
* S3 against a q-DLOG game described as "largely a freebie" (R-51 F6); pick the assumption deliberately.
* S6 (`prove`, prover completeness) and zero-knowledge: out of scope by the user's decision.
* S7 (`contract_knowledgeSound`) as part of this spec: it is the composition of the Reference KS theorem with
  W's existing lowering statements, a separate corollary.
* The five pairing axioms (`Assumptions/CurvePairing.lean`) and, as instances for anything about hardness,
  the exponent model, the constructed pairing of D-P62 and the known-trapdoor SRS of D-P63.
* The claim in `PROOF-PLAN.md` that x3 truncation is benign (`s/2^128`): shown wrong by D-P21.
* `VerifyingKey.WellFormed.singlePhase` as a hypothesis of the general statement.

### 8.4 Design recommendations per deliverable

**(1) Refinement of `Reference.verify` to an abstract verifier.**
* Three levels, two of which W has: bytes to messages (`verify_iff_msgs`, proved), messages to the abstract
  verifier (new). The abstract verifier is declarative: challenges defined by the transcript equation for an
  arbitrary `H`, identities stated on evaluations, the final check as a pairing equation. It takes `E`
  (rule A1) and must not call `prepare` (rule B2).
* Decide what a `Fault` is on the abstract side. `verify` returns `Except Fault Unit`; the Rust panic on a
  zero lookup denominator (A1 in W) is a fault, hence a rejection. Two workable shapes: refine
  `verifyMsgs … = .ok ()` to "abstract accepts and no fault condition holds", or refine the zero-safe verdict
  and use `zeroSafe_accepts_of_accepts` (I read its name and location, not its statement; by the name,
  acceptance by `verify` implies acceptance by the zero-safe verifier, which is what soundness needs). For
  completeness the fault conditions must be explicit.
* The refinement needs the length equalities that prevent silent truncation by zips (C7) and the hypotheses
  W already names (`Supported.counts`, `lookups`, `blinding`, `degree`).
* Non-vacuity: an accepted message list in the toy setting with every loop dimension at least two (B16),
  and a perturbation of one evaluation that flips both sides.

**(2) Verifier-side completeness.**
* State it algebraically (rule D10): for every trapdoor `τ` and every message list built from polynomials
  that satisfy the abstract identities with correct openings, if the derived challenges avoid the listed bad
  sets, then `verify = .ok ()`. The bad sets are exactly the fault and degeneracy conditions: `x ^ n = 1`
  (R-2 face 1), `x3` equal to an opening point (face 2), `f_j(x) + β = 0` (face 3, W's A1), `x = 0`.
* It needs the keys on which Rust rejects everything to be excluded: W records one such class in
  `Supported.counts` ("The Rust verifier then panics on every honest proof", `Supported.lean:343-347`).
* It is the guard against the R-27 trap; its witness must be an accepted transcript (B4), on both branches
  of the accumulator switch (B10).

**(3) Knowledge soundness.**
* Scope by profile. With `F.truncatedChallenges = false` the standard root-counting rows apply. With `true`
  (deployed), x3 has the corrected mass (section 6) and x1/x4 need either a new lemma about truncated powers
  or the named parameterised assumption of D-P29. The baseline never found the lemma. Decide before writing
  the headline which of the two the theorem states, and say so in its first line.
* One assumption, written once. The baseline oscillated between AGM + q-DLOG (plan 9.4) and ARSDH (D-P22,
  to reuse ArkLib's `function_binding`), and never reconciled the plan (R-61 item 6). With the user's choice
  (AGM + ROM): the extractor reads the advice polynomials from the representations, and evaluation binding
  is a reduction to q-DLOG (or to ARSDH through ArkLib, in which case the AGM is used only for extraction).
  Either is coherent; mixing them silently is not.
* One lemma per argument, each with the nonzeroness step that the baseline left open
  (`docs/security.tex:121-128`): custom gates (y batching, x evaluation), permutation (β, γ; needs the coset
  structure, C2), LogUp (θ compression, β; needs the selector and characteristic conditions), trash (the
  trash challenge; `docs/security.tex:127` notes this argument "is ours", so there is no paper to cite),
  quotient and linearisation, multi-open (x1, x2, x3, x4).
* The error terms: charge `x ^ n = 1` to the x round (W's A2 shows Rust accepts there), `x = 0`, the x3
  denominator zeros, and the transcript-chain collision term. Take the composition shape from the ArkLib
  theorem actually used (`(Q+k)*error` or `Q*max + Sum`), after `#print axioms` at W's pin.
* The key predicate replaces keygen: it must pin every field of `vk` that `verify` reads (A7), and state that
  the commitments are KZG commitments of the circuit's columns under the same SRS. `transcript_repr` can stay
  an arbitrary field element in the single-circuit theorem (the key is fixed before the adversary runs); it
  becomes load-bearing only when the key is part of the statement, as in the IVC theorem.
* The SRS size hypothesis comes out of the extractor (A12).
* Multi-phase: the relation takes the challenges; R-30 shows the transcript interleaves by phase, and that a
  single-phase test cannot see a mistake there.

**(4) Accumulator and IVC.**
* State soundness of the deferred check for `accumulatorOk` as defined in W (two separate checks), on the
  decoded group elements (A4), per encoding (A and B), with the fixed bases and the `-G` convention named.
* Do not state an equivalence between the Rust accumulation, the in-circuit accumulation and the contract's
  batched check: they use different scalars, hashes and truncation (R-10, R-26). The in-circuit batching
  scalar comes from a sponge that is not ported, so the IVC theorem has to take the aggregation circuit's
  relation as a stated predicate; R-26 item 1 warns that the Rust accumulation also truncates its powers, so
  R-22 reappears there.
* The algebraic core (at most `m-1` bad batching scalars) is P5.

### 8.5 Mistakes not to repeat (short form; details in section 3)

1. Writing security statements only as pseudo-Lean in a plan: they were never type-checked, and the objects
   they mention (`halo2PIOP`, `keygenVK`, `Extractor`) never existed.
2. Freezing statements before an adversarial statement review; then leaving a known-false statement frozen.
3. An error budget fixed before the paper lemmas: one row too small (x3), two rows unprovable (x1, x4), three
   rows probably too small (θ, β, γ), two quantities unjustified (`srsBound`, `verifierQueries`).
4. A relation written from the paper protocol instead of the verifier's identities (row set, selector).
5. `True` placeholders and `sorry` definitions inside statements.
6. Hypothesis structures with no inhabitant, or inhabited only separately, or only at a synthetic instance.
7. Gates and KATs that cannot fail, and non-vacuity witnesses that satisfy implications vacuously.
8. Tests at size one in a loop dimension.
9. An inventory of the library by name and by `grep`, without building; line numbers carried across pins.
10. Leaving the assumption (q-DLOG, ARSDH, AGM) and the profile (truncated or not) undecided in the text of
    the headline theorem.
11. Using a toy pairing or a known-trapdoor SRS anywhere a hardness claim is made.
12. No owner and no maintained plan for the security track once another track became the deliverable.

---

## 9. Limits of this report

* Read-only: I ran no build, no `lake`, no `#print axioms`. Statements about what is "proved" rest on reading
  the sources and on the baseline's own gates and reviews.
* Read in full: `Spec/{Relation,Degrees,Piop,Lemmas}.lean`, `Security/{Challenges,SRS}.lean`,
  `Assumptions/{CurvePairing,Pairing}.lean`, `Statements.lean`, `Instances/StatementsRepair.lean`,
  `docs/{PLAN.md, security.tex, VACUITY.md, ecosystem.md}`, `docs/plans/PROOF-PLAN.md`, `SORRY.md`. Read in
  part: `docs/REVIEW.md` (the entries cited; see the list at the end of section 3 for those not read),
  `docs/design.md` (D-P1, 4, 11, 14, 21, 22, 23, 27, 29, 34, 35, 36, 44, 45, 62, 63),
  `docs/certified-verifier-spec.tex` (summary, coverage, IVC, techniques, assumptions, limits, next steps),
  `Common/Curve.lean`, `Exec/Permutation.lean` (the two structures), `Exec/VerifyingKey.lean`
  (`WellFormed`), `Lowering/Accumulator.lean` (the two batching theorems), `LoweringV3/Widening.lean`
  (`RustAcceptsBoth`, `AlphaCollision`), `Compiler/Decider/Preparation.lean`. Only grepped:
  `docs/DECISIONS-PENDING.md`, `docs/STATUS.md` (no security content found by the grep),
  `Instances/VacuityWitnesses.lean` (not opened), `Assumptions/TwoAdicity.lean` (declarations only).
* Findings A15, A16, A17 and C4 are mine. A15 is checked against the Rust sources of both checkouts and
  against the Lean port of `blinding_factors`. A16 is checked against `proofs/src/plonk/logup.rs` in W's
  checkout and against the `selector` field of the baseline's own port; I did not diff `logup.rs` between
  the two checkouts. A17 and C4 are analysis, not checked by any proof.
* The numerical claim of D-P29 ("`c = (1,-1)` refutes any `B` below about 2^126") and the `#print axioms`
  results of R-62 are quoted, not re-verified. The `agm` citation in `docs/security.tex` is unverified and
  looks wrong.
* W was read only as far as section 8.1 needs: `Reference/{Accepts,Verdict}.lean`,
  `Reference/AccumulatorVerdict.lean` (header and `accumulatorOk`), `Spec/{Setting,ZeroSafeEvents}.lean`,
  `Spec/Supported.lean` (the `Supported` structure), `Reference/Exec/Features.lean`, part of `docs/SPEC.md`.

