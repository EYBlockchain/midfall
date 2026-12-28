import MidfallSecurity.Abstract.Chain
import MidfallSecurity.Abstract.Formulas

/-!
# The abstract verifier `Abs.Accepts` (layer A, rows M2 to M9e)

* What this file is: the verifier's checks as equations on field and group elements: a record
  `Abs.Values` of the values the run computes, the zero-safe abstract verifier `Abs.AcceptsZS`,
  one field per row M2 to M9e of R/01 (e.1), and `Abs.Accepts`, which adds the one condition the
  Rust verifier has and the zero-safe one has not: no LogUp denominator is zero. No bytes, no
  monad.
* What it is for: the right-hand side of T1 (`Abstract/Refinement`); layers B to E read its fields.
* Where it sits: imports `Abstract/Chain` and the own formulas `Abstract/Formulas`.
* Main declarations: `Abs.Proof`, `Abs.parse`, `Abs.Values`, `Abs.AcceptsZS`, `Abs.Accepts`.
* How to read it: rows M2 to M6 are the own formulas of `Abstract/Formulas.lean` on the parsed
  evaluations `pr.evals` (decision S18(b), 2026-12-27: before, they called the Reference's
  `lagrangeTriple` and `partiallyEvaluateIdentities`, against rule V4). No field calls a
  verifier function on proof data.
* What it does not do: say which polynomial a value evaluates (layers B to E). Rows M8 and M9a
  constrain only the points of the opening claims, not their commitments and evaluations
  (chapter A §9): as written, the rows M8 to M9e do not tie `V.sets` to the proof.
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The messages of a proof, by part, in reading order (SPEC §3.2). -/
structure Abs.Proof (F G : Type) where
  /-- Every commitment before the evaluations, in reading order (advice, multiplicities,
      permutation products, lookup helpers and accumulators, trash, quotient limbs). -/
  coms : List G
  /-- The quotient limb commitments (the tail of `coms`). -/
  limbs : List G
  /-- Every evaluation at the rotations of `x`, in reading order. -/
  evals : List F
  /-- `f_com`. -/
  fCom : G
  /-- One evaluation per point set at `x3`. -/
  qEvals : List F
  /-- The opening point `pi`. -/
  pi : G

/-- The points of a message list (non-points are dropped). -/
def points (ms : List (Msg (Fr p) G₁)) : List G₁ :=
  ms.filterMap fun | .g1 Q => some Q | .fr _ => none

/-- The scalars of a message list. -/
def scalarsOf (ms : List (Msg (Fr p) G₁)) : List (Fr p) :=
  ms.filterMap fun | .fr s => some s | .g1 _ => none

/-- **Parse** a message list of the scheduled kinds into its parts, by the counts of the key. -/
def Abs.parse (vk : VerifyingKey (Fr p) G₁) (F : Features) (ms : List (Msg (Fr p) G₁)) :
    Abs.Proof (Fr p) G₁ :=
  let nC := (commitReads vk F).length
  let nE := (evalReads vk F).length
  let coms := points (ms.take nC)
  let rest := ms.drop (nC + nE)
  { coms, limbs := coms.drop (coms.length - quotientLimbs vk F),
    evals := scalarsOf ((ms.drop nC).take nE),
    fCom := (points (rest.take 1)).headD 1,
    qEvals := scalarsOf ((rest.drop 1).take (pointSetCount vk F)),
    pi := (points (rest.drop (1 + pointSetCount vk F))).headD 1 }

/-- The values the run computes from the messages and the challenges (rows M2 to M9d). -/
structure Abs.Values (F G : Type) where
  /-- M2: `l_last`, `l_blind`, `l_0` at `x`. -/
  tri : LagrangeTriple F
  /-- M3 to M6: the identity values, tagged with the fixed column of their selector. -/
  ids : Array (Option Nat × F)
  /-- M7: the linearisation commitment and its claimed value at `x`. -/
  linCom : G
  linEval : F
  /-- M8: the opening claims (point, commitment, evaluation), in the verifier's order. -/
  queries : List (F × G × F)
  /-- M9a: the point sets, in the verifier's order, and per set its claims (commitment,
      evaluations at the set's points). -/
  sets : List (List F × List (G × List F))
  /-- M9c: the value of `f` at `x3`. -/
  fEval : F
  /-- M9d: the final commitment and value. -/
  finalCom : G
  v : F

/-- The batching weights of `n` terms under challenge `c` (SPEC §5.3; Core `batchWeights`). -/
def weights (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (c : Fr p) (n : Nat) : List (Fr p) :=
  if F.truncatedChallenges then truncatedPowers E.field.numBits c n else powers c n

/-- `Σ_j s_j · Q_j` in `G₁`. -/
def msm (ss : List (Fr p)) (qs : List G₁) : G₁ :=
  ((ss.zip qs).map fun e => gsmul e.1 e.2).prod

/-- **The zero-safe abstract verifier accepts**: one field per row of R/01 (e.1), M2 to M9e, on
    the values `V`, the parsed proof `pr` and the challenges `ch`. Rows M2 to M6 are the own
    formulas of `Abstract/Formulas.lean`; the LogUp helper identity there is written with
    products, as the zero-safe verifier computes it, so no denominator condition. The verifier's
    failure points on proof data in the opening are fields (`grouped`, `x3Fresh`). -/
structure Abs.AcceptsZS (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p))
    (pr : Abs.Proof (Fr p) G₁) (V : Abs.Values (Fr p) G₁) : Prop where
  /-- M2: the Lagrange values at `x`, by the own formula `Formulas.lagrangeOf`:
      `l_last = L_{−(b+1)}(x)`, `l_blind = Σ_{j=1}^{b} L_{−j}(x)`, `l_0 = L_0(x)`, with `b` the
      blinding factors and `L_r(x) = ω^r·(x^n − 1)·w/(x − ω^r)` (all zero when `x^n = 1`, D13). -/
  lagrange : ∃ b, vk.cs.blindingFactors = .ok b ∧ V.tri = Formulas.lagrangeOf vk.domain b ch.x
  /-- M3 to M6: the identity values, tagged with the fixed column of their gate's first simple
      selector (gates) or untagged (permutation, LogUp, trash), are the own formulas
      `Formulas.identitiesOf` on the parsed evaluations, the public inputs and the challenges.
      `identitiesOf` is `none` exactly at the key-data panics, so this field also says that
      there is none. -/
  identities : Formulas.identitiesOf E.delta vk F inst ch pr.evals = some V.ids.toList
  /-- M7: the linearisation. Value `j` of `ids` weighted by `y^(m-1-j)`; tagged values go to the
      scalar of their fixed commitment, untagged ones to the claimed value. -/
  linEval : V.linEval = - ((List.range V.ids.size).map fun j =>
      match V.ids[j]? with
      | some (none, e) => ch.y ^ (V.ids.size - 1 - j) * e
      | _ => 0).sum
  linCom : V.linCom =
      msm ((List.range pr.limbs.length).map fun i => (1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i)
        pr.limbs *
      msm ((List.range vk.fixedCommitments.size).map fun c =>
          ((List.range V.ids.size).map fun j =>
            match V.ids[j]? with
            | some (some c', e) => if c' = c then ch.y ^ (V.ids.size - 1 - j) * e else 0
            | _ => 0).sum)
        vk.fixedCommitments.toList
  /-- M8: the opening claims are at the points the key's query shapes give, last the
      linearisation claim. -/
  queries : V.queries.map (·.1) = (queryShape vk F).map fun s => vk.domain.rotateOmega ch.x s.2
  linLast : V.queries.getLast? = some (ch.x, V.linCom, V.linEval)
  /-- M9a: the grouping succeeds (no claim repeated at one point, D18) and covers the claims. -/
  grouped : ∀ q ∈ V.queries, ∃ S ∈ V.sets, q.1 ∈ S.1
  /-- M9c: `x3` is no opening point (else the verifier panics, `kzg/mod.rs:479`). -/
  x3Fresh : ∀ S ∈ V.sets, ∀ s ∈ S.1, ch.x3 ≠ s
  /-- M9c: `f(x3) = Σ_i x2^i·(u_i - r_i(x3)) / Π_{s ∈ S_i} (x3 - s)`, `r_i` interpolating the
      batched evaluations of set `i`. -/
  fEval : ∃ rs : List (Polynomial (Fr p)), rs.length = V.sets.length ∧
      V.fEval = ((List.range V.sets.length).map fun i =>
        ch.x2 ^ i * (pr.qEvals.getD i 0 - (rs.getD i 0).eval ch.x3) /
          (((V.sets.getD i ([], [])).1.map fun s => ch.x3 - s).prod)).sum
  /-- M9b and M9d: the final commitment and value, batched by `x1` inside each set and `x4`
      across the sets and `f`. -/
  finalCom : V.finalCom =
      msm (weights E F ch.x4 (V.sets.length + 1))
        ((V.sets.map fun S => msm (weights E F ch.x1 S.2.length) (S.2.map (·.1))) ++ [pr.fCom])
  v : V.v = ((weights E F ch.x4 (V.sets.length + 1)).zip (pr.qEvals ++ [V.fEval])).foldl
      (fun a e => a + e.1 * e.2) 0
  /-- M9e: the pairing equation in `G₁` form, `τ·pi = Cfin + x3·pi − v·g₁`. -/
  pairing : gsmul τ pr.pi = V.finalCom * gsmul ch.x3 pr.pi * (gsmul V.v P.g₁)⁻¹

/-- **The abstract verifier accepts** (the Rust verifier's): the zero-safe abstract verifier,
    and no LogUp denominator `f_j(x) + β` is zero (the Rust verifier panics on one,
    `logup.rs:460`). SECURITY-SPEC §7.1: soundness drops this condition, completeness assumes
    it, and the zero-safe verifier refines `Abs.AcceptsZS`, which is this structure without it. -/
structure Abs.Accepts (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (τ : Fr p) (ch : Challenges (Fr p)) (inst : Array (Fr p)) (pr : Abs.Proof (Fr p) G₁)
    (V : Abs.Values (Fr p) G₁) : Prop extends Abs.AcceptsZS E F vk τ ch inst pr V where
  /-- M5: every LogUp denominator of the run is non-zero. -/
  denominators : ∃ ds, Formulas.denominatorsOf vk F inst ch pr.evals = some ds ∧ ∀ d ∈ ds, d ≠ 0

end Midfall.Security.Abstract
