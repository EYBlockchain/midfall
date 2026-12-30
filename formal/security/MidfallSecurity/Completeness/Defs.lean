import MidfallSecurity.Abstract.Formulas
import MidfallSecurity.Opening.Guard

/-!
# Completeness.Defs: honest polynomials, their messages, the identities, the failure points (T2)

## What this file is
The four notions T2 (`Statements.VerifierComplete`, SECURITY-SPEC §7.2) leaves to the layers:
`Honest C N` (the honest prover's polynomials and scalars), `honestMsgs` (the messages they give
at the setup secret `τ`), `IdentitiesHold` (every identity of the protocol holds at the
challenges) and `NoFailurePoint` (the challenges avoid the verifier's own failure points).

## What it is for
`Completeness/Stages.lean` proves T2 for them, in the form of proposal C11 (chapter T2 §1):
`IdentitiesHold` and `NoFailurePoint` take the environment `E`, the profile `F` and the key `vk`,
which the frozen field types do not give them. The frozen form cannot hold for any definition
(chapter T2 §1).

## Where it sits
Imports layer A's own identity formulas (`Abstract/Formulas.lean`, no verifier call on proof
data) and layer E's multi-open formulas (`Opening/Rounds.lean`, `Opening/Guard.lean`). Uses the
key-level helpers of the main package's schedule (`queryShape`, `modelQuery`, `helperCount`,
`phaseColumns`) and the Reference's key-level grouping `constructIntermediateSets` on the key's
model queries, as `Spec/Schedule.lean`'s `pointSetsAt` does (no commitment and no evaluation of
the proof enters).

## Main declarations
`circDeg`, `Honest`, `comPolys`, `honestMsgs`, `evalsAt`, `idsAt`, `quotientAt`, `linPoly`,
`slotPoly`, `honestSets`, `groupedOf`, `OpeningHonest`, `IdentitiesHold`, `NoFailurePoint`.

## How to read it
The honest data is indexed by role, as the verifier's `CommitSlot`s are: advice by column,
multiplicity, product, helper, accumulator and trash by their index. The messages lay them out in
the verifier's reading order with the counts of the circuit. `IdentitiesHold` then says that
(a) the number of limbs is the key's, (b) the evaluation scalars are the true values at the
key's query points, (c) the quotient identity holds at every point off the domain, (d) the
opening messages are the multi-open polynomials for the verifier's grouping.

## What it does not do
Say that a satisfying assignment gives such data (the prover's completeness, out of scope).
Prove anything (`Completeness/Stages.lean`).
-/

set_option autoImplicit false

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The honest data -/

/-- The degree of the circuit's constraint system, `0` if it faults. Under `KeyOf` it is the
    key's `csDegree` (`KeyOf.degree`, `KeyOf.cs`). -/
def circDeg (C : Circuit (Fr p)) : ℕ :=
  match C.cs.degree with
  | .ok d => d
  | .error _ => 0

/-- **Honest polynomials for the circuit `C`, with a setup of `N` powers** (T2's `Honest`).
    One polynomial per committed column of the proof, by role, the quotient limbs, and the
    scalars and polynomials of the opening; every polynomial has degree `< N`, so that its
    commitment is a combination of the setup's powers. The scalars (`evals`, `qEvals`) and the
    opening polynomials are data: `IdentitiesHold` says which values they must have at the
    challenges, which the prover can only know after the earlier messages are fixed. -/
structure Honest (C : Circuit (Fr p)) (N : ℕ) where
  /-- The polynomial of advice column `c`. -/
  advice : ℕ → Polynomial (Fr p)
  /-- The multiplicity polynomial of lookup `l`. -/
  mult : ℕ → Polynomial (Fr p)
  /-- The permutation product polynomial of set `i`. -/
  prod : ℕ → Polynomial (Fr p)
  /-- Helper `j` of lookup `l`. -/
  helper : ℕ → ℕ → Polynomial (Fr p)
  /-- The accumulator of lookup `l`. -/
  acc : ℕ → Polynomial (Fr p)
  /-- The polynomial of trash argument `i`. -/
  trash : ℕ → Polynomial (Fr p)
  /-- The quotient limbs `h_0, h_1, …` (`h = Σ_i X^((n−1)·i) h_i`). -/
  limbs : List (Polynomial (Fr p))
  /-- The evaluation scalars, in the verifier's reading order. -/
  evals : List (Fr p)
  /-- The multi-open polynomial `f`. -/
  fPoly : Polynomial (Fr p)
  /-- The values `q_i(x3)`, one per point set. -/
  qEvals : List (Fr p)
  /-- The opening polynomial `π`. -/
  piPoly : Polynomial (Fr p)
  /-- Every advice polynomial has degree `< N`. -/
  advice_deg : ∀ c, (advice c).natDegree < N
  /-- Every multiplicity polynomial has degree `< N`. -/
  mult_deg : ∀ l, (mult l).natDegree < N
  /-- Every product polynomial has degree `< N`. -/
  prod_deg : ∀ i, (prod i).natDegree < N
  /-- Every helper has degree `< N`. -/
  helper_deg : ∀ l j, (helper l j).natDegree < N
  /-- Every accumulator has degree `< N`. -/
  acc_deg : ∀ l, (acc l).natDegree < N
  /-- Every trash polynomial has degree `< N`. -/
  trash_deg : ∀ i, (trash i).natDegree < N
  /-- Every limb has degree `< N`. -/
  limbs_deg : ∀ f ∈ limbs, f.natDegree < N
  /-- `f` has degree `< N`. -/
  fPoly_deg : fPoly.natDegree < N
  /-- `π` has degree `< N`. -/
  piPoly_deg : piPoly.natDegree < N

variable {C : Circuit (Fr p)} {N : ℕ}

/-- The number of permutation product polynomials of the circuit: one per chunk of `deg − 2`
    columns (`permSets` of the key, read on the circuit). -/
def permSetsOf (C : Circuit (Fr p)) : ℕ :=
  Permutation.numChunksOf C.cs.permutation.columns.size (circDeg C - 2)

/-- The number of helpers of each lookup of the circuit (`helperCounts` of the key). -/
def helperCountsOf (C : Circuit (Fr p)) : List ℕ :=
  C.cs.lookups.toList.map (helperCount (circDeg C))

/-- **The committed polynomials before the evaluations, in the verifier's reading order**
    (`commitReads`, `plonk/verifier.rs:105-291`): advice phase by phase (column order inside a
    phase), one multiplicity per lookup, the products, per lookup its helpers then its
    accumulator, one per trash argument, the limbs. -/
def comPolys (C : Circuit (Fr p)) (h : Honest C N) : List (Polynomial (Fr p)) :=
  (C.cs.phases.flatMap fun ph => (phaseColumns C.cs ph).map h.advice) ++
  (List.range C.cs.lookups.size).map h.mult ++
  (List.range (permSetsOf C)).map h.prod ++
  ((List.range C.cs.lookups.size).zip (helperCountsOf C)).flatMap
    (fun e => (List.range e.2).map (h.helper e.1) ++ [h.acc e.1]) ++
  (List.range C.cs.trashcans.size).map h.trash ++
  h.limbs

/-- **The honest messages at `τ`** (T2's `honestMsgs`): the commitments `[f(τ)]₁` of
    `comPolys`, the evaluation scalars, `[f(τ)]₁` of the multi-open polynomial, the `q_i(x3)`,
    and `[π(τ)]₁` (the verifier's reading order, SPEC §3.2). -/
noncomputable def honestMsgs (h : Honest C N) (τ : Fr p) : List (Msg (Fr p) G₁) :=
  (comPolys C h).map (fun f => Msg.g1 (commit (P := P) τ f)) ++ h.evals.map Msg.fr ++
    [Msg.g1 (commit (P := P) τ h.fPoly)] ++ h.qEvals.map Msg.fr ++
    [Msg.g1 (commit (P := P) τ h.piPoly)]

/-! ### The evaluations and the quotient identity -/

/-- **The true values of the honest polynomials at the key's query points around `z`**, in the
    verifier's reading order (`evalReads`): the committed instance column (its commitment is the
    identity, so its polynomial is `0`), the advice queries, the queries of fixed columns that
    hold no simple selector, the sigma polynomials at `z`, per product set `z_i(z)`, `z_i(ωz)` and
    (but for the last set) `z_i(ω^(−(b+1)) z)`, per lookup `m(z)`, the helpers at `z`, `Z(z)`,
    `Z(ωz)`, and one value per trash argument. Points are the key's `rotateOmega`, which is
    `ω^r·z` under `DomainOk`. -/
noncomputable def evalsAt (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (h : Honest C N) (z : Fr p) : List (Fr p) :=
  let rot := vk.domain.rotateOmega z
  let k := permSets vk
  let last : Rotation := .value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))
  ((vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < committedColumns F)).map
      fun _ => (0 : Fr p)) ++
  vk.cs.adviceQueries.toList.map (fun q => (h.advice q.1.index).eval (rot q.2)) ++
  ((vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map
      fun q => (C.fixedPoly q.1.index).eval (rot q.2)) ++
  (List.range vk.permutation.commitments.size).map (fun j => (C.sigmaPoly j).eval z) ++
  (List.range k).flatMap (fun i =>
      [(h.prod i).eval z, (h.prod i).eval (rot .next)] ++
        (if i + 1 < k then [(h.prod i).eval (rot last)] else [])) ++
  ((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap (fun e =>
      [(h.mult e.1).eval z] ++ (List.range e.2).map (fun j => (h.helper e.1 j).eval z) ++
        [(h.acc e.1).eval z, (h.acc e.1).eval (rot .next)]) ++
  (List.range vk.cs.trashcans.size).map (fun i => (h.trash i).eval z)

/-- The identity values (layer A's `identitiesOf`, M3 to M6) of the honest values at `z`, with
    the challenges `ch` but the evaluation point `z`. -/
noncomputable def idsAt (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (h : Honest C N)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (z : Fr p) :
    Option (List (Option ℕ × Fr p)) :=
  Abstract.Formulas.identitiesOf C.δ vk F inst { ch with x := z } (evalsAt F vk C h z)

/-- `Σ_j y^(m−1−j)·v_j` with `v_j` the identity value `e_j`, multiplied by the fixed polynomial
    of its selector at `z` when it is tagged (a gate is its selector times a selector-free
    polynomial, SPEC §10.2). -/
noncomputable def combined (C : Circuit (Fr p)) (y z : Fr p) (ids : List (Option ℕ × Fr p)) :
    Fr p :=
  ((List.range ids.length).map fun j => y ^ (ids.length - 1 - j) *
    (match ids[j]? with
     | some (some c, e) => (C.fixedPoly c).eval z * e
     | some (none, e) => e
     | none => 0)).sum

/-- `h(z) = Σ_i (z^(n−1))^i · h_i(z)`, the quotient from its limbs (`Lin`, SPEC §3.4). -/
noncomputable def quotEval (n : ℕ) (limbs : List (Polynomial (Fr p))) (z : Fr p) : Fr p :=
  ((List.range limbs.length).map fun i => (z ^ (n - 1)) ^ i * (limbs.getD i 0).eval z).sum

/-- **The quotient identity at `z`**: the identity values compute (no key-data failure), and
    `Σ_j y^(m−1−j)·id_j(z) = (z^n − 1)·h(z)`. -/
def quotientAt (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) (z : Fr p) : Prop :=
  ∃ ids, idsAt F vk C h inst ch z = some ids ∧
    combined C ch.y z ids = (z ^ vk.n - 1) * quotEval vk.n h.limbs z

/-! ### The opening -/

/-- **The linearisation polynomial** at the challenges: `(1 − x^n)·Σ_i (x^(n−1))^i·h_i +
    Σ_c a_c·fixed_c`, with `a_c` the `y`-weighted identity values tagged with `c` (row M7 of
    `Abs.Accepts`); its commitment is the verifier's `Lin` when every commitment is honest. -/
noncomputable def linPoly (F : Features) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) : Polynomial (Fr p) :=
  let ids := (idsAt F vk C h inst ch ch.x).getD []
  let n := vk.n
  ((List.range h.limbs.length).map fun i =>
      Polynomial.C ((1 - ch.x ^ n) * (ch.x ^ (n - 1)) ^ i) * h.limbs.getD i 0).sum +
  ((List.range vk.fixedCommitments.size).map fun c =>
      Polynomial.C (((List.range ids.length).map fun j =>
        match ids[j]? with
        | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
        | _ => 0).sum) * C.fixedPoly c).sum

/-- **The honest polynomial behind a commitment slot** of the key's queries: the honest
    polynomial of its role, `0` for the committed instance column (commitment the identity),
    the circuit's fixed and sigma polynomials, and `lin` for the linearisation commitment. For any
    commitment type `Cm`: the key's model queries (`Unit`) and the verifier's queries (`G₁`). -/
noncomputable def slotPoly {Cm : Type} (C : Circuit (Fr p)) (h : Honest C N)
    (lin : Polynomial (Fr p)) : CommitmentReference (Fr p) Cm → Polynomial (Fr p)
  | .onePiece s _ =>
      match s with
      | .advice _ c => h.advice c
      | .instance_ _ _ => 0
      | .permProduct _ i => h.prod i
      | .lookupM _ l => h.mult l
      | .lookupHelper _ l j => h.helper l j
      | .lookupAcc _ l => h.acc l
      | .trash _ i => h.trash i
      | .fixed c => C.fixedPoly c
      | .sigma i => C.sigmaPoly i
      | .anon _ => 0
  | .linear _ _ _ => lin

/-- **The verifier's grouping of the key's queries at `x`**: `constructIntermediateSets` on the
    model queries (slot and point only), as `pointSetsAt` (`Spec/Schedule.lean`) runs it. `none`
    when a polynomial is queried twice at one point. -/
def honestSets (F : Features) (vk : VerifyingKey (Fr p) G₁) (x : Fr p) :
    Option (List (List (Fr p) × List (CommitmentReference (Fr p) Unit))) :=
  match (constructIntermediateSets CommitmentReference.beq
      ((queryShape vk F).map (modelQuery vk x)).toArray).toOption with
  | none => none
  | some S =>
      let sets := S.2
      let order := MultiPrepare.sortById
        (fun i => ((sets.getD i #[]).size, i)) (List.range sets.size)
      some (order.map fun i =>
        ((sets.getD i #[]).toList,
         (S.1.toList.filter (fun cd => cd.setIndex == i)).map (fun cd => cd.commitment)))

theorem honestSets_length_of_some (F : Features) (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    {S : List (List (Fr p) × List (CommitmentReference (Fr p) Unit))}
    (hS : honestSets F vk x = some S) :
    ∃ S0 : IntermediateSets (Fr p) Unit,
      constructIntermediateSets CommitmentReference.beq
          ((queryShape vk F).map (modelQuery vk x)).toArray = .ok S0 ∧
      S.length = S0.2.size := by
  unfold honestSets at hS
  cases hc : constructIntermediateSets CommitmentReference.beq
      ((queryShape vk F).map (modelQuery vk x)).toArray with
  | error e =>
    simp [hc, Except.toOption] at hS
  | ok S0 =>
    simp only [hc, Except.toOption, Option.some.injEq] at hS
    subst hS
    refine ⟨S0, rfl, ?_⟩
    rw [List.length_map]
    have hp := Midfall.Proofs.sortById_perm
      (fun i => ((S0.2.getD i #[]).size, i)) (List.range S0.2.size)
    rw [hp.length_eq, List.length_range]

/-- **A grouping as layer E's `Grouped`**: set `i` has the points of `pointSets[i]` and the
    polynomials (by `polyOf`) of its members; every claimed value is the true value. -/
noncomputable def groupedOf (polyOf : CommitmentReference (Fr p) Unit → Polynomial (Fr p))
    (S : List (List (Fr p) × List (CommitmentReference (Fr p) Unit))) : Opening.Grouped p where
  m := S.length
  pts i := ((S.getD i.1 ([], [])).1).toFinset
  n i := ((S.getD i.1 ([], [])).2).length
  poly i j := polyOf ((S.getD i.1 ([], [])).2.getD j.1 (modelCom none))
  val i j z := (polyOf ((S.getD i.1 ([], [])).2.getD j.1 (modelCom none))).eval z

/-- **The opening messages are the multi-open polynomials** (layer E's formulas,
    `Opening/Rounds.lean`) of the verifier's grouping `Γ` of the honest claims at `x`, with the
    weights `w1`, `w4` of `x1`, `x4` (cut to 128 bits when the profile says so):
    `u_i = q_i(x3)`, `f = Σ_i x2^i·(q_i − r_i)/Z_{S_i}`, `π = (Fin − v)/(X − x3)`. -/
def OpeningHonest (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (h : Honest C N) (inst : Array (Fr p)) (ch : Challenges (Fr p)) :
    Prop :=
  ∃ S, honestSets F vk ch.x = some S ∧
    let Γ := groupedOf (slotPoly (Cm := Unit) C h (linPoly F vk C h inst ch)) S
    let w1 := Opening.weight F E.field ch.x1
    let w4 := Opening.weight F E.field ch.x4
    h.qEvals = List.ofFn (fun i : Fin Γ.m => (Γ.q w1 i).eval ch.x3) ∧
    h.fPoly = ∑ i : Fin Γ.m, Polynomial.C (ch.x2 ^ (i : ℕ)) *
      Polynomial.divByMonic (Γ.q w1 i - Γ.r w1 i) (Opening.Grouped.vanish (Γ.pts i)) ∧
    h.piPoly = Polynomial.divByMonic
      (Γ.fin w1 w4 h.fPoly - Polynomial.C (Γ.v w1 w4 ch.x2 ch.x3 (fun i => h.qEvals.getD i 0)))
      (Polynomial.X - Polynomial.C ch.x3)

/-! ### The two hypotheses of T2 -/

/-- **Every identity of the protocol holds at the challenges** (T2's `IdentitiesHold`, in the
    form of proposal C11: it also takes `E`, `F`, `vk`).
    * `limbs`: as many limbs as the key reads (`quotientLimbs`).
    * `evals`: the evaluation scalars are the true values at the key's points around `x`.
    * `quotient`: at every point `z` off the domain the quotient identity holds; this is the
      identity `Σ_j y^(m−1−j)·id_j = (X^n − 1)·h` as functions off the domain, so in particular at
      the challenge `x`.
    * `opening`: the opening messages are the multi-open polynomials of the verifier's grouping.
    Satisfiable: by any polynomials satisfying the identity, with the scalars and the opening
    polynomials computed from them (chapter T2 §5). -/
structure IdentitiesHold (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (h : Honest C N) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) : Prop where
  /-- The number of limbs is the key's. -/
  limbs : h.limbs.length = quotientLimbs vk F
  /-- The evaluations are the true values at `x`. -/
  evals : h.evals = evalsAt F vk C h ch.x
  /-- The quotient identity off the domain. -/
  quotient : ∀ z : Fr p, z ^ vk.n ≠ 1 → quotientAt F vk C h inst ch z
  /-- The opening messages are the honest ones. -/
  opening : OpeningHonest E F vk C h inst ch

/-- The LogUp denominators `f_j(x) + β` of the evaluations `evals`, as layer A's
    `lookupDenominators` computes them, are all non-zero (else the Rust verifier panics,
    `logup.rs:460`). -/
def DenominatorsNonzero (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ch : Challenges (Fr p)) (evals : List (Fr p)) : Prop :=
  let e := Abstract.Formulas.splitEvals vk F evals
  let ae := e.advice.toArray
  let fe := (Abstract.Formulas.fixedEvalsOf vk.cs e.fixedRead).toArray
  ∀ ie, Abstract.Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x e.committed = some ie →
  ∀ chunked, vk.cs.lookups.toList.mapM (fun l => (l.chunkByDegree vk.csDegree).toOption) =
      some chunked →
  ∀ ev arg, (ev, arg) ∈ e.lookups.zip chunked →
  ∀ fss, Abstract.Formulas.lookupDenominators ae fe ie.toArray ch.user ch.θ ch.β arg ev.2.1 =
      some fss →
  ∀ fs ∈ fss, ∀ f ∈ fs, f ≠ 0

/-- **The challenges avoid the verifier's own failure points** (T2's `NoFailurePoint`, in the
    form of proposal C11: it also takes `E`, `F`, `vk`, `inst`): `x^n ≠ 1` (else the Lagrange
    values are zero, D13), no LogUp denominator of the honest evaluations is zero (the panic at
    `logup.rs:460`), and `x3` is none of the query points `ω^r·x` (the panic at
    `kzg/mod.rs:479`). Each conjunct fails only on a set of challenges of bounded size. -/
structure NoFailurePoint (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (h : Honest C N) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) : Prop where
  /-- `x` is off the domain. -/
  xOff : ch.x ^ vk.n ≠ 1
  /-- No zero LogUp denominator. -/
  denominators : DenominatorsNonzero F vk inst ch h.evals
  /-- `x3` is no opening point. -/
  x3Fresh : ∀ s ∈ queryShape vk F, ch.x3 ≠ vk.domain.rotateOmega ch.x s.2

end Midfall.Security.Completeness
