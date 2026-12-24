import MidfallSecurity.Witness.Gate

/-!
# Witness.Full: a gate, a copy constraint, a lookup and a trash argument

Moved from `security-prototypes/toy-accept/Full.lean` (kept there). Same field (`ZMod 7681`), same domain (`n = 16`) as `Gate.lean`. The circuit:

* advice columns `a`, `b`; fixed columns `q` (gate switch), `T` (lookup table), `qt` (trash
  selector); the committed instance column and one public-input column;
* gate `q * (a^2 - inst) = 0`;
* permutation argument on `[a, b]` with one copy constraint, cell `(a, 1)` equal to cell
  `(b, 0)`; `cs_degree = 3`, so one column per chunk and two product polynomials (the second
  one exercises the link identity `l_0 * (z_1 - z_0(omega^last X))`);
* one LogUp lookup: every `a` on an active row is in the table `T` (selector the constant 1);
* one trash argument: `b * (b - 3) = 0` where `qt = 1`.

`proveFull` is the general fixture. It never restates an identity: the numerator of the
quotient is obtained by running the verifier's own `partiallyEvaluateIdentities` on the
polynomials' evaluations at 64 points of a coset, and the quotient is interpolated from
`N(z) / (z^n - 1)`. The fixture's sanity bit says that the interpolant has degree below
`2 (n - 1)`, which (the numerator has degree at most `3 (n - 1) = 45 < 64`) is equivalent to
"the combined identity is divisible by `X^n - 1`", that is, the identities hold on the domain.
-/

set_option autoImplicit false

namespace Midfall.Security.Witness

open Midfall Midfall.Halo2

/-- What the prover holds: the advice columns, and the argument polynomials' value tables as
    functions of the challenges they depend on. -/
structure Tables where
  /-- advice columns, values on the domain -/
  advice : Array (List F)
  /-- per lookup: the multiplicities -/
  lookupM : List (List F)
  /-- from `beta`, `gamma`: per column chunk, the permutation product -/
  permZ : F → F → List (List F)
  /-- from `theta`, `beta`: per lookup, the helpers and the accumulator -/
  lookupHZ : F → F → List (List (List F) × List F)
  /-- from the trash challenge: per trash argument, the trash polynomial -/
  trash : F → List (List F)

/-- The general test prover. Returns the messages and a sanity bit (the identities hold on the
    domain, and the fixture's queries at `tau` are the verifier's). -/
def proveFull (S : Setup 7681) (inst : Array F) (W : Tables) (forge : Bool := false) :
    Except Fault (List (Msg F G) × Bool) := do
  let vk := S.vk
  let d := vk.domain
  let n := d.n
  let interp := fun vals => Poly.interp d.omegaInv n vals
  let cm := fun (f : List F) => (Msg.g1 (com S.tau f) : Msg F G)
  let advPolys := W.advice.map interp
  let instPolys : Array (List F) := #[[], interp inst.toList]
  let committed : Array (Array G) := #[#[1]]
  let instances : Array (Array (Array F)) := #[#[inst]]
  let t0 := Transcript.initWithHash S.H Bytes.empty
  let parse := parseTrace S.E.g1 S.feat vk committed instances
  -- `parse_trace`, three passes: each pass has more real messages and gives more challenges
  let ms1 := advPolys.toList.map cm
  let mPolys := W.lookupM.map interp
  let msM := mPolys.map cm
  let (tr1, _) ← parse.run { t0 with buffer := wire S.E (ms1 ++ msM) ++ pad }
  let zPolys := (W.permZ tr1.beta tr1.gamma).map interp
  let hzPolys := (W.lookupHZ tr1.theta tr1.beta).map fun hz => (hz.1.map interp, interp hz.2)
  let msP := zPolys.map cm
  let msL := hzPolys.flatMap fun hz => hz.1.map cm ++ [cm hz.2]
  let (tr2, _) ← parse.run { t0 with buffer := wire S.E (ms1 ++ msM ++ msP ++ msL) ++ pad }
  let trashPolys := (W.trash tr2.trashChallenge).map interp
  let msT := trashPolys.map cm
  let round1 := ms1 ++ msM ++ msP ++ msL ++ msT
  let (trace, t1) ← parse.run { t0 with buffer := wire S.E round1 }
  -- every evaluation the verifier reads or computes, at an arbitrary point `z`
  let bf ← vk.cs.blindingFactors
  let lastRot : Rotation := Rotation.value (Permutation.negI32 (Permutation.asI32 (bf + 1)))
  let ev := fun (f : List F) (z : F) => Poly.eval f z
  let advE := fun (z : F) => vk.cs.adviceQueries.map fun q =>
    ev (advPolys.getD q.1.index []) (d.rotateOmega z q.2)
  let fixE := fun (z : F) => vk.cs.fixedQueries.map fun q =>
    ev (S.fixedPolys.getD q.1.index []) (d.rotateOmega z q.2)
  let insE := fun (z : F) => vk.cs.instanceQueries.map fun q =>
    ev (instPolys.getD q.1.index []) (d.rotateOmega z q.2)
  let sigE := fun (z : F) => S.sigmaPolys.map (ev · z)
  let nSets := zPolys.length
  let setE := fun (z : F) => ((List.zip (List.range nSets) zPolys).map fun (i, f) =>
    ({ permutationProductEval := ev f z
       permutationProductNextEval := ev f (d.rotateOmega z .next)
       permutationProductLastEval :=
         if i < nSets - 1 then some (ev f (d.rotateOmega z lastRot)) else none } :
      Permutation.SetEvaluated F)).toArray
  let lkE := fun (z : F) => ((List.zip mPolys hzPolys).map fun (m, hz) =>
    ({ multiplicitiesEval := ev m z
       helperEvals := (hz.1.map (ev · z)).toArray
       accumulatorEval := ev hz.2 z
       accumulatorNextEval := ev hz.2 (d.rotateOmega z .next) } : Logup.Evals F)).toArray
  let trE := fun (z : F) => (trashPolys.map fun f => ({ trashEval := ev f z } : Trash.Eval F)).toArray
  -- the combined identity at `z`, by the verifier's own evaluator
  let numAt := fun (z : F) => do
    let es ← partiallyEvaluateIdentities S.E.delta vk (fixE z) #[insE z] #[advE z] #[setE z]
      #[lkE z] #[trE z] ⟨sigE z⟩ z (z ^ n) trace.beta trace.gamma trace.theta
      trace.trashChallenge trace.challenges
    pure (es.toList.foldl (fun acc e => acc * trace.y + e.2) 0, es.toList.all (·.1.isNone))
  -- the quotient, interpolated on the coset `17 * <w64>`
  let w64 : F := S.E.field.rootOfUnity ^ (2 ^ (S.E.field.s - 6))
  let shift : F := 17
  let hVals ← (List.range 64).mapM fun i => do
    let z := shift * w64 ^ i
    let (nz, _) ← numAt z
    pure (nz / (z ^ n - 1))
  let allNone ← (numAt shift).map (·.2)
  let hShifted := Poly.interp w64⁻¹ 64 hVals
  let h := (List.zip (List.range 64) hShifted).map fun (j, c) => c / shift ^ j
  let degOk := Poly.isZero (h.drop (d.quotientPolyDegree * (n - 1)))
  let limbs := (List.range d.quotientPolyDegree).map fun i => (h.drop (i * (n - 1))).take (n - 1)
  let ms2 := limbs.map cm
  -- `x`
  let readAlg := Verifier.readAlgebra S.E.g1 S.feat vk trace.permutations trace.lookups
    trace.trashcans 1 1 instances
  let (alg0, _) ← readAlg.run { t1 with buffer := t1.buffer ++ wire S.E ms2 ++ pad }
  let x := alg0.x
  -- the evaluations, in the order `readAlgebra` reads them
  let fixMsg := (List.zip vk.cs.fixedQueries.toList (fixE x).toList).filterMap fun (q, e) =>
    if vk.cs.hasSimpleSelectorCol q.1.index then none else some e
  let ms3 : List (Msg F G) := ((advE x).toList ++ fixMsg ++ (sigE x).toList ++
    ((setE x).toList.flatMap fun s => [s.permutationProductEval, s.permutationProductNextEval] ++
      s.permutationProductLastEval.toList) ++
    ((lkE x).toList.flatMap fun l => [l.multiplicitiesEval] ++ l.helperEvals.toList ++
      [l.accumulatorEval, l.accumulatorNextEval]) ++
    ((trE x).toList.map (·.trashEval))).map Msg.fr
  let (alg, t2) ← readAlg.run { t1 with buffer := t1.buffer ++ wire S.E (ms2 ++ ms3) }
  -- the multi-open's queries with every commitment taken at `z`
  let queriesAt (z : F) : Except Fault (Array (VerifierQuery F G)) :=
    Verifier.linearize S.E.delta
      { vk with fixedCommitments := S.fixedPolys.map (com z),
                permutation := ⟨S.sigmaPolys.map (com z)⟩ }
      #[advPolys.map (com z)] committed trace.y trace.beta trace.gamma trace.theta
      trace.trashChallenge trace.challenges
      { alg with
          quotientLimbComs := (limbs.map (com z)).toArray
          permutationsEvaluated := alg.permutationsEvaluated.map fun e =>
            { e with coms := ⟨(zPolys.map (com z)).toArray⟩ }
          lookupsEvaluated := alg.lookupsEvaluated.map fun row =>
            ((List.zip row.toList (List.zip mPolys hzPolys)).map fun (e, m, hz) =>
              { e with committed := { multiplicities := com z m
                                      helperPolys := (hz.1.map (com z)).toArray
                                      accumulator := com z hz.2 } }).toArray
          trashcansEvaluated := alg.trashcansEvaluated.map fun row =>
            ((List.zip row.toList trashPolys).map fun (e, f) =>
              { e with committed := ⟨com z f⟩ }).toArray }
  let queries ← Verifier.linearize S.E.delta vk trace.adviceCommitments committed trace.y
    trace.beta trace.gamma trace.theta trace.trashChallenge trace.challenges alg
  let (a, t3) ← (phaseA (G₂ := G) (Gₜ := G) S.E.g1 S.E.field S.feat false queries).run t2
  -- `f(z) = sum_i x2^i (q_i(z) - r_i(z)) / Z_i(z)`, by the verifier's own formula for `f(x3)`
  let fAt (z : F) : Except Fault F := do
    let qs ← queriesAt z
    let (cmapZ, psZ) ← constructIntermediateSets (kzgCommitBeq (G₂ := G) (Gₜ := G)) qs
    let (qc, qe, ps) ← MultiPrepare.buildQ (G₂ := G) (Gₜ := G) S.feat S.E.field a.x1 cmapZ psZ
    MultiPrepare.fEval ps qe (qc.toList.map fun m => dlog m.eval) a.x2 z
  -- honest: interpolate `f` on the coset (it has degree below 16 when the evaluations are
  -- true and the identities hold) and commit to the interpolant.
  -- forge: `f_com = f(tau)` from the trapdoor, whatever the evaluations are.
  let fVals ← if forge then pure [] else (List.range 64).mapM fun i => fAt (shift * w64 ^ i)
  let fPoly := (List.zip (List.range 64) (Poly.interp w64⁻¹ 64 fVals)).map fun (j, c) =>
    c / shift ^ j
  let fDegOk := Poly.isZero (fPoly.drop n)
  let fTau ← if forge then fAt S.tau else pure (Poly.eval fPoly S.tau)
  let msF : List (Msg F G) := [Msg.g1 (Multiplicative.ofAdd fTau)]
  let (b0, _) ← (phaseB S.E.g1 S.E.field S.feat a).run
    { t3 with buffer := t3.buffer ++ wire S.E msF ++ pad }
  let x3 := b0.x3
  let queriesZ ← queriesAt x3
  let (cmapZ, psZ) ← constructIntermediateSets (kzgCommitBeq (G₂ := G) (Gₜ := G)) queriesZ
  let (qComsZ, _, _) ← MultiPrepare.buildQ (G₂ := G) (Gₜ := G) S.feat S.E.field a.x1 cmapZ psZ
  let ms5 : List (Msg F G) := qComsZ.toList.map fun m => Msg.fr (dlog m.eval)
  let (b, t4) ← (phaseB S.E.g1 S.E.field S.feat a).run
    { t3 with buffer := t3.buffer ++ wire S.E (msF ++ ms5) }
  let (c0, _) ← (phaseC (G₂ := G) (Gₜ := G) S.E.g1 S.E.field S.feat a b).run
    { t4 with buffer := t4.buffer ++ pad }
  -- honest: `pi` is the commitment of `(P(X) - P(x3)) / (X - x3)`, where `P` is the final
  -- combination; its value at `tau` is `(P(tau) - P(x3)) / (tau - x3)`. `P(x3)` is the
  -- verifier's `v` formula with the committed `f`'s own value at `x3`.
  -- forge: `v` itself in place of `P(x3)`, which satisfies the pairing equation by construction.
  let pX3 ← if forge then pure c0.v else
    MultiPrepare.vCalc S.feat S.E.field (qComsZ.toList.map fun m => dlog m.eval)
      (Poly.eval fPoly x3) c0.x4
  let piVal := (dlog c0.finalCom.eval - pX3) / (S.tau - x3)
  let queriesT ← queriesAt S.tau
  let same := queriesT.size == queries.size &&
    (List.zip queriesT.toList queries.toList).all fun (u, v) =>
      u.point == v.point && u.eval == v.eval &&
        ((u.commitment.asTerms.toOption.map fun ts => ts.toList.map fun t => (t.1, dlog t.2)) ==
         (v.commitment.asTerms.toOption.map fun ts => ts.toList.map fun t => (t.1, dlog t.2)))
  pure (round1 ++ ms2 ++ ms3 ++ msF ++ ms5 ++ [Msg.g1 (Multiplicative.ofAdd piVal)],
        degOk && allNone && same && (forge || (fDegOk && pX3 == c0.v)))

/-! ## The circuit -/

/-- The advice column `b`. -/
def bQ : Expression F :=
  .advice { index := some 1, columnIndex := 1, rotation := .cur, phase := ⟨0⟩ }
/-- The table column `T`. -/
def tQ : Expression F := .fixed { index := some 1, columnIndex := 1, rotation := .cur }
/-- The trash selector `qt`. -/
def qtQ : Expression F := .fixed { index := some 2, columnIndex := 2, rotation := .cur }

/-- An advice column of the first phase. -/
def advCol (i : Nat) : Column := { index := i, columnType := Any.adviceFirst }
/-- A fixed column. -/
def fixCol (i : Nat) : Column := { index := i, columnType := .fixed }

/-- The constraint system. `sel` selects which arguments are present, so that the same file
    gives the gate + permutation, gate + lookup and gate + trash keys. -/
def csWith (perm lookup trash : Bool) : ConstraintSystem F :=
  { ConstraintSystem.default (F := F) with
    numFixedColumns := 3, numAdviceColumns := 2, numInstanceColumns := 2,
    adviceColumnPhase := #[⟨0⟩, ⟨0⟩], gates := #[gate],
    adviceQueries := #[(advCol 0, .cur), (advCol 1, .cur)],
    numAdviceQueries := #[1, 1],
    instanceQueries := #[({ index := 1, columnType := .instance }, .cur)],
    fixedQueries := #[(fixCol 0, .cur), (fixCol 1, .cur), (fixCol 2, .cur)],
    permutation := { columns := if perm then #[advCol 0, advCol 1] else #[] },
    lookups := if lookup then
      #[{ name := "a in T", selector := .constant 1, inputExpressions := #[#[aQ]],
          tableExpressions := #[tQ] }] else #[],
    trashcans := if trash then
      #[{ name := "b in {0,3}", selector := qtQ,
          constraintExpressions := #[.product bQ (.sum bQ (.constant (-3)))] }] else #[] }

/-- The full constraint system. -/
def csFull : ConstraintSystem F := csWith true true true


/-- The last usable row is `u - 1`; `l_last` is row `u = n - (blinding_factors + 1)`. -/
def uOf (cs : ConstraintSystem F) : Nat := 16 - ((cs.blindingFactors.toOption.getD 0) + 1)

/-- `q` for a constraint system: 1 on the usable rows. -/
def qValsOf (cs : ConstraintSystem F) : List F :=
  (List.range 16).map fun r => if r < uOf cs then 1 else 0
/-- The table: `0, 2, 3, 5`, then ones. -/
def tVals : List F := [0, 2, 3, 5, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
/-- The trash selector: on for rows 0 to 2. -/
def qtVals : List F := [1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `omega^r`. -/
def omegaPow (r : Nat) : F := dom.omega ^ r

/-- The permutation polynomials' values: the identity `delta^c * omega^r`, with the cells
    `(a, 1)` and `(b, 0)` exchanged. -/
def sigmaVals : List (List F) :=
  [ (List.range 16).map fun r => if r = 1 then delta * omegaPow 0 else omegaPow r,
    (List.range 16).map fun r => if r = 0 then omegaPow 1 else delta * omegaPow r ]

/-- The advice column `a`: the square roots, zeros on the other usable rows, then arbitrary
    values from row `u` on. `third` is the value on row 2 (5 for a valid witness). -/
def aOf (u : Nat) (third : F := 5) : List F :=
  (List.range 16).map fun r =>
    if r = 0 then 2 else if r = 1 then 3 else if r = 2 then third
    else if r < u then 0 else ((4 + r : Nat) : F)
/-- The advice column `b`: `b_0 = a_1`, rows 0 to 2 in `{0, 3}`, then arbitrary values. -/
def bFull : List F := [3, 0, 3, 4, 5, 6, 7, 21, 22, 23, 24, 25, 26, 27, 28, 29]

/-- The multiplicity of each table row among the `a` of the active rows. -/
def mValsOf (cs : ConstraintSystem F) (third : F := 5) : List F :=
  let act := (aOf (uOf cs) third).take (uOf cs)
  (List.range 16).map fun r =>
    if r < uOf cs ∧ (tVals.take r).all (· != tVals.getD r 0) then
      ((act.filter (· == tVals.getD r 0)).length : F)
    else 0

/-- The witness tables for a constraint system built by `csWith`. -/
def tablesOf (perm lookup trash : Bool) (third : F := 5) : Tables :=
  let cs := csWith perm lookup trash
  let u := uOf cs
  let aFull := aOf u third
  { advice := #[aFull, bFull]
    lookupM := if lookup then [mValsOf cs third] else []
    permZ := fun beta gamma =>
      if perm then
        ((List.zip (List.range 2) (List.zip [aFull, bFull] sigmaVals)).foldl
          (fun (st : F × List (List F)) (i, v, s) =>
            let zs := (List.range u).foldl (fun (acc : List F) r =>
              acc ++ [acc.getLastD 0 * (v.getD r 0 + beta * delta ^ i * omegaPow r + gamma) /
                (v.getD r 0 + beta * s.getD r 0 + gamma)]) [st.1]
            (zs.getLastD 0, st.2 ++ [zs ++ List.replicate (16 - u - 1) 0]))
          (1, [])).2
      else []
    lookupHZ := fun _theta beta =>
      if lookup then
        let h := aFull.map fun v => (v + beta)⁻¹
        let m := mValsOf cs third
        let zs := (List.range u).foldl (fun (acc : List F) r =>
          acc ++ [acc.getLastD 0 + h.getD r 0 - m.getD r 0 / (tVals.getD r 0 + beta)]) [0]
        [([h], zs ++ List.replicate (16 - u - 1) 0)]
      else []
    trash := fun _ =>
      if trash then
        [(List.zip bFull qtVals).map fun (b, qt) => if qt = 1 then 0 else b * (b - 3) / (1 - qt)]
      else [] }

/-- The key and its polynomials for a choice of arguments. -/
def setupOf (perm lookup trash : Bool) : Setup 7681 :=
  let cs := csWith perm lookup trash
  let fixed : Array (List F) :=
    #[qValsOf cs, tVals, qtVals].map (Poly.interp dom.omegaInv dom.n)
  let sigmas : Array (List F) :=
    if perm then (sigmaVals.map (Poly.interp dom.omegaInv dom.n)).toArray else #[]
  { E := env, H := toyHash, feat := Features.solidity, tau := tau,
    fixedPolys := fixed, sigmaPolys := sigmas,
    vk := { domain := dom, fixedCommitments := fixed.map (com tau),
            permutation := ⟨sigmas.map (com tau)⟩, cs := cs, csDegree := 3,
            transcriptRepr := 4242 } }

/-- Prove and verify one configuration: (degree, blinding factors, number of messages, sanity,
    verdict). `third` is the witness value on row 2 (5 is valid; anything else breaks the gate
    on that row). `forge` uses the trapdoor for the two opening commitments. -/
def runOf (perm lookup trash : Bool) (third : F := 5) (forge : Bool := false) :=
  let S := setupOf perm lookup trash
  match proveFull S inst (tablesOf perm lookup trash third) forge with
  | .ok r => (S.vk.cs.degree.toOption, S.vk.cs.blindingFactors.toOption, r.1.length, r.2,
      showR (verifyMsgs (Gₜ := G) env toyHash Features.solidity params S.vk inst r.1))
  | .error (.panic s) => (none, none, 0, false, "prover panic " ++ s)
  | .error _ => (none, none, 0, false, "prover error")

/-- The messages the fixture computes for one configuration (empty if it fails). -/
def msgsOf (perm lookup trash : Bool) (third : F := 5) (forge : Bool := false) :
    List (Msg F G) :=
  match proveFull (setupOf perm lookup trash) inst (tablesOf perm lookup trash third) forge with
  | .ok r => r.1
  | .error _ => []

/-- The verdict on one configuration's messages. -/
def verdictOf (perm lookup trash : Bool) (third : F := 5) (forge : Bool := false) :
    Except Fault Unit :=
  verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf perm lookup trash).vk inst
    (msgsOf perm lookup trash third forge)

/-- A false statement for the gate `a² = inst`: 17 generates the units of `ZMod 7681`, so it is
    not a square and no advice value satisfies the gate on row 2. -/
def instFalse : Array F := #[4, 9, 17]

/-- The forged messages for `instFalse`: the fixture with the trapdoor openings. -/
def msgsForged : List (Msg F G) :=
  match proveFull (setupOf true true true) instFalse (tablesOf true true true) true with
  | .ok r => r.1
  | .error _ => []

end Midfall.Security.Witness
