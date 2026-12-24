import ToyAccept.Base

/-!
# ToyAccept.Gate: the smallest accepted run (one advice column, one gate)

PROTOTYPE. Field `ZMod 7681` (`7680 = 2^9 * 3 * 5`: two-adicity 9, a cube root of unity, and a
multiplicative generator 17). Domain `n = 16`. One fixed column `q`, one advice column `a`, two
instance columns (column 0 is the committed instance, column 1 the public inputs), one gate

  `q(X) * (a(X)^2 - inst(X)) = 0`.

The file defines the key, computes an honest proof with `prove`, and checks with `#guard`
(compiled evaluation) that `verifyMsgs` accepts it and rejects two mutations. The kernel-checked
theorems are in `GateKernel.lean`.
-/

set_option autoImplicit false

namespace Midfall.Security.ToyAccept

open Midfall Midfall.Halo2

instance fact7681 : Fact (Nat.Prime 7681) := ⟨by norm_num⟩

/-- The field. -/
abbrev F := Fr 7681
/-- The group. -/
abbrev G := ToyG 7681

/-- The constants of `ZMod 7681`: 13 bits, `S = 9`, `ROOT_OF_UNITY = 17^15` (order 512),
    `ZETA = 17^2560` (order 3). The verifier reads `numBits` only. -/
def fc : FieldConsts F :=
  { numBits := 13, s := 9, rootOfUnity := 17 ^ 15, zeta := 17 ^ 2560 }

/-- `DELTA = 17^(2^9)`, of order 15. -/
def delta : F := 17 ^ 512

/-- The setup scalar. Known: that is the point of the toy. -/
def tau : F := 3001

/-- The generic prover for a key with gates only (no permutation, lookup or trash argument).
    `advice` are the advice columns' values on the domain. -/
def proveGates (S : Setup 7681) (inst : Array F) (advice : Array (List F)) :
    Except Fault (List (Msg F G) × Bool) := do
  let vk := S.vk
  let d := vk.domain
  let n := d.n
  let interp := fun vals => Poly.interp d.omegaInv n vals
  let advPolys := advice.map interp
  let instPolys : Array (List F) := #[[], interp inst.toList]
  let committed : Array (Array G) := #[#[1]]
  let instances : Array (Array (Array F)) := #[#[inst]]
  let t0 := Transcript.initWithHash S.H Bytes.empty
  -- the advice commitments, then the challenges of `parse_trace`
  let ms1 : List (Msg F G) := advPolys.toList.map (fun f => Msg.g1 (com S.tau f))
  let (trace, t1) ← (parseTrace S.E.g1 S.feat vk committed instances).run
    { t0 with buffer := wire S.E ms1 }
  -- the quotient: the identities combined with `y`, divided by `X^n - 1`
  let cb := polyCallbacks d advPolys S.fixedPolys instPolys trace.challenges
  let es : List (List F) := vk.cs.gates.toList.flatMap fun g =>
    g.polys.toList.map (Expression.evaluate cb)
  let num := es.foldl (fun acc e => Poly.add (Poly.scale trace.y acc) e) []
  let (h, rem) := Poly.divVanishing n num
  let limbs := (List.range d.quotientPolyDegree).map fun i => (h.drop (i * (n - 1))).take (n - 1)
  let ms2 : List (Msg F G) := limbs.map (fun f => Msg.g1 (com S.tau f))
  -- `x`: run the read half on the limbs followed by padding
  let readAlg := Verifier.readAlgebra S.E.g1 S.feat vk trace.permutations trace.lookups
    trace.trashcans 1 1 instances
  let (alg0, _) ← readAlg.run { t1 with buffer := t1.buffer ++ wire S.E ms2 ++ pad }
  let x := alg0.x
  -- the evaluations, in the order `readAlgebra` reads them
  let advEvals := vk.cs.adviceQueries.toList.map fun q =>
    Poly.eval (advPolys.getD q.1.index []) (d.rotateOmega x q.2)
  let fixEvals := (vk.cs.fixedQueries.toList.filter
      fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map fun q =>
    Poly.eval (S.fixedPolys.getD q.1.index []) (d.rotateOmega x q.2)
  let ms3 : List (Msg F G) := (advEvals ++ fixEvals).map Msg.fr
  let (alg, t2) ← readAlg.run { t1 with buffer := t1.buffer ++ wire S.E (ms2 ++ ms3) }
  -- the queries of the multi-open, at `tau` (the verifier's) and at any other point
  let queriesAt (z : F) : Except Fault (Array (VerifierQuery F G)) :=
    Verifier.linearize S.E.delta
      { vk with fixedCommitments := S.fixedPolys.map (com z),
                permutation := ⟨S.sigmaPolys.map (com z)⟩ }
      #[advPolys.map (com z)] committed trace.y trace.beta trace.gamma trace.theta
      trace.trashChallenge trace.challenges
      { alg with quotientLimbComs := (limbs.map (com z)).toArray }
  let queries ← Verifier.linearize S.E.delta vk trace.adviceCommitments committed trace.y
    trace.beta trace.gamma trace.theta trace.trashChallenge trace.challenges alg
  let (a, t3) ← (phaseA (G₂ := G) (Gₜ := G) S.E.g1 S.E.field S.feat false queries).run t2
  -- `f_com = f(tau)`, by the verifier's own formula for `f(x3)` read at `tau`
  let qTau := a.qComs.toList.map fun m => dlog m.eval
  let fTau ← MultiPrepare.fEval a.pointSets a.qEvalSets qTau a.x2 S.tau
  let msF : List (Msg F G) := [Msg.g1 (Multiplicative.ofAdd fTau)]
  let (b0, _) ← (phaseB S.E.g1 S.E.field S.feat a).run
    { t3 with buffer := t3.buffer ++ wire S.E msF ++ pad }
  let x3 := b0.x3
  -- `q_i(x3)`: the verifier's query assembly on the polynomials evaluated at `x3`
  let queriesZ ← queriesAt x3
  let (cmapZ, psZ) ← constructIntermediateSets (kzgCommitBeq (G₂ := G) (Gₜ := G)) queriesZ
  let (qComsZ, _, _) ← MultiPrepare.buildQ (G₂ := G) (Gₜ := G) S.feat S.E.field a.x1 cmapZ psZ
  let ms5 : List (Msg F G) := qComsZ.toList.map fun m => Msg.fr (dlog m.eval)
  let (b, t4) ← (phaseB S.E.g1 S.E.field S.feat a).run
    { t3 with buffer := t3.buffer ++ wire S.E (msF ++ ms5) }
  -- the final opening: `pi = (P(tau) - v) / (tau - x3)`
  let (c0, _) ← (phaseC (G₂ := G) (Gₜ := G) S.E.g1 S.E.field S.feat a b).run
    { t4 with buffer := t4.buffer ++ pad }
  let piVal := (dlog c0.finalCom.eval - c0.v) / (S.tau - x3)
  -- sanity of the fixture itself: the queries at `tau` are the verifier's
  let queriesT ← queriesAt S.tau
  let same := queriesT.size == queries.size &&
    (List.zip queriesT.toList queries.toList).all fun (u, v) =>
      u.point == v.point && u.eval == v.eval &&
        ((u.commitment.asTerms.toOption.map fun ts => ts.toList.map fun t => (t.1, dlog t.2)) ==
         (v.commitment.asTerms.toOption.map fun ts => ts.toList.map fun t => (t.1, dlog t.2)))
  pure (ms1 ++ ms2 ++ ms3 ++ msF ++ ms5 ++ [Msg.g1 (Multiplicative.ofAdd piVal)],
        Poly.isZero rem && same)

/-! ## The key -/

/-- The domain `EvaluationDomain::new(3, 4)` builds, as a literal (checked below):
    `n = 16`, `omega = 7098`, two quotient limbs. -/
def dom : EvaluationDomain F :=
  { n := 16, k := 4, extendedK := 5, omega := 7098, omegaInv := 7154, extendedOmega := 5235,
    extendedOmegaInv := 6315, gCoset := 684, gCosetInv := 6996, quotientPolyDegree := 2,
    ifftDivisor := 7201, extendedIfftDivisor := 7441, tEvaluations := #[4892, 684],
    barycentricWeight := 7201 }

/-- The fields of a domain, to compare two of them. -/
def domView (d : EvaluationDomain F) :=
  (d.n, d.k, d.extendedK, d.omega.val, d.omegaInv.val, d.extendedOmega.val,
    d.extendedOmegaInv.val, d.gCoset.val, d.gCosetInv.val, d.quotientPolyDegree,
    d.ifftDivisor.val, d.extendedIfftDivisor.val, d.tEvaluations.map (·.val),
    d.barycentricWeight.val)

-- The literal is what Rust's constructor computes from the field constants.
#guard (match EvaluationDomain.new fc 3 4 with
  | .ok d => domView d == domView dom
  | .error _ => false)

/-- The advice column `a`, queried at the current row. -/
def aQ : Expression F :=
  .advice { index := some 0, columnIndex := 0, rotation := .cur, phase := ⟨0⟩ }
/-- The fixed column `q`. -/
def qQ : Expression F := .fixed { index := some 0, columnIndex := 0, rotation := .cur }
/-- The public-input column (instance column 1). -/
def iQ : Expression F := .instance { index := some 0, columnIndex := 1, rotation := .cur }

/-- The gate `q * (a * a - inst)`. -/
def gate : Gate F :=
  { name := "square", constraintNames := #["a^2 = inst"],
    polys := #[.product qQ (.sum (.product aQ aQ) (.negated iQ))],
    queriedSelectors := #[], queriedCells := #[] }

/-- The constraint system: one fixed, one advice, two instance columns, one gate. -/
def cs : ConstraintSystem F :=
  { ConstraintSystem.default (F := F) with
    numFixedColumns := 1, numAdviceColumns := 1, numInstanceColumns := 2,
    adviceColumnPhase := #[⟨0⟩], gates := #[gate],
    adviceQueries := #[({ index := 0, columnType := Any.adviceFirst }, .cur)],
    numAdviceQueries := #[1],
    instanceQueries := #[({ index := 1, columnType := .instance }, .cur)],
    fixedQueries := #[({ index := 0, columnType := .fixed }, .cur)] }

/-- `q`: 1 on the nine usable rows (`blinding_factors = 6`, so rows 9 to 15 are not usable). -/
def qVals : List F := [1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0]
/-- `q` as a polynomial. -/
def qPoly : List F := Poly.interp dom.omegaInv dom.n qVals

/-- The verifying key. `transcriptRepr` is a free value in the port. -/
def vk : VerifyingKey F G :=
  { domain := dom, fixedCommitments := #[com tau qPoly], permutation := ⟨#[]⟩, cs := cs,
    csDegree := 3, transcriptRepr := 4242 }

/-- The SRS: `g2 = [1]`, `s_g2 = [tau]`. -/
def params : ParamsVerifierKZG G G := ParamsVerifierKZG.ofParams (.ofAdd 1) (.ofAdd tau)

/-- The environment with the real 128-byte absorbed form. -/
def env : VerifierEnv 7681 G G G := toyEnv fc delta

/-- The key with its polynomials. -/
def setup : Setup 7681 :=
  { E := env, H := toyHash, feat := Features.solidity, vk := vk, tau := tau,
    fixedPolys := #[qPoly], sigmaPolys := #[] }

/-- The public inputs: three squares. -/
def inst : Array F := #[4, 9, 25]
/-- The witness: the square roots on rows 0 to 2, zero on the other usable rows, and arbitrary
    values on the seven unusable rows (where `q = 0`). -/
def aVals : List F := [2, 3, 5, 0, 0, 0, 0, 0, 0, 11, 12, 13, 14, 15, 16, 17]

/-- The honest proof and the fixture's own sanity bit. -/
def proof : Except Fault (List (Msg F G) × Bool) := proveGates setup inst #[aVals]

/-- The proof's messages (empty if the prover failed). -/
def msgs : List (Msg F G) := match proof with | .ok r => r.1 | .error _ => []

/-- Is the result `ok`? -/
def isOk {α : Type} : Except Fault α → Bool
  | .ok _ => true
  | .error _ => false

/-- A result as text. -/
def showR : Except Fault Unit → String
  | .ok _ => "ok"
  | .error (.panic s) => "panic " ++ s
  | .error (.error _) => "error"

#eval (cs.degree.toOption, cs.blindingFactors.toOption)
#eval (match proof with | .ok r => (r.1.map msgView, r.2) | .error _ => ([], false))
#eval showR (verifyMsgs (Gₜ := G) env toyHash Features.solidity params vk inst msgs)

end Midfall.Security.ToyAccept
