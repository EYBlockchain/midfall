import Corpus
import Midfall.Proofs.Algebra.Stages.OpeningRel

/-!
# OpeningWords: the relations of the opening section as lists of words, and running its code

## Purpose
What `StageOpeningCode.lean` (toy group) and `StageOpeningTrace.lean` (a recorded proof on the real
curve) share. For any type of points with a codec.

## Main definitions
* `Facts`: a relation of `OpeningRel.lean` as a list of slots with their words.
* `storeOf`: a store with these words and a different large word in every other slot.
* `runBlock`: the conclusion of `RefinesIn`, computed: the outcome, the variables, the output
  relation, no other slot changed.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
`Midfall/Proofs/Algebra/Stages/OpeningRel.lean`, `Scope.lean`.
-/

set_option autoImplicit false

namespace Midfall.Corpus.OpeningCode

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Reference
open Midfall.Ir (Ctx Oracle Precompiles Store Slot Vars ACode RegionName Res semL look dataIx
  siSig evalTab lowIx)
open Midfall.Gen (Plan comRef evalRef g1Bytes VkSlot)
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Proofs (rotPoint)

/-! ### Relations as lists of words -/

/-- Words at slots `region[index]`. -/
abbrev Facts := List ((RegionName × Nat) × U256)

section Rel
variable {G : Type} [One G] (g1 : G1Codec G)

omit [One G] in
/-- `RepPt`. -/
def ptF (reg : RegionName) (i : Nat) (Q : G) : Facts :=
  (List.range 4).map fun j => ((reg, i + j), ptWord g1 Q j)

/-- A word of `data`. -/
def dF (i : Nat) (v : Fr r) : Facts := [((.data, i), wd v)]

/-- A store with the given words and a different word in every other slot. A region is hashed by
    its printed name. -/
def storeOf (fs : Facts) : Store :=
  let m : Std.HashMap (String × Nat) U256 :=
    fs.foldl (fun m ((q, i), v) => m.insert (toString q, i) v) {}
  fun
  | .mem q i => m.getD (toString q, i)
      (BitVec.ofNat 256 (((toString q).hash.toNat + 1) * 2 ^ 180 + (i + 1) * 0x9e3779b97f4a7c15))
  | .var _ => 0

/-- The store has the words. -/
def holds (fs : Facts) (σ : Store) : Bool := fs.all fun ((q, i), v) => σ (.mem q i) == v

/-- A slot is given two different words: the relation has no model. -/
def conflict (fs : Facts) : Bool := !holds fs (storeOf fs)

variable (p : Plan) (vk : VerifyingKey (Fr r) G) (a : OpenArg G)

/-- `RepReads`, without the calldata. -/
def readsF : Facts :=
  let rd := a.1
  let P := p.protocol
  (P.commitments.flatMap fun c => match comRef p.layout P (some c) with
    | .point ad => ptF g1 .data (datIx p ad) (rd.ptNamed P (.com c))
    | _ => []) ++
  ((List.range P.limbs).flatMap fun i =>
    ptF g1 .data (datIx p (p.layout.quotientLimbBase + g1Bytes * i)) (rd.ptNamed P (.limb i))) ++
  ptF g1 .data (slotIx p .fCom) (rd.ptNamed P .fCom) ++ ptF g1 .data (slotIx p .pi) (rd.ptNamed P .pi) ++
  ((List.range P.evals.length).flatMap fun i => dF (datIx p (p.evalPtr i)) (rd.evals.getD i 0)) ++
  ((List.range p.layout.userChallenges).flatMap fun i => dF i (rd.user.getD i 0)) ++
  dF (slotIx p .theta) rd.theta ++ dF (slotIx p .beta) rd.beta ++ dF (slotIx p .gamma) rd.gamma ++
  dF (slotIx p .trash) rd.trash ++ dF (slotIx p .y) rd.y ++ dF (slotIx p .x) rd.x ++
  dF (slotIx p .x1) rd.x1 ++ dF (slotIx p .x2) rd.x2 ++ dF (slotIx p .x3) rd.x3 ++
  dF (slotIx p .x4) rd.x4 ++
  [((.data, datIx p (p.layout.window .qEvalCptr)), BitVec.ofNat 256 p.layout.qEvalsCptr)]

/-- `RepOpenKey`. -/
def keyF (g : G) : Facts :=
  [((.vk, VkSlot.word .omega), wd vk.domain.omega),
   ((.vk, VkSlot.word .omegaInv), wd vk.domain.omegaInv)] ++ ptF g1 .vk (VkSlot.word .g1) g ++
  ((List.range p.protocol.fixedColumns).flatMap fun i =>
    ptF g1 .vk (vkIx p (p.fixedCom i)) (vk.fixedCommitments.getD i 1)) ++
  (List.range p.protocol.permColumns).flatMap fun i =>
    ptF g1 .vk (vkIx p (p.layout.permCommsBase p.protocol.permColumns + g1Bytes * i))
      (vk.permutation.commitments.getD i 1)

/-- The buckets. -/
def bucketsF : Facts :=
  (List.range p.protocol.selectors.length).map fun j => ((.sel, j), wd (a.2.1.buckets.getD j 0))

/-- `RepOpenIn`. -/
def openInF (g : G) : Facts :=
  readsF g1 p a ++ keyF g1 p vk g ++ dF (slotIx p .quotientEval) a.2.1.eval ++ bucketsF p a ++
    dF (slotIx p .quotient) a.2.2.1 ++ dF (slotIx p .quotient + 1) a.2.2.2

/-- `RepRots`. -/
def rotsF : Facts :=
  p.opening.distinctRots.zipIdx.flatMap fun (i, k) =>
    dF (p.opening.ix .rotPoints + k) (rotPoint vk a.1.x i)

/-- `RepX1`. -/
def x1F : Facts :=
  (List.range p.opening.x1Count).flatMap fun i =>
    dF (p.opening.ix .x1Powers + i) (powT (cutT p) a.1.x1 i)

/-- `RepSetEval`. -/
def setEvalF (s : Nat) (S : Gen.PointSet) : Facts :=
  (setEvalT p a.1 a.2.1 S).zipIdx.flatMap fun (v, k) =>
    dF (p.opening.ix .qEvalSet + p.opening.evalOff s + k) v

/-- `RepSetEvals`. -/
def setEvalsF : Facts := p.sets.zipIdx.flatMap fun (S, s) => setEvalF p a s S

/-- `RepFinal`. -/
def finalF (b : G × Fr r) : Facts := ptF g1 .data (p.opening.ix .finalCom) b.1 ++ dF (p.opening.ix .v) b.2

/-- `RepPair`. -/
def pairF (k : PairIn G) : Facts :=
  ptF g1 .data (p.opening.ix .pairingLhs) k.lhs ++ ptF g1 .data (p.opening.ix .pairingRhs) k.rhs

/-- `RepFEvalIn`, without the calldata. -/
def fEvalInF : Facts :=
  dF (p.opening.ix .x2) a.1.x2 ++ dF (p.opening.ix .x3) a.1.x3 ++
    [((.data, p.opening.ix .qEvalCptr), BitVec.ofNat 256 p.layout.qEvalsCptr)] ++ rotsF p vk a ++
    setEvalsF p a

/-- `RepPairIn`. -/
def pairInF (g : G) (b : (G × Fr r) × (G × Fr r)) : Facts :=
  finalF g1 p b.1 ++ ptF g1 .data (p.opening.ix .pi) b.2.1 ++ dF (p.opening.ix .x3) b.2.2 ++
    ptF g1 .vk (VkSlot.word .g1) g

/-- `RepAcc`. -/
def accF : Option (G × G) → Facts
  | none => []
  | some (L, R) => ptF g1 .data (slotIx p .accLhs) L ++ ptF g1 .data (slotIx p .accRhs) R

end Rel

/-! ### The slots written -/

section Zones
variable (p : Plan)

/-- Blocks of slots: region, first word, number of words. -/
abbrev Zone := List (RegionName × Nat × Nat)

/-- The slot is in the zone. -/
def inZ (z : Zone) (q : RegionName) (i : Nat) : Bool := z.any fun (q', b, n) => q == q' && b ≤ i && i < b + n

/-- `rotationsW`. -/
def rotationsZ : Zone := [(.data, p.opening.ix .rotPoints, p.opening.distinctRots.length)]
/-- `x1PowersW`. -/
def x1PowersZ : Zone := [(.data, p.opening.ix .x1Powers, max 1 p.opening.x1Count)]
/-- `evalSetW`. -/
def evalSetZ (s : Nat) (S : Midfall.Ir.OpeningSet) : Zone :=
  (.data, p.opening.ix .qEvalSet + p.opening.evalOff s, S.rots.length) ::
    if S.rolled then [(evalTab s, 0, S.refs.length)] else []
/-- `evalSetsW`. -/
def evalSetsZ : Zone := p.opening.sets.zipIdx.flatMap fun (S, s) => evalSetZ p s S
/-- `fEvalW`. -/
def fEvalZ : Zone := [(.data, p.opening.ix .fEval, 1), (.fr, 0, 1000000)]
/-- `finalMsmW`. -/
def finalMsmZ : Zone :=
  [(.msm, 0, 5 * p.opening.msmTerms), (.data, p.opening.ix .finalCom, 4), (.data, p.opening.ix .v, 1)]
/-- `pairingInputsW`. -/
def pairingInputsZ : Zone :=
  [(.pcs, 0, 9), (.data, p.opening.ix .pairingLhs, 4), (.data, p.opening.ix .pairingRhs, 4)]
/-- `openingW`. -/
def openingZ : Zone :=
  rotationsZ p ++ x1PowersZ p ++ evalSetsZ p ++ fEvalZ p ++ finalMsmZ p ++ pairingInputsZ p
/-- `batchW`. -/
def batchZ : Zone := if p.acc.isSome then
  [(.bat, lowIx p.layout.low p.layout.pairingBatchStart, 17), (.data, p.opening.ix .pairingLhs, 4),
    (.data, p.opening.ix .pairingRhs, 4)] else []

/-- The slots looked at for a frame: every region of the map, further than the section writes. -/
def watched : List (RegionName × Nat) :=
  let top := p.opening.ix .rotPoints + 600 + p.protocol.evals.length + 4 * p.protocol.points.length
  let b := lowIx p.layout.low p.layout.pairingBatchStart
  let row (q : RegionName) (n : Nat) := (List.range n).map fun i => (q, i)
  row .data top ++ row .vk (60 + 4 * (p.protocol.fixedColumns + p.protocol.permColumns)) ++
    row .sel 80 ++ row .msm (5 * p.opening.msmTerms + 40) ++ row .pcs 40 ++ row .bat (b + 60) ++
    row .pair (b + 120) ++ row .fr 20 ++ (List.range 8).flatMap (fun s => row (evalTab s) 120) ++
    ([.inv, .tr, .numer, .spow, .stack, .out, .acc, .fmp] : List RegionName).flatMap
      fun q => row q 40

end Zones

/-! ### Running -/

/-- The helper functions of the section and of the verdict. -/
def ctx (p : Plan) : Ctx := ⟨Midfall.Ir.Layout.ofRegions [] none rfl,
  [siSig p.invFrame, (Midfall.Ir.ecPairingPF p.pairing 0 0 0).sig]⟩

/-- The environment: the calldata has the evaluations at `x3` in their place. -/
def envOf {G : Type} (p : Plan) (a : OpenArg G) (H : Hash) : ExecEnv :=
  callEnv {} H 0 ⟨(List.replicate p.layout.qEvalsCptr (0xa5 : UInt8)).toArray ++
    (a.1.qEvals.flatMap fun v => (natToBytesBE v.val 32).data.toList).toArray⟩

/-- The variables at a cut. -/
def V₀ : Vars := [("success", 1), ("r", rW), ("vk", 0x1234)]

/-- **The conclusion of `RefinesIn`**: from the words `inp`, the code `code` ends with the same
    variables, the words `out`, and changes only slots of the zone; or rejects if `out` is `none`.
    The names of what is false. -/
def runBlock {G : Type} (p : Plan) (a : OpenArg G) (H : Hash) (name : String) (inp : Facts) (out : Option Facts) (z : Zone)
    (code : List ACode) (Pc : Precompiles) : List String :=
  let σ := storeOf inp
  (if conflict inp then [name ++ ": the input relation has no model"] else []) ++
  match semL (ctx p) (envOf p a H) (Oracle.ordinary Pc) code V₀ σ, out with
  | .next V σ', some o =>
      (if V == V₀ then [] else [name ++ ": variables"]) ++
      (if holds o σ' then [] else [name ++ ": result"]) ++
      (if σ' Midfall.Ir.ghost == σ Midfall.Ir.ghost &&
          (watched p).all fun (q, i) => inZ z q i || σ' (.mem q i) == σ (.mem q i) then []
        else [name ++ ": frame"])
  | .reject, none => []
  | .next .., none => [name ++ ": should reject"]
  | .reject, some _ => [name ++ ": rejects"]
  | _, _ => [name ++ ": other end"]

end Midfall.Corpus.OpeningCode
