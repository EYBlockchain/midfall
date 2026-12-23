import PlanCheck
import Std.Data.HashMap
import ToyPairing
import Midfall.Proofs.Algebra.Stages.EarlyCode
import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Spec.Verdict

/-!
# EarlyStage: the entry, the accumulator's check and the Lagrange block, as computations

## Purpose
Tests the definitions of `Midfall/Proofs/Algebra/Stages/Early.lean`, `EarlyRel.lean` and
`EarlyCode.lean`, `Garbage.lean`, and the statements proved in the folders
`Entry`, `Accumulator`, `Lagrange` and `Garbage`, on every recorded circuit that has a plan: the meaning of the code
(`Midfall.Ir.semL` of the real builders) runs on concrete stores and is compared with the typed
functions, and the typed functions with the Reference verifier.

    .lake/build/bin/midfall-stages early corpus/pin-outputs [name …]

## Main definitions
* `entryChecks`: tasks WE and W0 (a): the two assembly blocks up to the key load, in both layouts,
  then `RepKey` as a computation, and calldata of a wrong shape.
* `lagrangeChecks`: tasks W3 and V2; `pieceChecks`: the cuts of the block, W3-a to W3-h.
* `accChecks`: tasks W1 and V3; `decoderChecks`: W1-a and W1-b; `tailChecks`: the zero scalar in
  a tail.
* `kindChecks`: `planKinds` against the Reference's schedule, and `slotOffset`.
* `garbageChecks`: task W0: the transcript on points that are only in range, and the last
  multiplications with one point of the proof replaced by words that are no point; the slots
  written in between; `returnChecks`: which sections have a `return`.
* `overrun`: the Lagrange table of a plan with many public inputs.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `PlanCheck` (the quotient's sizes and program are the recorded ones) and `ToyPairing`. The
multiplication precompile is made from the toy codec: it decodes the points, multiplies in the
group and encodes; the inversion precompile is the honest model of `Midfall.Spec.Externals`.

## References
docs/STAGES.md; `corpus/pin-outputs/MANIFEST.md`.
-/

set_option autoImplicit false

namespace Midfall.Corpus.EarlyStage

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Lowering Midfall.Reference
open Midfall.Conformance Midfall.Proofs.Algebra.Stages Midfall.Proofs.Algebra Midfall.Ir
open Midfall.Gen (Plan ProtocolPlan QuotientCode QuotientBlock guardPC)

/-- A named check. -/
abbrev Check := String × Bool

/-! ### The relations as computations -/

section Dec
variable {G G₂ : Type}

instance (g1 : G1Codec G) (reg : RegionName) (i : Nat) (Q : G) (σ : Store) :
    Decidable (RepPt g1 reg i Q σ) :=
  inferInstanceAs (Decidable (∀ j < 4, σ (.mem reg (i + j)) = ptWord g1 Q j))

instance instCdDec (env : ExecEnv) (p : Plan) (inst : Array (Fr r)) :
    Decidable (InstCd env p inst) :=
  inferInstanceAs (Decidable (_ ∧ ∀ j < p.ni, _))

instance (p : Plan) (vk : VerifyingKey (Fr r) G) (σ : Store) : Decidable (RepRoots p vk σ) :=
  decidable_of_iff
    (σ (.mem .vk (Gen.VkSlot.word .nInv)) = wd (((2 ^ p.protocol.k : ℕ) : Fr r)⁻¹) ∧
     σ (.mem .vk (Gen.VkSlot.word .omega)) = wd vk.domain.omega ∧
     σ (.mem .vk (Gen.VkSlot.word .omegaInvToL)) =
       wd (vk.domain.omegaInv ^ p.protocol.rotationLast))
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

instance (p : Plan) (b : Lagr (Fr r)) (σ : Store) : Decidable (RepLagr p b σ) :=
  decidable_of_iff
    (σ (.mem .data (slotIx p .xN)) = wd b.xn ∧
     σ (.mem .data (slotIx p .xNMinus1Inv)) = wd (b.xn - 1)⁻¹ ∧
     σ (.mem .data (slotIx p .lLast)) = wd b.lLast ∧
     σ (.mem .data (slotIx p .lBlind)) = wd b.lBlind ∧
     σ (.mem .data (slotIx p .l0)) = wd b.l0 ∧
     σ (.mem .data (slotIx p .instanceEval)) = wd b.instEval)
    ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

instance (g1 : G1Codec G) (p : Plan) : (o : Option (G × G)) → (σ : Store) →
    Decidable (RepAcc g1 p o σ)
  | none, _ => .isTrue trivial
  | some (L, R), σ => inferInstanceAs (Decidable
      (RepPt g1 .data (slotIx p .accLhs) L σ ∧ RepPt g1 .data (slotIx p .accRhs) R σ))

instance (cd : Bytes) : Decidable (Shell.Selects cd) := inferInstanceAs (Decidable (_ ∧ _))

/-- `RepKey` field by field: the names say which one fails. The last entry is the proof that the
    list is all of `RepKey`. -/
def repKeyParts [Inv G₂] (g1 : G1Codec G) (c₂ : G2Enc G₂) (gen : G)
    (params : ParamsVerifierKZG G G₂) (p : Plan) (vk : VerifyingKey (Fr r) G) (c : QuotientCode)
    (σ : Store) : List Check :=
  let w (i : Nat) := σ (.mem .vk i)
  [("RepRoots", decide (RepRoots p vk σ)),
   ("digest", w 0 == wd vk.transcriptRepr),
   ("numInstances", w 1 == BitVec.ofNat 256 p.ni),
   ("k", w 2 == BitVec.ofNat 256 p.protocol.k),
   ("omegaInv", w 5 == wd vk.domain.omegaInv),
   ("acc", (List.range 4).all fun j => w (7 + j) == BitVec.ofNat 256
     ((p.input.config.accumulator.map fun e =>
       [1, e.offset, e.numLimbs, e.numLimbBits].getD j 0).getD 0)),
   ("certHash", w 11 == BitVec.ofNat 256 c.certHash),
   ("g1Base", decide (RepPt g1 .vk 12 gen σ)),
   ("g2", (List.range 8).all fun j => w (16 + j) ==
     YulSemantics.EVM.wordFrom (c₂.toEip params.nG2Prepared⁻¹).data.toList (32 * j)),
   ("negSG2", (List.range 8).all fun j => w (24 + j) ==
     YulSemantics.EVM.wordFrom (c₂.toEip params.sG2Prepared⁻¹).data.toList (32 * j)),
   ("consts", (List.range p.quotient.consts).all fun j =>
     w (Gen.vkHeaderWords + j) == BitVec.ofNat 256 (c.consts.getD j 0)),
   ("program", (List.range p.quotient.programWords).all fun j =>
     w (Gen.vkHeaderWords + p.quotient.consts + j) ==
       YulSemantics.EVM.wordFrom c.program.data.toList (32 * j)),
   ("fixed", (List.range p.protocol.fixedColumns).all fun i =>
     decide (RepPt g1 .vk (vkIx p (p.fixedCom i)) (vk.fixedCommitments.getD i gen) σ)),
   ("perm", (List.range p.protocol.permColumns).all fun i =>
     decide (RepPt g1 .vk
       (vkIx p (p.layout.permCommsBase p.protocol.permColumns + Gen.g1Bytes * i))
       (vk.permutation.commitments.getD i gen) σ))]

end Dec

/-! ### Worlds -/

/-- A cheap hash of bytes. The statements are for every hash; Keccak is slow in the interpreter. -/
def mix (b : Bytes) : U256 :=
  BitVec.ofNat 256 (b.data.foldl (fun a x => (a * 0x100000001b3 + x.toNat + 0x9e3779b97f4a7c15) %
    (2 ^ 256 - 189)) 0xcbf29ce484222325)

/-- Pseudo-random field element number `i`. -/
def rnd (i : Nat) : Fr r :=
  ((i + 3 : ℕ) : Fr r) ^ 65537 * 0x9e3779b97f4a7c15f39cc0605cedc8341082276bf3a27251

/-- Pseudo-random messages of the given kinds over the toy group. -/
def randomMsgs (seed : Nat) (K : List WireSlot) : List (Msg (Fr r) Toy) :=
  K.zipIdx.map fun (k, i) => match k with
    | .g1 => .g1 (.ofAdd (rnd (seed * 1000000 + i)))
    | .fr => .fr (rnd (seed * 1000000 + i))

/-- The multiplication precompile of the toy group: every point must decode, whatever its scalar. -/
def toyMsm (inp : List UInt8) : Option (List UInt8) := do
  let b : Bytes := ⟨inp.toArray⟩
  if b.size = 0 ∨ b.size % 160 ≠ 0 then none else
  let ps ← (List.range (b.size / 160)).mapM fun i => do
    let Q ← toyCodec.ofEip? (b.extract (160 * i) (160 * i + 128))
    return ((bytesToNatBE (b.extract (160 * i + 128) (160 * i + 160)) : Fr r), Q)
  return (toyCodec.toEip (ps.foldl (fun a (s, Q) => a * gsmul s Q) 1)).data.toList

/-- The precompiles of the tests. -/
def toyP : Precompiles := fun a inp =>
  if a = 0x0c then toyMsm inp
  else if a = 0x0b then do
    let b : Bytes := ⟨inp.toArray⟩
    if b.size ≠ 256 then none else
    return (toyCodec.toEip ((← toyCodec.ofEip? (b.extract 0 128)) *
      (← toyCodec.ofEip? (b.extract 128 256)))).data.toList
  else if a = 5 then (Yul.modexpOutput ⟨inp.toArray⟩).map (·.data.toList)
  else none

/-- A world: only the code of every other contract matters. -/
def worldOf (payload : List UInt8) : ExecEnv :=
  { extCodeOf := fun _ => 0xfe :: payload, immutable := fun _ => 0x1234 }

/-- The slots compared for the frame conditions: the first words of the regions of the block. -/
def frameSlots (p : Plan) : List Slot :=
  let m := p.layout
  let n := (m.selectorAccMptr - m.challengeMptr) / 32
  (List.range n).map (.mem .data) ++ (List.range 260).map (.mem .inv) ++
    (List.range 64).map (.mem .vk) ++ (List.range 6).map (.mem .fr) ++
    (List.range 40).map (.mem .tr) ++ [.mem .fmp 0]

/-- The slots of a list that changed. -/
def changed (p : Plan) (σ σ' : Store) : List Slot :=
  (frameSlots p).filter fun k => σ' k != σ k

/-- A store without a meaning: every word is different. -/
def junk : Store := fun
  | .mem r i => BitVec.ofNat 256 (((toString r).length * 1000003 + i + 17) ^ 13)
  | .var _ => 0

/-- Words by region and index. -/
abbrev Table := List (RegionName × Std.HashMap Nat U256)

/-- The given words as a table. It is a value: a function that made the table would make it again at
    every read. The words of variables are left out: the table is of memory. -/
def tableOf (l : List (Slot × U256)) : Table :=
  (l.filterMap fun e => match e.1 with | .mem r _ => some r | .var _ => none).eraseDups.map fun r =>
    (r, .ofList (l.filterMap fun e => match e.1 with
      | .mem r' i => if r' = r then some (i, e.2) else none
      | .var _ => none))

/-- The store with the words of a table, and `junk` elsewhere. -/
def storeOfTable (m : Table) : Store
  | .mem r i => match m.lookup r with
    | some t => t.getD i (junk (.mem r i))
    | none => junk (.mem r i)
  | .var x => junk (.var x)

/-- The variables at a cut. -/
def cutVars : Vars := [("success", 1), ("r", rW), ("vk", 0x1234)]

/-- A run compared with the value of a typed function. -/
def refines {β : Type} (p : Plan) (W : List Slot) (out : β → Store → Bool) (f : Option β)
    (σ : Store) (m : Res) : Bool :=
  match f, m with
  | some b, .next V σ' => decide (look V "success" = some 1 ∧ look V "r" = some rW) && out b σ' &&
      (changed p σ σ').all W.contains
  | none, .reject => true
  | _, _ => false

/-! ### WE and the shape of the calldata -/

/-- The codec of byte strings: each is its own encoding. -/
def rawCodec : G1Codec Bytes := ⟨fun _ => none, id, id, some⟩

/-- A key and calldata, as bytes; one layout. -/
def entryRun (p : Plan) (c : QuotientCode) (codehash : Nat) (payload : List UInt8) (fmp : U256)
    (cd : Bytes) : Option Res := do
  let rs : List (RegionName × Region) :=
    [(.vk, ⟨p.layout.vkMptr, p.layout.payloadWords⟩), (.fmp, ⟨0x40, 1⟩)]
  if h : rs.all (fun p => decide (p.2.base + 32 * p.2.words < 2 ^ 32)) = true then
    let L := Layout.ofRegions rs (some ⟨.vk, "vk", payload.toArray⟩) h
    let C : Ctx := ⟨L, []⟩
    let W := worldOf payload
    let env := callEnv W mix 0 cd
    let ω := Oracle.ordinary toyP
    let code := toACodeL (guardPC p.input.render.layout) ++ toACodeL rAndSuccessPC ++
      toACodeL [vkLoadPC (p.keyLoad codehash c.certHash)]
    return match semL C env ω (toACodeL (abiGuardPC p.layout.numInstanceCptr)) Shell.headVars
      (Shell.entryStore L fmp) with
    | .next _ σ => semL C env ω code (Shell.entryVars W) σ
    | x => x
  else none

/-- What holds after the key load on an encoding: the flags, the selector, the public inputs, every
    message at its place, and `RepKey` for the key over byte strings. -/
def goodEntry (I : GenInput) (p : Plan) (code : QuotientCode) (payload : List UInt8)
    (inst : Array (Fr r)) (ms : List (Msg (Fr r) Bytes)) (cd : Bytes) (run : Option Res) :
    List Check :=
  match run with
  | some (.next V σ) =>
    letI : Inv Bytes := ⟨g2NegEip⟩
    let params : ParamsVerifierKZG Bytes Bytes := ⟨I.srs.sG2, g2NegEip I.srs.g2, I.srs.sG2⟩
    [("flags", decide (look V "success" = some 1 ∧ look V "r" = some rW)),
     ("selects", decide (Shell.Selects cd)),
     ("instances", decide (InstCd (callEnv (worldOf payload) mix 0 cd) p inst)),
     ("slotOffset", ms.zipIdx.all fun (m, i) =>
       let o := slotOffset (planKinds p) i
       match m with
       | .g1 Q => cd.extract o (o + 128) == Q
       | .fr a => cdWord cd o == frWord a)] ++
      repKeyParts rawCodec ⟨id⟩ g1GeneratorEip params p I.vk code σ
  | _ => [("the entry code ends normally", false)]

/-- A rejection. -/
def isReject : Option Res → Bool
  | some .reject => true
  | _ => false

/-- The calldata with the word at byte `i` replaced. -/
def setWord (cd : Bytes) (i w : Nat) : Bytes :=
  cd.extract 0 i ++ natToBytesBE w 32 ++ cd.extract (i + 32) cd.size

/-- Calldata of a wrong shape, and a free-memory pointer above the layout: all rejected, but the
    last one only by the guard, which `pin` has not. -/
def badEntry (p : Plan) (low : Nat) (run : U256 → Bytes → Option Res) (cd : Bytes) : List Check :=
  let bad (cd : Bytes) : Bool := isReject (run (BitVec.ofNat 256 low) cd)
  let m := p.layout
  let raised : Bool := decide (p.input.render.layout = LayoutMode.raised)
  [("one byte more", bad (cd ++ ⟨#[0]⟩)),
   ("one byte less", bad (cd.extract 0 (cd.size - 1))),
   ("head word 4", bad (setWord cd 4 0x60)),
   ("head word 0x24", bad (setWord cd 0x24 m.numInstanceCptr)),
   ("proof length", bad (setWord cd 0x44 (m.proofLen + 32))),
   ("number of inputs", bad (setWord cd m.numInstanceCptr (p.ni + 1))),
   ("guard", isReject (run (BitVec.ofNat 256 (low + 1)) cd) == raised)]

/-- Both, for one layout. -/
def entryChecksOf (I : GenInput) (code : QuotientCode) (q : Gen.QuotientSizes) :
    Except String (List Check) := do
  let p ← (Plan.of I q).mapError fun e => s!"{repr e}"
  let K ← p.keyPlan code
  let payload := K.runtime.tail
  let inst : Array (Fr r) := (Array.range p.ni).map fun i => rnd (77 + i)
  let ms : List (Msg (Fr r) Bytes) := (planKinds p).zipIdx.map fun (k, i) => match k with
    | .g1 => .g1 (natToBytesBE (rnd i).val 128)
    | .fr => .fr (rnd i)
  let cd := calldataOf rawCodec ms (inst.toList.map frWord)
  let run := entryRun p code (mix ⟨K.runtime.toArray⟩).toNat payload
  return goodEntry I p code payload inst ms cd (run (BitVec.ofNat 256 I.layoutBase) cd) ++
    badEntry p I.layoutBase run cd

/-- For both layouts. -/
def entryChecks (c : Case) (code : QuotientCode) (q : Gen.QuotientSizes) :
    Except String (List Check) := do
  let withMode (m : LayoutMode) : GenInput :=
    { c.input with render := { c.input.render with layout := m } }
  let a ← entryChecksOf (withMode .pin) code q
  let b ← entryChecksOf (withMode .raised) code q
  return a.map (fun k => ("pin: " ++ k.1, k.2)) ++ b.map fun k => ("raised: " ++ k.1, k.2)

/-! ### W3 and V2 -/

/-- The Reference's five values at `x`, with `n⁻¹` as its weight: none if it fails. -/
def refLagr (vk : VerifyingKey (Fr r) Toy) (inst : Array (Fr r)) (x : Fr r) :
    Option (Lagr (Fr r)) :=
  match lagrangeTriple vk x (x ^ vk.n) with
  | .ok t => some { xn := x ^ vk.n, l0 := t.l0, lLast := t.lLast, lBlind := t.lBlind,
                    instEval := publicEvalOf vk inst x }
  | .error _ => none

/-- Reads with the evaluation challenge `x`; the other values do not matter. -/
def readsAt (x : Fr r) : Reads (Fr r) Toy :=
  { pts := [], evals := [], qEvals := [], user := [], theta := 0, beta := 0, gamma := 0, trash := 0,
    y := 0, x, x1 := 0, x2 := 0, x3 := 0, x4 := 0 }

/-- The key over the toy group. -/
def toyKey (vk : VerifyingKey (Fr r) Bytes) : VerifyingKey (Fr r) Toy :=
  vk.mapG fun b => .ofAdd (frOfDigest (mix b))

/-- Task W3 on a store, and V2, at challenges `x`: 0, 1, powers of the root, others. -/
def lagrangeChecks (p : Plan) (vk : VerifyingKey (Fr r) Toy) (inst : Array (Fr r)) (cd : Bytes) :
    List Check :=
  let P := p.lagrange
  let env := callEnv {} mix 0 cd
  let C : Ctx := ⟨Layout.ofRegions [] none rfl, [(batchInvertPF (P.batchAt 0)).sig]⟩
  let W := (List.range (max P.den 5 + 1)).map (fun e => .mem .data (P.tab e)) ++
    (List.range (P.den + 5)).map (.mem .inv)
  let xIx := slotIx p .x
  let table (x : Fr r) : Table := tableOf [
    (.mem .vk (Gen.VkSlot.word .nInv), wd (((2 ^ p.protocol.k : ℕ) : Fr r)⁻¹)),
    (.mem .vk (Gen.VkSlot.word .omega), wd vk.domain.omega),
    (.mem .vk (Gen.VkSlot.word .omegaInvToL), wd (vk.domain.omegaInv ^ p.protocol.rotationLast)),
    (.mem .data xIx, wd x)]
  let ω := vk.domain.omega
  ([("0", 0), ("1", 1), ("omega", ω), ("omega^-1", vk.domain.omegaInv), ("omega^3", ω ^ 3),
    ("-omega", -ω), ("random", rnd 5), ("random'", rnd 6)] : List (String × Fr r)).flatMap
    fun (name, x) =>
      let T := table x
      let σ₀ := storeOfTable T
      let t := lagrangeT p vk inst (readsAt x)
      let ref := refLagr vk inst x
      let same (a b : Lagr (Fr r)) := decide (a.xn = b.xn ∧ a.l0 = b.l0 ∧ a.lLast = b.lLast ∧
        a.lBlind = b.lBlind ∧ a.instEval = b.instEval)
      [(s!"lagrange code at {name}", decide (RepRoots p vk σ₀) &&
          refines p W (fun b σ => decide (RepLagr p b σ)) t σ₀
            (semL C env (.ordinary toyP) (toACodeL (lagrangePC P 2)) cutVars σ₀)),
       (s!"lagrange none at {name}", t.isNone == decide (x ^ vk.n = 1)),
       (s!"lagrange values at {name}", match t, ref with
         | some a, some b => same a b
         | none, _ => true
         | _, _ => false)]

/-- **The cuts of the Lagrange block** (tasks W3-a, W3-c to W3-g): each piece is run from the state
    that the one before it left; the variables are compared with the lists `lagV1` … `lagV5`, whole,
    and the table with the values that the task states, at an `x` outside the domain and at 0. At
    `x = ω`: the pieces after a failed inversion end normally and keep `success = 0` (W3-h). -/
def pieceChecks (p : Plan) (vk : VerifyingKey (Fr r) Toy) (inst : Array (Fr r)) (cd : Bytes) :
    List Check :=
  let P := p.lagrange
  let env := callEnv {} mix 0 cd
  let C : Ctx := ⟨Layout.ofRegions [] none rfl, [(batchInvertPF (P.batchAt 0)).sig]⟩
  let run (c : List PCode) (V : Vars) (T : Table) : Option (Vars × Table) :=
    match semL C env (.ordinary toyP) (toACodeL c) V (storeOfTable T) with
    | .next V' σ' => some (V', tableOf (((List.range (P.den + 8)).map fun e =>
        (.mem .data (P.tab e), σ' (.mem .data (P.tab e)))) ++
        [0, 1, 2, 3, 4, 5, 6].map (fun e => (.mem .vk e, σ' (.mem .vk e))) ++
        [(.mem .data (slotIx p .x), σ' (.mem .data (slotIx p .x)))]))
    | _ => none
  let om := vk.domain.omega
  let ν := ((2 ^ P.k : ℕ) : Fr r)⁻¹
  let start (x : Fr r) : Table := tableOf [
    (.mem .vk (Gen.VkSlot.word .nInv), wd ν), (.mem .vk (Gen.VkSlot.word .omega), wd om),
    (.mem .vk (Gen.VkSlot.word .omegaInvToL), wd (vk.domain.omegaInv ^ P.numNegLagranges)),
    (.mem .data (slotIx p .x), wd x)]
  let V := cutVars
  let l := P.numNegLagranges
  let tab (u : ℕ → Fr r) (T : Table) : Bool :=
    (List.range P.den).all fun e => storeOfTable T (.mem .data (P.tab e)) == wd (u e)
  let good (n : String) (x : Fr r) : List Check :=
    let root := rowRootT om vk.domain.omegaInv l
    let roots := ((List.range (P.den + 1)).map root).toArray
    let v := fun e => (x ^ 2 ^ P.k - 1) * ν * ((x - roots.getD e 0)⁻¹ * roots.getD e 0)
    let vs := ((List.range (P.den + 1)).map v).toArray
    let b := ((List.range (l - 1)).map fun j => vs.getD (1 + j) 0).sum
    let s := (inst.toList.zipIdx.map fun a => vs.getD (l + a.2) 0 * a.1).sum
    let last := fun (T : Table) => storeOfTable T (.mem .data (P.tab P.den))
    let w := (x ^ 2 ^ P.k - 1)⁻¹
    let r1 := run (xPowPC P) V (start x)
    let r2 := r1.bind fun a => run (denominatorsPC P 2) a.1 a.2
    let r3 := r2.bind fun a => run (lagrangeValuesPC P) a.1 a.2
    let r4 := r3.bind fun a => run (lBlindPC P) a.1 a.2
    let r5 := r4.bind fun a => run (instanceEvalPC P) a.1 a.2
    let r6 := r5.bind fun a => run (lagrangeResultsPC P) a.1 a.2
    let is (r : Option (Vars × Table)) (q : Vars × Table → Bool) : Bool := (r.map q).getD false
    [(s!"cut 1 at {n}", is r1 fun a => a.1 == lagV1 P x V),
     (s!"cut 2 at {n}", is r2 fun a => a.1 == lagV2 P x om V &&
        tab (fun e => (x - roots.getD e 0)⁻¹) a.2 && last a.2 == wd w),
     (s!"cut 3 at {n}", is r3 fun a => a.1 == lagV3 P x om ν V &&
        tab (fun e => vs.getD e 0) a.2 && last a.2 == wd w),
     (s!"cut 4 at {n}", is r4 fun a => a.1 == lagV4 P x om ν b V),
     (s!"cut 5 at {n}", is r5 fun a => a.1 == lagV5 P x om ν b s V),
     (s!"cut 6 at {n}", is r6 fun a => a.1.drop (a.1.length - (V.length + 11)) ==
        lagV5 P x om ν b s V && ([wd (x ^ 2 ^ P.k), wd w, wd (vs.getD 0 0), wd b, wd (vs.getD l 0),
          wd s].zipIdx.all fun (c, e) => storeOfTable a.2 (.mem .data (P.tab e)) == c))]
  let failed : List Check :=
    let r2 := (run (xPowPC P) V (start om)).bind fun a => run (denominatorsPC P 2) a.1 a.2
    let r3 := r2.bind fun a => run (lagrangeValuesPC P ++ lBlindPC P ++ instanceEvalPC P ++
      lagrangeResultsPC P) a.1 a.2
    [("cut 2 at omega", (r2.map fun a => a.1 == vset (lagV2 P om om V) "success" 0).getD false),
     ("cut 6 at omega", (r3.map fun a => look a.1 "success" == some 0 &&
        (a.1.drop (a.1.length - (V.length + 7))).map Prod.fst ==
          (lagV2 P om om V).map Prod.fst).getD false)]
  good "random" (rnd 5) ++ good "0" 0 ++ failed

/-! ### W1 and V3 -/

/-- The words of a coordinate. -/
def coordWordsOf (c : Nat) : List Nat :=
  let v := (c + accFpModulus - 1) % accFpModulus
  [v % 2 ^ 224, v / 2 ^ 224]

/-- The four words of the toy point of logarithm `a`: the coordinates are 0 and `a`. -/
def pointWordsOf (a : Nat) : List Nat := coordWordsOf 0 ++ coordWordsOf a

/-- Points in words, good and bad, with a name. -/
def pointCases : List (String × List Nat) :=
  let v := accFpModulus
  [("point", pointWordsOf (rnd 9).val),
   ("(0,0)", pointWordsOf 0),
   ("not in the group", coordWordsOf 5 ++ coordWordsOf (rnd 9).val),
   ("y = p, one more than allowed", coordWordsOf 0 ++ [v % 2 ^ 224, v / 2 ^ 224]),
   ("first word with a high bit", [2 ^ 224] ++ (pointWordsOf (rnd 9).val).drop 1),
   ("second word with a high bit", [(coordWordsOf 0).getD 0 0, 2 ^ 168 + (coordWordsOf 0).getD 1 0]
     ++ (pointWordsOf (rnd 9).val).drop 2)]

/-- One side of the point-and-scalar encoding: words, flag, scalar. -/
def sideCases : List (String × List Nat) :=
  pointCases.flatMap (fun (n, w) => [(n ++ ", flag 0", w ++ [0, (rnd 21).val])]) ++
  [("flag 1, any words", [7, 2 ^ 250, 3, 4, 1, (rnd 22).val]),
   ("flag 2", pointWordsOf 8 ++ [2, 3]),
   ("scalar 0", pointWordsOf 8 ++ [0, 0]),
   ("scalar 0, not in the group", coordWordsOf 5 ++ coordWordsOf 8 ++ [0, 0])]

/-- The public inputs that hold the accumulator words `w` from `o` on. -/
def instOf (ni o : Nat) (w : List Nat) : Array (Fr r) :=
  (Array.range ni).map fun i =>
    if o ≤ i ∧ i < o + w.length then ((w.getD (i - o) 0 : ℕ) : Fr r) else rnd (900 + i)

/-- The key's points in the region `vk`. -/
def accStore (p : Plan) (vk : VerifyingKey (Fr r) Toy) : Table :=
  let m := p.layout
  let pt (i : Nat) (Q : Toy) : List (Nat × U256) :=
    (List.range 4).map fun j => (i + j, ptWord toyCodec Q j)
  let ix (a : Nat) : Nat := (a - m.vkMptr) / 32
  let words := pt (Gen.VkSlot.word .g1) (.ofAdd 1) ++
    (List.range p.protocol.fixedColumns).flatMap (fun i =>
      pt (ix (p.fixedCom i)) (vk.fixedCommitments.getD i 1)) ++
    (List.range p.protocol.permColumns).flatMap fun i =>
      pt (ix (m.permCommsBase p.protocol.permColumns + Gen.g1Bytes * i))
        (vk.permutation.commitments.getD i 1)
  tableOf (words.map fun w => (.mem .vk w.1, w.2))

/-- The run of the accumulator's section on public inputs. -/
def accRun (p : Plan) (inst : Array (Fr r)) (σ : Store) : Res :=
  let ms := randomMsgs 3 (planKinds p)
  let env := callEnv {} mix 0 (calldataOf toyCodec ms (inst.toList.map frWord))
  let C : Ctx := ⟨Layout.ofRegions [] none rfl, (accHelpersPF p.acc).map PFn.sig⟩
  let code := match p.acc with
    | some A => toACodeL (accPrecheckPC (accValidateI A 0))
    | none => []
  semL C env (.ordinary toyP) code cutVars σ

/-- The slots of `accW`. -/
def accWList (p : Plan) : List Slot :=
  match p.acc with
  | none => []
  | some A => (List.range 4).flatMap (fun j => [.mem .data (slotIx p .accLhs + j),
      .mem .data (slotIx p .accRhs + j)]) ++
      (List.range (5 * (A.tail.length + 1))).map fun j => .mem .inv (A.scratchIx + j)

/-- `accT` against `readAcc`, as the field `Agrees.acc_some` says. -/
def accAgrees (p : Plan) (vk : VerifyingKey (Fr r) Toy) (inst : Array (Fr r)) : Bool :=
  let gen : Toy := .ofAdd 1
  match p.input.config.accumulator with
  | none => decide (accT toyCodec gen p vk inst = some none)
  | some e =>
    let a : Option (KzgAcc (Fr r) Toy Toy Toy) := Reference.readAcc toyCodec vk e inst
    let bases := selfVkFixedBases (G₂ := Toy) (Gₜ := Toy) vk
    decide (accT toyCodec gen p vk inst = a.map fun a => some (a.lhs.eval bases, a.rhs.eval bases))

/-- Tasks W1 and V3 on every pair of cases. -/
def accChecks (p : Plan) (vk : VerifyingKey (Fr r) Toy) : List Check :=
  match p.input.config.accumulator with
  | none => [("no accumulator", accAgrees p vk (instOf p.ni 0 []) &&
      refines p [] (fun b σ => decide (RepAcc toyCodec p b σ))
        (accT toyCodec (.ofAdd 1) p vk (instOf p.ni 0 [])) junk
        (accRun p (instOf p.ni 0 []) junk))]
  | some e =>
    let T := accStore p vk
    let σ := storeOfTable T
    let cases := match e.kind with | .pointPair => pointCases | .pointAndScalar => sideCases
    let W := accWList p
    cases.flatMap fun (n, w) => cases.flatMap fun (n', w') =>
      let inst := instOf p.ni e.offset (w ++ w')
      let t := accT toyCodec (.ofAdd 1) p vk inst
      [(s!"acc code: {n} / {n'}", match t, accRun p inst σ with
        | some b, .next V σ' => decide (look V "success" = some 1) &&
            decide (RepAcc toyCodec p b σ') &&
            (changed p σ σ').all W.contains
        | none, .reject => true
        | _, _ => false),
       (s!"acc Reference: {n} / {n'}", accAgrees p vk inst)]

/-- **The decoder alone** (tasks W1-a, W1-b): `load_acc_coord` on words at each bound against
    `accCoord`, and the lines of one side against `pointWords`, with `out` 0 and 1. -/
def decoderChecks (p : Plan) : List Check :=
  match p.acc with
  | none => []
  | some A =>
    let C : Ctx := ⟨Layout.ofRegions [] none rfl, (accHelpersPF p.acc).map PFn.sig⟩
    let envOf (w : List Nat) : ExecEnv := callEnv {} mix 0
      ⟨(List.replicate 32 0 ++ w.flatMap fun a =>
        Midfall.Ir.Bytes.wordBytes (BitVec.ofNat 256 a)).toArray⟩
    let V : Vars := cutVars
    let q := accFpModulus - 1
    let words : List (Nat × Nat) := [(0, 0), (q % 2 ^ 224, q / 2 ^ 224),
      ((q + 1) % 2 ^ 224, (q + 1) / 2 ^ 224), ((q - 1) % 2 ^ 224, (q - 1) / 2 ^ 224),
      (2 ^ 224 - 1, 5), (2 ^ 224, 5), (7, 2 ^ 168 - 1), (7, 2 ^ 168), (7, 2 ^ 255), (2 ^ 255, 7),
      ((rnd 3).val % 2 ^ 224, (rnd 4).val % 2 ^ 150)]
    let coord : List Check := words.map fun (a, b) =>
      let r := (ACode.call true ["o", "h", "l"] "load_acc_coord"
        [.lit 32, .lit 56, .lit 7, .lit (2 ^ 56), .lit 4]
        (toACodeL (accCoordPF A.kind 7).body)).sem C (envOf [a, b]) (.ordinary toyP) V junk
      (s!"load_acc_coord {a} {b}", match r, accCoord a b with
        | .next V' _, some x => V' == ("o", 1) :: ("h", coordHi x) :: ("l", coordLo x) :: V
        | .next V' _, none => V'.map Prod.fst == ["o", "h", "l"] ++ V.map Prod.fst &&
            look V' "o" == some 0 && V'.drop 3 == V
        | _, _ => false)
    let pts := pointCases.map Prod.snd
    let sides : List (List Nat) := match A.kind with
      | .pointPair => pts.map (· ++ [99])
      | .pointAndScalar => pts.flatMap fun w => [w ++ [0], w ++ [1], w ++ [2], w ++ [2 ^ 255]]
    let load : List Check := sides.flatMap fun w => [0, 1].map fun (out : U256) =>
      let V : Vars := [("src", 32), ("out", out), ("bits", 56), ("n", 7),
        ("limb_base", BitVec.ofNat 256 (2 ^ 56)), ("success", 1), ("r", rW)]
      let g := fun i => w.getD i 0
      let names := match A.kind with
        | .pointPair => ["lhs_ok"] | .pointAndScalar => ["lhs_ok", "lhs_is_id"]
      let slots := (List.range 4).map fun j => Slot.mem .data (A.lhs.ix + j)
      let ws := pointWords (match A.kind with | .pointPair => none | .pointAndScalar => some (g 4))
        (g 0) (g 1) (g 2) (g 3)
      (s!"accLoadPC {w} out {out.toNat}",
        match semL C (envOf w) (.ordinary toyP) (toACodeL (accLoadPC A "lhs" A.lhs "src"))
          V junk with
        | .next V' σ' => (V'.take names.length).map Prod.fst == names &&
            V'.drop names.length == vset V "out" (if ws.isSome then out else 0) &&
            (changed p junk σ').all slots.contains &&
            (match ws with
              | some f => (List.range 4).all fun j => σ' (.mem .data (A.lhs.ix + j)) == f j
              | none => true)
        | _ => false)
    coord ++ load

/-- **A tail with a zero scalar**: the typed function and the Reference agree; the meaning of the
    code does not compute them. True: the meaning gives something else (the finding holds). -/
def tailChecks (p : Plan) (vk : VerifyingKey (Fr r) Toy) : List (String × String) :=
  match p.input.config.accumulator with
  | some e => if p.accTail = 0 then [] else
      let base := instOf p.ni e.offset (pointWordsOf 8 ++ [0, 5] ++ pointWordsOf 9 ++ [0, 6])
      let T := accStore p vk
      let report (inst : Array (Fr r)) : String :=
        let t := accT toyCodec (.ofAdd 1) p vk inst
        let m := match t, accRun p inst (storeOfTable T) with
          | some b, .next _ σ' =>
              if RepAcc toyCodec p b σ' then "the typed value" else "another point"
          | some _, .reject => "a rejection"
          | none, .reject => "a rejection, as the typed function"
          | _, _ => "something else"
        s!"accT = readAcc: {accAgrees p vk inst}; accT accepts: {t.isSome}; the meaning gives {m}"
      [("no zero scalar", report base),
       ("the first tail scalar is 0", report (base.set! (e.offset + 12) 0)),
       ("the last tail scalar is 0", report (base.set! (p.ni - 1) 0))]
  | none => []

/-! ### W0 -/

/-- The words that a statement can write, as blocks of a region: `slotsW` as a computation. -/
partial def cellsOf : ACode → List (RegionName × Nat × Nat)
  | .store _ reg i _ => [(reg, i, 1)]
  | .copyCd _ reg i _ w | .copyM _ reg i _ _ _ w => [(reg, i, w)]
  | .block b | .ifNZ _ b | .call _ _ _ _ b => b.flatMap cellsOf
  | .forN n init _ post body => init.flatMap cellsOf ++
      (List.range n).flatMap fun j => (body j ++ post j).flatMap cellsOf
  | .callRevert _ io | .callFlag _ _ io => [(io.outR, io.outI, io.outW)]
  | .switch _ n _ arm => (List.range (n + 1)).flatMap fun j => (arm j).flatMap cellsOf
  | .codeCopy _ _ w => [(.vk, 0, w)]
  | _ => []

/-- `RetFree` as a computation: there is a `return` in the statement. -/
partial def hasRet : ACode → Bool
  | .ret .. => true
  | .block b | .ifNZ _ b | .call _ _ _ _ b => b.any hasRet
  | .forN n init _ post body => init.any hasRet ||
      (List.range n).any fun j => (body j ++ post j).any hasRet
  | .switch _ n _ arm => (List.range (n + 1)).any fun j => (arm j).any hasRet
  | _ => false

/-- Task W0-r: no section before the verdict has a `return`; the verdict has one. -/
def returnChecks (p : Plan) : List Check :=
  let secs := accC p ++ toACodeL (transcriptPC p.transcript) ++
    toACodeL (lagrangePC p.lagrange 0) ++ toACodeL [linearizationPC p.lin] ++
    openingC p 2 ++ batchC p 9
  [("W0 no return", !secs.any hasRet), ("W0 the verdict returns", (verdictC p 9).any hasRet)]

/-- Task W0-e (`calldata_of_facts`): its facts speak about every byte of the calldata. The selector,
    the three head words, the messages one after the other, the number of public inputs and the
    public inputs tile the calldata; and the messages of kind `.g1` are exactly the plan's points,
    each once. A byte outside, or a point that no fact names, would refute the statement. -/
def tilingChecks (p : Plan) : List Check :=
  let K := planKinds p
  let n := K.length
  let g1s := (List.range n).filter fun i => decide (K[i]? = some WireSlot.g1)
  let pts := (List.range p.protocol.points.length).map (ptMsg p)
  [("W0 tiles: head", slotOffset K 0 == 4 + 3 * 32),
   ("W0 tiles: proof", slotOffset K n == p.layout.numInstanceCptr),
   ("W0 tiles: inputs", p.layout.instanceCptr == p.layout.numInstanceCptr + 32),
   ("W0 tiles: points", pts.mergeSort (· ≤ ·) == g1s)]

/-- A 128-byte block that passes the range checks and is no point: 16 zero bytes and a small number,
    twice. -/
def rangePoint (i : Nat) : Bytes :=
  let c (n : Nat) :=
    natToBytesBE 0 16 ++ natToBytesBE (2 ^ 370 + (mix (natToBytesBE n 32)).toNat) 48
  c (2 * i) ++ c (2 * i + 1)

/-- Calldata of the right shape: `pt i` for message `i` if it is a point, a scalar otherwise. -/
def rawCalldata (p : Plan) (pt : Nat → Bytes) : Bytes :=
  let ms : List (Msg (Fr r) Bytes) := (planKinds p).zipIdx.map fun (k, i) => match k with
    | .g1 => .g1 (pt i)
    | .fr => .fr (rnd (9000 + i))
  calldataOf rawCodec ms ((List.range p.ni).map fun i => frWord (rnd (400 + i)))

/-- The words that the transcript and the opening write or read, in a store. -/
def tablesOf (p : Plan) (σ : Store) : Table :=
  let m := p.layout
  let row (reg : RegionName) (n : Nat) : RegionName × Std.HashMap Nat U256 :=
    (reg, .ofList ((List.range n).map fun i => (i, σ (.mem reg i))))
  [row .data ((m.selectorAccMptr - m.challengeMptr) / 32),
   row .tr (((trTops p.transcript).foldl max 0) + 8), row .vk m.payloadWords, row .fr 6,
   row .sel p.protocol.selectors.length] ++ (List.range 8).map fun s => row (evalTab s) 120

/-- `semL` with the store tabulated after each statement. -/
def steps (p : Plan) (C : Ctx) (env : ExecEnv) : List ACode → Vars → Store → Res
  | [], V, σ => .next V σ
  | c :: cs, V, σ => match c.sem C env (.ordinary toyP) V σ with
      | .next V' σ' =>
          let T := tablesOf p σ'
          steps p C env cs V' (storeOfTable T)
      | x => x

/-- The run of the transcript section on a calldata. -/
def transcriptRun (p : Plan) (cd : Bytes) : Res :=
  let tm := p.transcript.transcriptMptr
  let C : Ctx := ⟨Layout.ofRegions [] none rfl,
    [(transcriptInitPF tm).sig, (commonWordPF 0).sig, g1Sig, sqSig tm]⟩
  steps p C (callEnv {} mix 0 cd) (toACodeL (transcriptPC p.transcript)) cutVars junk

/-- The slots of the proof's points, with their numbers. -/
def ptSlots (p : Plan) : List (Nat × Nat) :=
  p.protocol.points.zipIdx.map fun (q, i) => (i, ptSlot p q)

/-- `transcript_words`: any points in range are accepted and end up in their slots; a scalar or a
    public input that is not reduced is rejected, wherever it is. -/
def transcriptWordChecks (p : Plan) : List Check :=
  let cd := rawCalldata p rangePoint
  let K := planKinds p
  let bad (o : Nat) : Bool := match transcriptRun p (setWord cd o r) with
    | .reject => true
    | _ => false
  let l := cd.data.toList
  [("W0 transcript words", match transcriptRun p cd with
      | .next V σ => decide (look V "success" = some 1) && (ptSlots p).all fun (i, s) =>
          (List.range 4).all fun j => σ (.mem .data (s + j)) ==
            YulSemantics.EVM.wordFrom (l.drop (ptCptr p i + 32 * j)) 0
      | _ => false),
   ("W0 scalars of the proof", (List.range K.length).all fun i =>
      K[i]? != some .fr || (i % 9 != 0 && i + 3 < K.length) || bad (slotOffset K i)),
   ("W0 public inputs", (List.range p.ni).all fun j =>
      (j != 0 && j + 1 != p.ni) || bad (p.layout.instanceCptr + 32 * j))]

/-- `opening_takes`: with a point in every slot of a point the opening ends with `success = 1`; with
    one point of the proof replaced by words that are no point, `success` is not 1 at the end. -/
def takenChecks (p : Plan) : List Check :=
  let m := p.layout
  let pt (reg : RegionName) (i n : Nat) : List (Slot × U256) :=
    (List.range 4).map fun j => (.mem reg (i + j), ptWord toyCodec (.ofAdd (rnd n) : Toy) j)
  let ix (a : Nat) : Nat := (a - m.vkMptr) / 32
  let key := pt .vk (Gen.VkSlot.word .g1) 1 ++
    (List.range p.protocol.fixedColumns).flatMap (fun i => pt .vk (ix (p.fixedCom i)) (100 + i)) ++
    (List.range p.protocol.permColumns).flatMap fun i =>
      pt .vk (ix (m.permCommsBase p.protocol.permColumns + Gen.g1Bytes * i)) (300 + i)
  let cptr := (.mem .data (datIx p (m.window .qEvalCptr)), BitVec.ofNat 256 m.qEvalsCptr)
  let table (skip : Option Nat) : Table := tableOf (cptr :: key ++
    (ptSlots p).flatMap fun (i, s) => if some i = skip then [] else pt .data s (600 + i))
  let C : Ctx := ⟨Layout.ofRegions [] none rfl, [siSig p.invFrame]⟩
  let cd := rawCalldata p rangePoint
  let run (skip : Option Nat) : Option U256 :=
    let T := table skip
    match steps p C (callEnv {} mix 0 cd) (openingC p 4) cutVars (storeOfTable T) with
    | .next V _ => look V "success"
    | _ => none
  let mid := (toACodeL (lagrangePC p.lagrange 0) ++ toACodeL [linearizationPC p.lin] ++
    rotationsC p ++ x1PowersC p ++ evalSetsC p ++ fEvalC p 2 ++ finalMsmC p 9).flatMap cellsOf
  [("W0 taken: all points", run none == some 1)] ++
  (ptSlots p).map (fun (i, _) => (s!"W0 taken: point {i}", run (some i) == some 0)) ++
  [("W0 kept", (ptSlots p).all fun (_, s) => mid.all fun (reg, b, n) =>
      reg != .data || b + n ≤ s || s + 4 ≤ b)]

/-- Task W0 for one circuit. -/
def garbageChecks (p : Plan) : List Check := transcriptWordChecks p ++ takenChecks p ++
  returnChecks p ++ tilingChecks p

/-- **The plan of the same key with `n` public inputs, and its Lagrange block.** The result says
    whether there is a plan, whether the table fits, and what the block does to the word
    `Q_EVAL_CPTR_MPTR` that the transcript has written. -/
def overrun (I : GenInput) (q : Gen.QuotientSizes) (n : Nat) : String :=
  match Plan.of { I with config := { I.config with numInstances := n } } q with
  | .error _ => s!"{n} public inputs: no plan"
  | .ok p =>
    let vk := toyKey I.vk
    let P := p.lagrange
    let C : Ctx := ⟨Layout.ofRegions [] none rfl, [(batchInvertPF (P.batchAt 0)).sig]⟩
    let k : Slot := .mem .data (datIx p (p.layout.window .qEvalCptr))
    let T := tableOf [
      (.mem .vk (Gen.VkSlot.word .nInv), wd (((2 ^ p.protocol.k : ℕ) : Fr r)⁻¹)),
      (.mem .vk (Gen.VkSlot.word .omega), wd vk.domain.omega),
      (.mem .vk (Gen.VkSlot.word .omegaInvToL), wd (vk.domain.omegaInv ^ p.protocol.rotationLast)),
      (.mem .data (slotIx p .x), wd (rnd 5)), (k, BitVec.ofNat 256 p.layout.qEvalsCptr)]
    let σ := storeOfTable T
    match semL C (callEnv {} mix 0 (rawCalldata p rangePoint)) (.ordinary toyP)
        (toACodeL (lagrangePC P 0)) cutVars σ with
    | .next _ σ' => s!"{n} public inputs: a plan; LagrFits {decide (LagrFits p)}; the word is " ++
        (if σ' k = σ k then "kept" else "overwritten")
    | _ => s!"{n} public inputs: a plan; the block rejects"

/-! ### The kinds -/

/-- `planKinds` is the Reference's schedule, and the total width is the proof's length. -/
def kindChecks (p : Plan) : List Check :=
  let K := planKinds p
  [("planKinds", K == schedule p.input.vk (Features.of p.input.render)),
   ("slotOffset at the end", slotOffset K K.length == p.layout.numInstanceCptr),
   ("two negative rotations", decide (2 ≤ p.lagrange.numNegLagranges)),
   ("the table ends below Q_EVAL_CPTR", decide (26 + max p.lagrange.den 5 < 201)),
   ("weight", p.input.vk.domain.barycentricWeight ==
     ((2 ^ p.protocol.k : ℕ) : Fr r)⁻¹)]

/-- All circuits. -/
def main (args : List String) : IO UInt32 := do
  let root := args.headD "corpus/pin-outputs"
  let only := args.drop 1
  let mut bad := 0
  let mut done : List String := []
  let mut total := 0
  for d in (← System.FilePath.readDir root).qsort (·.fileName < ·.fileName) do
    unless only.isEmpty || only.contains d.fileName do continue
    unless ← (d.path / "generator_config.json").pathExists do continue
    let c ← match ← Case.read d.path with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    let rec ← IO.ofExcept (← Recorded.read d.path)
    let q := sizesOf rec
    let .ok p := Plan.of c.input q | IO.println s!"{c.name}: no plan"; continue
    let code := codeOf rec 12345
    let vk := toyKey c.input.vk
    let inst : Array (Fr r) := (Array.range p.ni).map fun i => rnd (500 + i)
    let cd := calldataOf toyCodec (randomMsgs 1 (planKinds p)) (inst.toList.map frWord)
    let e ← IO.ofExcept (entryChecks c code q)
    let checks := kindChecks p ++ e ++ lagrangeChecks p vk inst cd ++
      pieceChecks p vk inst cd ++ accChecks p vk ++ decoderChecks p ++
      garbageChecks p
    let wrong := checks.filter fun k => !k.2
    done := c.name :: done
    total := total + checks.length
    bad := bad + wrong.length
    IO.println s!"{c.name}: {checks.length} checks, {wrong.length} fail; ni {p.ni}, l \
      {p.lagrange.numNegLagranges}, den {p.lagrange.den}"
    for k in wrong do IO.println s!"  FAIL {k.1}"
    for k in tailChecks p vk do IO.println s!"  tail, {k.1}: {k.2}"
    if c.name = "poseidon" then
      for k in [p.ni, 165, 166, 200] do IO.println s!"  table, {overrun c.input q k}"
  bad := bad + (← missing root only done (·.planned))
  IO.println s!"{done.length} circuits, {total} checks, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus.EarlyStage
