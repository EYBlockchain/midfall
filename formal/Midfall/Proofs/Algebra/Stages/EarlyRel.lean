import Midfall.Gen.Plan.Key
import Midfall.Proofs.Algebra.Stages.Early
import Midfall.Spec.Precompiles

/-!
# Midfall.Proofs.Algebra.Stages.EarlyRel: what the store holds at the first cuts

## Purpose
The relations between typed values and the store at the entry of the main block's sections: what the
region of the key holds after the key load, what the calldata holds, and what the accumulator's
check and the Lagrange block leave. The theorems about these sections (`Stages/Entry/`,
`Stages/Accumulator/`, `Stages/Lagrange/`) are stated with them, and later sections read the same
facts: the transcript reads the digest, the opening block the key's commitments. Every slot is a
region name with an index computed from the plan. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `callEnv`, `runOn`: how a calldata runs, as a function of the calldata alone.
* `ptWord`, `RepPt`: the four words of a point, and "these four slots hold that point".
* `InstCd`: the calldata holds the public inputs at `INSTANCE_CPTR`.
* `RepKey`: **every word of the key's payload is the word of the typed key's value**.
* `RepRoots`: the part of `RepKey` that the Lagrange block reads.
* `RepAcc`, `accW`: what the accumulator's check leaves, and the slots it may change.
* `RepLagr`, `lagrangeW`: the same for the Lagrange block.
* `planKinds`, `widthOf`, `slotOffset`: the kinds of the proof's messages in the order of the
  plan's calldata layout, and where message `i` starts.
* `RepEntry`: **the relation at the entry of the sections**: the calldata is the encoding of the
  typed input, and the store holds the key.

## Main statements
None: this file has definitions only.

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The relations after the transcript (`Stages/TranscriptRel.lean`) and after the quotient block
(`Stages/QuotientRel.lean`).

## References
`Midfall/Gen/MemoryMap.lean` (`VkSlot`, `ThetaSlot`), `Midfall/Gen/Plan/Key.lean` (the payload),
`Midfall/Ir/Blocks/Regions.lean` (the region names), `Midfall/Spec/Verdict.lean` (`Meaning.run`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir (Precompiles Res Store Slot RegionName dataIx)
open Midfall.Gen (VkSlot ThetaSlot QuotientCode vkHeaderWords proofCptr g1Bytes)
open Midfall.Gen.LayoutPlan (slot)

/-! ### How a calldata runs -/

/-- **The environment of a call**, for the world `W`, the hash `H` and the value `v`, as a function
    of the calldata. At `cd = call.calldata` and `v = call.value` it is the environment of
    `Shell.callState W H call`, by definition. -/
def callEnv (W : ExecEnv) (H : Halo2.Hash) (v : U256) (cd : Bytes) : ExecEnv :=
  { W with
    calldata := cd.data.toList
    callvalue := v
    keccakOf := fun bs => H (ByteArray.mk bs.toArray) }

/-- **The run of the generated code on a calldata**: `Meaning.run`. A calldata of `2^256` bytes or
    more is not the input of a call (`Call.size_lt`); here it is rejected.

    The case is needed: `calldatasize()` is a 256-bit word, so the code would accept a string that
    is `2^256` bytes longer than an encoding, and `Garbage` would be false. -/
def runOn (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash) (v : U256)
    (cd : Bytes) : Res :=
  if h : cd.size < 2 ^ 256 then Meaning.run A fmp W P H ⟨cd, v, h⟩ else .reject

/-- On the calldata of a call, `runOn` is the meaning of the code on the call. -/
theorem runOn_call (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash)
    (call : Call) : runOn A fmp W P H call.value call.calldata = Meaning.run A fmp W P H call :=
  dite_eq_left call.size_lt

/-- The environment of `Meaning.run` is `callEnv`. -/
theorem callEnv_eq (W : ExecEnv) (H : Halo2.Hash) (call : Call) :
    (Shell.callState W H call).env = callEnv W H call.value call.calldata := rfl

/-! ### Points and public inputs -/

section Points
variable {G : Type}

/-- Word `j` of a point's 128-byte form. -/
def ptWord (g1 : G1Codec G) (Q : G) (j : ℕ) : U256 := wordFrom (g1.toEip Q).data.toList (32 * j)

/-- **The slots `reg[i … i+3]` hold the point `Q`**, in the 128-byte form of the precompiles. -/
def RepPt (g1 : G1Codec G) (reg : RegionName) (i : ℕ) (Q : G) (σ : Store) : Prop :=
  ∀ j < 4, σ (.mem reg (i + j)) = ptWord g1 Q j

end Points

/-- **The calldata holds the public inputs** `inst`: as many as the plan says, each as its canonical
    word, from `INSTANCE_CPTR` on. It does not look at the store. True of the calldata of an
    encoding (`instCd_of_calldataOf`, `Stages/Entry/Calldata.lean`). -/
def InstCd (env : ExecEnv) (p : Midfall.Gen.Plan) (inst : Array (Fr r)) : Prop :=
  inst.size = p.ni ∧
    ∀ j < p.ni, wordFrom env.calldata (p.layout.instanceCptr + 32 * j) = wd (inst.getD j 0)

/-! ### The key -/

section Key
variable {G₁ G₂ : Type}

/-- The word of the region `vk` at the address `a`. -/
def vkIx (p : Midfall.Gen.Plan) (a : ℕ) : ℕ := (a - p.layout.vkMptr) / 32

/-- **The words of the key that the Lagrange block reads**: `n⁻¹`, `ω`, and `ω^(-l)`, where `l` is
    the number of rows from the last usable one to the end. -/
structure RepRoots (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr r) G₁) (σ : Store) : Prop where
  /-- The inverse of the number of rows, computed from the plan's `k`. The key's own
      `barycentricWeight`, which the Reference uses, does not enter. -/
  nInv : σ (.mem "vk" (VkSlot.word .nInv)) = wd (((2 ^ p.protocol.k : ℕ) : Fr r)⁻¹)
  /-- The root of unity. -/
  omega : σ (.mem "vk" (VkSlot.word .omega)) = wd vk.domain.omega
  /-- The root of the last usable row. -/
  omegaInvToL : σ (.mem "vk" (VkSlot.word .omegaInvToL)) =
    wd (vk.domain.omegaInv ^ p.protocol.rotationLast)

/-- **The region `vk` holds the key**: every word of the payload is the word of the value of the
    typed key `vk`, of the parameters, of the plan, or of the quotient's code `c`.

    `g1` and `c₂` are the encodings of the two groups, `gen` is the generator of `G₁`. The four
    words of the accumulator's encoding and the certificate's hash are plain numbers; the code reads
    them only in the header checks. -/
structure RepKey (g1 : G1Codec G₁) (c₂ : G2Enc G₂) (gen : G₁) [Inv G₂]
    (params : ParamsVerifierKZG G₁ G₂) (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr r) G₁)
    (c : QuotientCode) (σ : Store) : Prop extends RepRoots p vk σ where
  /-- The digest of the key: the transcript's first word. -/
  digest : σ (.mem "vk" (VkSlot.word .digest)) = wd vk.transcriptRepr
  /-- The number of public inputs. -/
  numInstances : σ (.mem "vk" (VkSlot.word .numInstances)) = BitVec.ofNat 256 p.ni
  /-- The logarithm of the number of rows. -/
  k : σ (.mem "vk" (VkSlot.word .k)) = BitVec.ofNat 256 p.protocol.k
  /-- The inverse of the root of unity. -/
  omegaInv : σ (.mem "vk" (VkSlot.word .omegaInv)) = wd vk.domain.omegaInv
  /-- The accumulator's encoding: whether there is one, its offset, its limbs, their bits. -/
  acc : ∀ j < 4, σ (.mem "vk" (VkSlot.word .hasAccumulator + j)) = BitVec.ofNat 256
    ((p.input.config.accumulator.map fun e =>
      [1, e.offset, e.numLimbs, e.numLimbBits].getD j 0).getD 0)
  /-- The hash of the quotient's certificate. -/
  certHash : σ (.mem "vk" (VkSlot.word .certHash)) = BitVec.ofNat 256 c.certHash
  /-- The generator of `G₁`. -/
  g1Base : RepPt g1 "vk" (VkSlot.word .g1) gen σ
  /-- The generator of `G₂`: the inverse of the point the Reference pairs the right side with. -/
  g2 : ∀ j < 8, σ (.mem "vk" (VkSlot.word .g2 + j)) =
    wordFrom (c₂.toEip params.nG2Prepared⁻¹).data.toList (32 * j)
  /-- Minus the secret's point. -/
  negSG2 : ∀ j < 8, σ (.mem "vk" (VkSlot.word .negSG2 + j)) =
    wordFrom (c₂.toEip params.sG2Prepared⁻¹).data.toList (32 * j)
  /-- The constants of the quotient's program. -/
  consts : ∀ j < p.quotient.consts,
    σ (.mem "vk" (vkHeaderWords + j)) = BitVec.ofNat 256 (c.consts.getD j 0)
  /-- The quotient's program, filled up with zeros. -/
  program : ∀ j < p.quotient.programWords,
    σ (.mem "vk" (vkHeaderWords + p.quotient.consts + j)) = wordFrom c.program.data.toList (32 * j)
  /-- The commitments of the fixed columns. -/
  fixed : ∀ i < p.protocol.fixedColumns,
    RepPt g1 "vk" (vkIx p (p.fixedCom i)) (vk.fixedCommitments.getD i gen) σ
  /-- The commitments of the permutation's columns. -/
  perm : ∀ i < p.protocol.permColumns,
    RepPt g1 "vk" (vkIx p (p.layout.permCommsBase p.protocol.permColumns + g1Bytes * i))
      (vk.permutation.commitments.getD i gen) σ

end Key

/-! ### After the accumulator's check -/

section Acc
variable {G : Type}

/-- The word of the region `data` of a slot after `THETA_MPTR`. -/
def slotIx (p : Midfall.Gen.Plan) (s : ThetaSlot) : ℕ :=
  dataIx p.layout.challengeMptr (p.layout.slot s)

/-- **What the accumulator's check leaves**: its two points at `ACC_LHS_MPTR` and `ACC_RHS_MPTR`;
    nothing without an accumulator. -/
def RepAcc (g1 : G1Codec G) (p : Midfall.Gen.Plan) : Option (G × G) → Store → Prop
  | none, _ => True
  | some (L, R), σ => RepPt g1 "data" (slotIx p .accLhs) L σ ∧
      RepPt g1 "data" (slotIx p .accRhs) R σ

/-- **The slots the accumulator's check may change**: the two points, and the input of its
    multiplications in the scratch region `inv`: one pair of five words for the point and one for
    each scalar of the tail. None without an accumulator. -/
def accW (p : Midfall.Gen.Plan) (k : Slot) : Prop :=
  ∃ A, p.acc = some A ∧
    ((∃ j < 4, k = .mem "data" (slotIx p .accLhs + j)) ∨
      (∃ j < 4, k = .mem "data" (slotIx p .accRhs + j)) ∨
      ∃ j < 5 * (A.tail.length + 1), k = .mem "inv" (A.scratchIx + j))

end Acc

/-! ### After the Lagrange block -/

/-- **What the Lagrange block leaves**: six words from `X_N_MPTR` on. The second is `(x^n - 1)⁻¹`,
    which the typed values determine and no later section of the version 1 profile reads. -/
structure RepLagr (p : Midfall.Gen.Plan) (b : Lagr (Fr r)) (σ : Store) : Prop where
  /-- `x^n`. -/
  xn : σ (.mem "data" (slotIx p .xN)) = wd b.xn
  /-- `(x^n - 1)⁻¹`. -/
  xnInv : σ (.mem "data" (slotIx p .xNMinus1Inv)) = wd (b.xn - 1)⁻¹
  /-- The Lagrange value of the last usable row. -/
  lLast : σ (.mem "data" (slotIx p .lLast)) = wd b.lLast
  /-- The sum over the rows after it. -/
  lBlind : σ (.mem "data" (slotIx p .lBlind)) = wd b.lBlind
  /-- The Lagrange value of row 0. -/
  l0 : σ (.mem "data" (slotIx p .l0)) = wd b.l0
  /-- The evaluation of the public inputs. -/
  instEval : σ (.mem "data" (slotIx p .instanceEval)) = wd b.instEval

/-- **The slots the Lagrange block may change**: its table, from `X_N_MPTR` on, one word for each
    denominator and one for `x^n - 1` (at least the six results); and the scratch of the batch
    inversion, the products of all inputs but two and a frame of six words.

    The table is not in the memory layout (docs/contract-improvements.md, F1): it lies over the
    slots after `X_N_MPTR`, and it reaches the word `Q_EVAL_CPTR_MPTR` as soon as
    `26 + den ≥ 201`. -/
def lagrangeW (p : Midfall.Gen.Plan) (k : Slot) : Prop :=
  (∃ e ≤ max p.lagrange.den 5, k = .mem "data" (p.lagrange.tab e)) ∨
    ∃ j < p.lagrange.den + 5, k = .mem "inv" j

/-! ### The proof's messages in the calldata -/

/-- The bytes a message takes in the calldata. -/
def widthOf : WireSlot → ℕ
  | .g1 => 128
  | .fr => 32

/-- **Where message `i` of the kinds `K` starts in the calldata.** -/
def slotOffset (K : List WireSlot) (i : ℕ) : ℕ := proofCptr + ((K.take i).map widthOf).sum

/-- **The kinds of the proof's messages, from the counts of the plan**: the commitments and the
    limbs, the evaluations, the commitment to `f`, one evaluation for each point set, the last
    proof. It is the schedule of the Reference (`planKinds_eq_schedule`,
    `Stages/Entry/Kinds.lean`). -/
def planKinds (p : Midfall.Gen.Plan) : List WireSlot :=
  List.replicate p.layout.commitmentG1s .g1 ++ List.replicate p.layout.numEvals .fr ++ [.g1] ++
    List.replicate p.layout.numPointSets .fr ++ [.g1]

/-! ### The relation at the entry -/

/-- **The relation at the entry of the main block's sections** (`goodPath_of_sections`), for
    the calldata `cd`: the typed input `a` is the public inputs and the messages; there are as many
    inputs as the plan says, the messages have the plan's kinds, `cd` is their encoding, and the
    store holds the key.

    The first three parts do not look at the store, so every section keeps them. A section that
    reads a word of the calldata gets it from `InstCd` (public inputs) or from `cd_msg`
    (messages; `Stages/Entry/Calldata.lean`). -/
structure RepEntry {G₁ G₂ : Type} [Inv G₂] (g1 : G1Codec G₁) (c₂ : G2Enc G₂) (gen : G₁)
    (params : ParamsVerifierKZG G₁ G₂) (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr r) G₁)
    (c : QuotientCode) (cd : Bytes) (a : St0 (Fr r) G₁) (σ : Store) : Prop where
  /-- As many public inputs as the plan says. -/
  ni : a.1.size = p.ni
  /-- Messages of the plan's kinds, in the plan's order. -/
  kinds : a.2.map Msg.slot = planKinds p
  /-- The calldata is the encoding of the inputs. -/
  cd : cd = calldataOf g1 a.2 (a.1.toList.map frWord)
  /-- The region `vk` holds the key. -/
  key : RepKey g1 c₂ gen params p vk c σ

end Midfall.Proofs.Algebra.Stages
