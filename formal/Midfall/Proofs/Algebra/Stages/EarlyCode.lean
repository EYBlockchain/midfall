import Midfall.Gen.Shell
import Midfall.Proofs.Algebra.Stages.EarlyRel
import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Proofs.Algebra.Stages.OpeningRel

/-!
# Midfall.Proofs.Algebra.Stages.EarlyCode: the assembled contract, cut into its sections

## Purpose
The statements on the entry, the accumulator, the Lagrange block and garbage (`Stages/Entry/`,
`Stages/Accumulator/`, `Stages/Lagrange/`, `Stages/Garbage/`) speak about the code of a whole
contract. This file says which contract that is (`Assembled`), and that its main block is the
sections of the chain, one after the other (`main_code`).

## Main definitions
* `Assembled`: **what the algebra reads from an assembled contract**: the plan it was made from,
  its two blocks, its helpers, its payload, and three facts on its memory layout.
* `ShapeOk`: the shape of the calldata, as the contract checks it. `entryV`, `entryS`: the variables
  and the store after the key load.
* `accC`: the code of the accumulator's check; empty without an accumulator.
* `AccHelpers`: the helpers of that check are in the table of functions.
* `entryC`: the main block up to the key load. `restC`: the main block after it.
* `LagrIn`: what the Lagrange block reads.
* `coordHi`, `coordLo`, `pointWords`: the words that the accumulator's decoder leaves.
* `lagV1` … `lagV5`, `TabIs`: the variables and the table at the cuts of the Lagrange block.

## Main statements
* `main_code`: the main block is `entryC`, then the accumulator's check, the transcript, the
  Lagrange block, the quotient block, the linearization, the opening, the batching, the verdict.
* `batchInvert_table`, `accHelpers_table`: the main block's table of functions has the helper of the
  batch inversion and those of the accumulator's check.

## Proof strategy
`main_code`: the list of parts is unfolded; `openingC` is by definition the code of its part, and
`finalPairing_split` cuts the last two. `accHelpers_table`: the table is seven helpers, then the
accumulator's, then the quotient's; the names of the first two groups are different texts.

## Assumptions
None. `Assembled` is a hypothesis of the statements that use it; the generator's output satisfies it
(`assembled_of_gen`, `Stages/Glue/OfGen.lean`).

## Not covered
The text of the contract and the lowering of the code to Yul: `Midfall/Proofs/Lowering`.

## References
`Midfall/Gen/Main.lean` (`MainPlan.parts`), `Midfall/Gen/Plan/Blocks.lean` (`Plan.main`,
`Plan.keyLoad`), `Midfall/Gen/Plan/Key.lean`; docs/SKELETON.md §2, §5.3.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Reference
open Midfall.Ir (ACode Ctx Fns PFn Slot Store toACodeL semL)
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientBlock guardPC partsCode partsFns)

/-! ### The assembled contract -/

/-- **The contract `A` was assembled from the plan `p`**, for the generator's input `I`.

    `z` are the sizes of the quotient's program, `c` its code in the payload, `Q` its part of the
    main block, `codehash` the number that the contract compares the key contract's hash with. `H`
    is the hash function of the statement: the generator must compute `codehash` with it, not with
    a fixed Keccak, because `Statements.Algebra` is for every `H`. -/
structure Assembled (H : Halo2.Hash) (I : GenInput) (z : QuotientSizes) (p : Plan)
    (c : QuotientCode) (Q : QuotientBlock) (codehash : ℕ) (A : Artifacts) : Prop where
  /-- The planner accepted the input. -/
  plan : Plan.of I z = .ok p
  /-- The payload is the key contract's code after its first byte. -/
  key : ∃ name K, p.keyPlan c name = .ok K ∧ A.payload = K.runtime.tail
  /-- The pinned number is the hash of the key contract's code. -/
  hash : BitVec.ofNat 256 codehash = H ⟨(0xfe :: A.payload).toArray⟩
  /-- The first assembly block. -/
  headCode : A.headCode = toACodeL (Midfall.Ir.abiGuardPC p.layout.numInstanceCptr)
  /-- The main block. -/
  code : A.code = partsCode (p.main codehash c.certHash Q).parts
  /-- The table of functions. -/
  fns : A.ctx.F = partsFns (p.main codehash c.certHash Q).parts
  /-- The region of the key. -/
  vk : A.ctx.L.region "vk" = ⟨p.layout.vkMptr, p.layout.payloadWords⟩
  /-- The scratch of the batch inversion goes from the end of the slots to the end of the memory. -/
  inv : A.ctx.L.region "inv" = ⟨p.layout.selectorAccMptr,
    (p.layout.traceMptr - p.layout.selectorAccMptr) / 32⟩
  /-- The word of the free-memory pointer, which only the raised layout reads. -/
  fmp : I.render.layout = .raised → A.ctx.L.region "fmp" = ⟨0x40, 1⟩
  /-- The key load copies the payload into the region of the key. -/
  rom : A.ctx.L.rom = some ⟨"vk", "vk", A.payload.toArray⟩

/-! ### The shape of the calldata -/

/-- **The calldata `cd` has the shape of an encoding**: its length, the two head words, the proof's
    length and the number of public inputs, as the contract compares them. These are all the checks
    before the transcript; they do not look at the proof's bytes. -/
structure ShapeOk (cd : List UInt8) (p : Plan) : Prop where
  /-- It ends with the last public input. -/
  size : cd.length = p.layout.instanceCptr + 32 * p.ni
  /-- The proof is the first argument, right after the head. -/
  proofHead : YulSemantics.EVM.wordFrom cd 0x04 = 0x40
  /-- The public inputs are where the contract reads them. -/
  instHead : YulSemantics.EVM.wordFrom cd 0x24 = BitVec.ofNat 256 (p.layout.numInstanceCptr - 4)
  /-- The proof has the plan's length. -/
  proofLen : YulSemantics.EVM.wordFrom cd 0x44 = BitVec.ofNat 256 p.layout.proofLen
  /-- As many public inputs as the plan says. -/
  ni : YulSemantics.EVM.wordFrom cd p.layout.numInstanceCptr = BitVec.ofNat 256 p.ni

/-- The variables after the key load. -/
def entryV (W : ExecEnv) : Midfall.Ir.Vars := ("success", 1) :: ("r", rW) :: Shell.entryVars W

/-- **The store after the key load**: the payload is in the region `vk`. -/
def entryS (A : Artifacts) (fmp : U256) (p : Plan) : Store :=
  Store.setCd (Shell.entryStore A.ctx.L fmp) "vk" 0 p.layout.payloadWords 0 A.payload

/-! ### The sections -/

/-- **The code of the accumulator's check**, with the call numbers 0 and 1. -/
def accC (p : Plan) : List ACode :=
  toACodeL (match p.acc with
    | some A => Midfall.Ir.accPrecheckPC (Midfall.Ir.accValidateI A 0)
    | none => [])

/-- **The helpers of the accumulator's check** are in the table of functions, as they are printed.
    Without an accumulator only the decoders are printed, and nothing calls them. -/
def AccHelpers (C : Ctx) (p : Plan) : Prop :=
  ∀ f ∈ Midfall.Ir.accHelpersPF p.acc, C.F.lookup f.name = some (PFn.sig f).2

/-- **The main block up to the key load**: the guard of the raised layout, the two variables, the
    key's check and load with the checks on the calldata's shape. -/
def entryC (p : Plan) (codehash certHash : ℕ) : List ACode :=
  toACodeL (guardPC p.input.render.layout) ++ (toACodeL Midfall.Ir.rAndSuccessPC ++
    toACodeL [Midfall.Ir.vkLoadPC (p.keyLoad codehash certHash)])

/-- The number of the Lagrange block's first precompile call. -/
def lagrangeSite (p : Plan) : ℕ := if p.acc.isSome then 2 else 0

/-- **The main block after the key load**, section by section. -/
def restC (p : Plan) (Q : QuotientBlock) : List ACode :=
  let s := lagrangeSite p
  accC p ++ (toACodeL (Midfall.Ir.transcriptPC p.transcript) ++
    (toACodeL (Midfall.Ir.lagrangePC p.lagrange s) ++
      (toACodeL [Midfall.Ir.Qvm.quotientBlockPC Q.cfg Q.prog Q.parts] ++
        (toACodeL [Midfall.Ir.linearizationPC p.lin] ++
          (openingC p (s + 2) ++ (batchC p (s + 2 + p.fEval.sets.length + 5) ++
            verdictC p (s + 2 + p.fEval.sets.length + 5)))))))

/-- The accumulator's part of the main block. -/
theorem accPart_code (p : Plan) (codehash certHash : ℕ) (Q : QuotientBlock) :
    toACodeL (p.main codehash certHash Q).accPart = accC p := by
  unfold accC
  show toACodeL (Midfall.Gen.MainPlan.accPart _) = _
  unfold Midfall.Gen.MainPlan.accPart
  show toACodeL (match p.acc with | some A => _ | none => _) = _
  cases p.acc <;> rfl

/-- **The main block is its sections in order**: up to the key load, then the rest.

    Proved by unfolding the list of parts: helpers and blank lines have no code. -/
theorem main_code (p : Plan) (codehash certHash : ℕ) (Q : QuotientBlock) :
    partsCode (p.main codehash certHash Q).parts = entryC p codehash certHash ++ restC p Q := by
  have hb := finalPairing_split p (lagrangeSite p + 2 + p.fEval.sets.length + 5)
  have hm : partsCode (p.main codehash certHash Q).parts =
      toACodeL (guardPC p.input.render.layout) ++ (toACodeL Midfall.Ir.rAndSuccessPC ++
        ((Midfall.Ir.vkLoadPC (p.keyLoad codehash certHash)).toACode :: (accC p ++
          (toACodeL (Midfall.Ir.transcriptPC p.transcript) ++
            (toACodeL (Midfall.Ir.lagrangePC p.lagrange (lagrangeSite p)) ++
              ((Midfall.Ir.Qvm.quotientBlockPC Q.cfg Q.prog Q.parts).toACode ::
                ((Midfall.Ir.linearizationPC p.lin).toACode ::
                  (openingC p (lagrangeSite p + 2) ++
                    (toACodeL (Midfall.Ir.finalPairingPC p.pairing p.acc.isSome
                        (lagrangeSite p + 2 + p.fEval.sets.length + 5)) ++
                      toACodeL (Midfall.Ir.finalPC p.pairing.lowMptr)))))))))) := by
    rw [← accPart_code p codehash certHash Q]
    simp only [partsCode, Midfall.Gen.MainPlan.parts, Midfall.Gen.MainPlan.helperParts,
      List.flatMap_cons, List.flatMap_nil, Midfall.Gen.MainPart.acode, List.nil_append,
      List.append_nil, List.cons_append, toACodeL, openingC]
    rfl
  rw [hm, hb]
  simp only [entryC, restC, toACodeL, List.append_assoc, List.cons_append, List.nil_append]

/-! ### The helpers -/

/-- The helper `batch_invert` is in the table of the main block. -/
theorem batchInvert_table (p : Plan) (codehash certHash : ℕ) (Q : QuotientBlock) :
    (partsFns (p.main codehash certHash Q).parts).lookup "batch_invert" =
      some (PFn.sig (Midfall.Ir.batchInvertPF (p.lagrange.batchAt 0))).2 := rfl

/-- The first seven helpers of the main block. -/
def firstHelpers (p : Plan) : Fns :=
  [Midfall.Ir.scalarInvPF p.invFrame 0, Midfall.Ir.transcriptInitPF p.transcript.transcriptMptr,
    Midfall.Ir.commonWordPF 0, Midfall.Ir.g1PF 0,
    Midfall.Ir.squeezePF p.transcript.transcriptMptr 0 "data" 0,
    Midfall.Ir.batchInvertPF (p.lagrange.batchAt 0),
    Midfall.Ir.ecPairingPF p.pairing 0 0 0].map PFn.sig

/-- The table of the main block: seven helpers, the accumulator's, the quotient's. -/
theorem table_eq (p : Plan) (codehash certHash : ℕ) (Q : QuotientBlock) :
    partsFns (p.main codehash certHash Q).parts = firstHelpers p ++
      ((Midfall.Ir.accHelpersPF p.acc).map PFn.sig ++ Q.helpers.map PFn.sig) := by
  simp only [partsFns, Midfall.Gen.MainPlan.parts, Midfall.Gen.MainPlan.helperParts,
    List.flatMap_cons, List.flatMap_nil, Midfall.Gen.MainPart.table, List.nil_append,
    List.append_nil, List.cons_append]
  rfl

/-- A decoder is found in every table that starts with other names and goes on with the decoders:
    their five names are different, whatever the encoding's kind. -/
theorem decoder_lookup (kind : Midfall.Ir.AccKind) (n i : ℕ) (f : PFn)
    (hf : f ∈ Midfall.Ir.accDecodersPF kind n i) (p : Plan) (last : Fns) :
    (firstHelpers p ++ ((Midfall.Ir.accDecodersPF kind n i).map PFn.sig ++ last)).lookup f.name =
      some (PFn.sig f).2 := by
  simp only [Midfall.Ir.accDecodersPF, List.mem_cons, List.not_mem_nil, or_false] at hf
  cases kind <;> rcases hf with rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The helpers of the accumulator's check are in the table of the main block. -/
theorem accHelpers_table (L : Midfall.Ir.Layout) (p : Plan) (codehash certHash : ℕ)
    (Q : QuotientBlock) : AccHelpers ⟨L, partsFns (p.main codehash certHash Q).parts⟩ p := by
  intro f hf
  show (partsFns (p.main codehash certHash Q).parts).lookup f.name = _
  rw [table_eq]
  cases ha : p.acc with
  | none => rw [ha] at hf; exact decoder_lookup _ _ _ f hf p _
  | some A =>
      rw [ha] at hf
      rcases List.mem_append.mp hf with hd | hv
      · show (firstHelpers p ++ (((Midfall.Ir.accDecodersPF A.kind A.limbs A.lhs.ix ++
          [Midfall.Ir.accValidatePF A 0]).map PFn.sig) ++ _)).lookup f.name = _
        rw [List.map_append, List.append_assoc]
        exact decoder_lookup _ _ _ f hd p _
      · rw [List.mem_singleton] at hv
        subst hv
        show (firstHelpers p ++ (((Midfall.Ir.accDecodersPF A.kind A.limbs A.lhs.ix ++
          [Midfall.Ir.accValidatePF A 0]).map PFn.sig) ++ _)).lookup _ = _
        cases A.kind <;> rfl

/-! ### The input of the Lagrange block -/

/-- **What the Lagrange block reads**: the public inputs in the calldata, the three words of the
    key's domain, and the evaluation challenge `x`. -/
def LagrIn {G : Type} (env : ExecEnv) (p : Plan) (vk : VerifyingKey (Fr r) G)
    (a : Array (Fr r) × Reads (Fr r) G) (σ : Store) : Prop :=
  InstCd env p a.1 ∧ RepRoots p vk σ ∧ σ (.mem "data" (slotIx p .x)) = wd a.2.x

/-! ### The words of a decoded point -/

/-- A coordinate as two words: the high word (below `2^128`) and the low one. -/
def coordHi (x : ℕ) : U256 := BitVec.ofNat 256 (x / 2 ^ 256)
/-- The low word of a coordinate. -/
def coordLo (x : ℕ) : U256 := BitVec.ofNat 256 (x % 2 ^ 256)

/-- What the decoder of a point leaves for the four words `a0 … a3` of a side: four words, or a
    refusal. For a point pair the flag does not exist (`flag = none`). -/
def pointWords (flag : Option ℕ) (a0 a1 a2 a3 : ℕ) : Option (ℕ → U256) :=
  if flag = some 1 then some fun _ => 0
  else if flag = none ∨ flag = some 0 then
    match accCoord a0 a1, accCoord a2 a3 with
    | some x, some y => if x = 0 ∧ y = 0 then none else
        some fun j => [coordHi x, coordLo x, coordHi y, coordLo y].getD j 0
    | _, _ => none
  else none

/-! ### The variables at the cuts of the Lagrange block

The block is six pieces. Between them the variables are known exactly; the lists below are what each
piece adds in front of the variables `V` at the start of the block. -/

/-- After `xPowPC`: `k`, `x` and `x^(2^k)`. -/
def lagV1 (P : Midfall.Ir.LagrangePlan) (x : Fr r) (V : Midfall.Ir.Vars) :
    Midfall.Ir.Vars :=
  ("x_n", wd (x ^ 2 ^ P.k)) :: ("x", wd x) :: ("k", BitVec.ofNat 256 P.k) :: V

/-- The address after the table's last denominator, where the word `x^n - 1` is. -/
def lagEnd (P : Midfall.Ir.LagrangePlan) : U256 := BitVec.ofNat 256 (P.xN + 32 * P.den)

/-- After `denominatorsPC`: `ω`, the two cursors, `x^n - 1`. The cursor `mptr` is at the end. -/
def lagV2 (P : Midfall.Ir.LagrangePlan) (x ω : Fr r) (V : Midfall.Ir.Vars) :
    Midfall.Ir.Vars :=
  ("x_n_minus_1", wd (x ^ 2 ^ P.k - 1)) :: ("mptr_end", lagEnd P) :: ("mptr", lagEnd P) ::
    ("omega", wd ω) :: lagV1 P x V

/-- After `lagrangeValuesPC`: the common factor `(x^n - 1) · n⁻¹`. -/
def lagV3 (P : Midfall.Ir.LagrangePlan) (x ω ν : Fr r) (V : Midfall.Ir.Vars) :
    Midfall.Ir.Vars :=
  ("l_i_common", wd ((x ^ 2 ^ P.k - 1) * ν)) :: lagV2 P x ω V

/-- After `lBlindPC`: the sum `b` over the entries `1 … l-1`, and the cursor at entry `l`. -/
def lagV4 (P : Midfall.Ir.LagrangePlan) (x ω ν b : Fr r) (V : Midfall.Ir.Vars) :
    Midfall.Ir.Vars :=
  ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * P.numNegLagranges)) :: ("l_blind", wd b) ::
    lagV3 P x ω ν V

/-- After `instanceEvalPC`: the evaluation `s` of the public inputs, the cursor behind them. -/
def lagV5 (P : Midfall.Ir.LagrangePlan) (x ω ν b s : Fr r) (V : Midfall.Ir.Vars) :
    Midfall.Ir.Vars :=
  ("instance_eval", wd s) ::
    ("l_i_cptr", BitVec.ofNat 256 (P.xN + 32 * (P.numNegLagranges + P.numInstances))) ::
      ("l_blind", wd b) :: lagV3 P x ω ν V

/-- **The table holds the values `u`**: word `e` for every `e < P.den`. -/
def TabIs (P : Midfall.Ir.LagrangePlan) (u : ℕ → Fr r) (σ : Store) : Prop :=
  ∀ e < P.den, σ (.mem "data" (P.tab e)) = wd (u e)

end Midfall.Proofs.Algebra.Stages
