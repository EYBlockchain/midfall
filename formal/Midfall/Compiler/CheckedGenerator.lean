import Midfall.Generator.Certified

/-!
Checked QVM generation over the existing generator and V3 validity predicate.
The partial compiler may reject an output the raw generator would return.
The observation theorem requires an independent proof of the body lowering.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics YulSemantics.EVM Midfall.Yul Midfall.Yul.Bridge
open Midfall.LoweringV2 Midfall.Generator.Certified

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The branch's current validity predicate logically excludes Direct. A checked
    Direct generator needs a mode-specific replacement for this conjunct. -/
theorem v3_excludes_direct {r : Render p G₁ G₂ Gₜ} (hv : LoweringV3.ValidV3 r) :
    r.model.quotientDirect = none := by
  have hp := LoweringV3.programOkB_of_valid hv
  simp only [LoweringV3.programOkB, LoweringV3.programOkCore, Bool.and_eq_true] at hp
  have hcc := hp.1.1.1.1.1.1.1.1.1.1.1.2
  simp only [LoweringV3.constsCoherent, Bool.and_eq_true] at hcc
  exact Option.isNone_iff_eq_none.mp hcc.1.1.1.1

/-- The input part of `SupportedInput`. The count and generated-stack bounds
    are checked below. Codec laws are propositions, not tests on one key. -/
structure InputProfile (gi : GenInput p G₁ G₂ Gₜ) : Prop where
  advice : gi.vk.cs.numAdviceColumns ≠ 0
  instShape : gi.vk.cs.numInstanceColumns = 2 ∧ gi.cfg.numCommittedInstances = 1
  noRotInst : ∀ q ∈ gi.vk.cs.instanceQueries.toList, q.2.int = 0
  singlePhase : gi.vk.cs.numChallenges = 0
  hLimbs : gi.vk.domain.getQuotientPolyDegree = gi.vk.csDegree - 1
  vkPoints : ∀ C ∈ gi.vk.fixedCommitments.toList ++ gi.vk.permutation.commitments.toList,
    Midfall.LoweringV2.ptReadable (gi.E.g1.toEip C)
  production : gi.flags.trace = false ∧ gi.flags.gasCheckpoints = false
  wf : gi.vk.WellFormed Features.solidity
  noAcc : gi.cfg.accumulator = none
  embeddedQuotient : gi.flags.externalQuotient = false ∧ gi.flags.expectedQuotient = none
  separateVk : gi.flags.separate = true
  modulus : p = frModulusConstant
  truncWidth : Halo2.divCeil (Halo2.divCeil gi.E.field.numBits 8) 2 = 16
  domainN : gi.vk.domain.n = 2 ^ gi.vk.domain.k
  baryWeight : gi.vk.domain.barycentricWeight = ((2 ^ gi.vk.domain.k : ℕ) : Fr p)⁻¹
  omegaInvMul : gi.vk.domain.omegaInv * gi.vk.domain.omega = 1
  omegaOrder : orderExactly gi.vk.domain.omega gi.vk.domain.n
  g1Codec : ∀ Q : G₁, ∃ ws : List Word256, g1ToU256s (gi.codecs.g1Repr Q) = .ok ws ∧
    ws.length = 4 ∧
    ws.foldl (init := Bytes.empty) (fun acc w => ByteArray.append acc (wordToBytesBE w)) =
      gi.E.g1.toEip Q
  g2Codec : ∀ Q : G₂, ∃ ws : List Word256, g2ToU256s (gi.codecs.g2Repr Q) = .ok ws ∧
    ws.length = 8 ∧
    ws.foldl (init := Bytes.empty) (fun acc w => ByteArray.append acc (wordToBytesBE w)) =
      gi.encG2 Q
  deltaLiteral : gi.E.delta.val = Inline.natOfLiteral gi.frDelta
  sizeBound : gi.cfg.numInstances < 2 ^ 64 ∧ gi.vk.domain.k < 64

/-- Check the eight header claims directly. This also checks the serialization
    at runtime without relying on a separate proof of domain validity. -/
def headerCheck (r : Render p G₁ G₂ Gₜ) : Bool :=
  (LoweringV3.payloadWord r.pv vkHeaderTemplateSlotsDefault.vkDigest ==
    frWord r.vk.transcriptRepr) &&
  (LoweringV3.payloadScalarsB r.pv r.cfg.numInstances r.vk.domain.k
    r.vk.domain.omega r.vk.domain.omegaInv r.plan.meta_.rotationLast r.cfg.accumulator).all id

/-- Scan fuel is a compilation budget. It is unrelated to EVM gas. -/
def programChecks (fuel : Nat) (r : Render p G₁ G₂ Gₜ) : Bool :=
  let b := r.prog 0 0
  LoweringV3.programOkB r &&
    LoweringV3.gasScan fuel (.b b) &&
    LoweringV3.gasFreeScan fuel (.b b) &&
    LoweringV3.exitDisciplineFuel fuel b &&
    LoweringV3.programFitB r.pv r.model &&
    noWritersFuel fuel b

/-- The V3 stack inequality alone does not certify the quotient interpreter. -/
def stackCheck (o : CertOut) : Bool :=
  match quotientBuildOf o.out.plan with
  | none => false
  | some b => decide (b.maxStack ≤ b.bytes.size)

variable [DecidableEq G₂]

/-- A partial compiler. Only the original output can be returned. -/
def generateChecked (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) : Option CertOut :=
  match generate gi with
  | .error _ => none
  | .ok o =>
    if countBoundB gi && stackCheck o && headerCheck (renderOf gi o) &&
        programChecks fuel (renderOf gi o) then some o
    else none

private theorem supported {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut}
    (h : InputProfile gi) (hg : Generates gi o)
    (hc : countBoundB gi = true) (hs : stackCheck o = true) : SupportedInput gi := by
  refine { h with countBound := countBound_of_b hc, stackBound := ?_ }
  intro o' hg' b hb
  have heq : o' = o := Except.ok.inj (hg'.symm.trans hg)
  subst o'
  unfold stackCheck at hs
  rw [hb] at hs
  exact of_decide_eq_true hs

private theorem payload {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut}
    (hg : Generates gi o) (hs : SupportedInput gi)
    (hh : headerCheck (renderOf gi o) = true) : LoweringV3.PayloadAgrees (renderOf gi o) := by
  simp only [headerCheck, LoweringV3.payloadScalarsB, List.all_cons, List.all_nil,
    id_eq, Bool.and_eq_true, beq_iff_eq] at hh
  obtain ⟨hd, hn, hk, hi, hw, hwi, hwl, ha, _⟩ := hh
  exact {
    digest := hd, numInstances := hn, k := hk, nInv := hi
    omega := hw, omegaInv := hwi, omegaInvToL := hwl, accWords := ha
    constantsLength := payload_constantsLength hg hs
    g1Base := payload_g1Base hg hs, g2Base := payload_g2Base hg hs
    negSG2 := payload_negSG2 hg hs, fixedComms := (payload_comms hg hs).1
    permutationComms := (payload_comms hg hs).2 }

private theorem valid {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut} {fuel : Nat}
    (hg : Generates gi o) (hs : SupportedInput gi)
    (hh : headerCheck (renderOf gi o) = true)
    (hp : programChecks fuel (renderOf gi o) = true) : LoweringV3.ValidV3 (renderOf gi o) := by
  simp only [programChecks, Bool.and_eq_true] at hp
  obtain ⟨⟨⟨⟨⟨hok, hgas⟩, hfree⟩, hexit⟩, hfit⟩, hw⟩ := hp
  exact {
    generated := generated_of hg
    inputs := ⟨rfl, rfl, rfl, rfl⟩
    program := ⟨hok, ⟨fuel, hgas⟩, ⟨fuel, hfree⟩, ⟨fuel, hexit⟩,
      LoweringV3.programFitB_eq_true_iff.mp hfit⟩
    noWriters := ⟨fuel, hw⟩
    env := {
      modulus := hs.modulus, truncWidth := hs.truncWidth
      domainN := ⟨hs.domainN, env_k hg hs⟩, baryWeight := hs.baryWeight
      omegaInvMul := hs.omegaInvMul, omegaOrder := hs.omegaOrder
      negLagranges := env_negLagranges hg hs, nG2 := env_nG2 hg hs, sG2 := rfl
      vkDigestWord := (payload hg hs hh).digest }
    payload := payload hg hs hh
    supported := {
      advice := hs.advice, instShape := hs.instShape, noRotInst := hs.noRotInst
      singlePhase := hs.singlePhase, hLimbs := hs.hLimbs, vkPoints := hs.vkPoints
      layout := supported_layout hg hs, production := hs.production, wf := hs.wf
      noAcc := hs.noAcc, embeddedQuotient := hs.embeddedQuotient, separateVk := hs.separateVk } }

/-- No validity or output premise beyond a successful call to the new compiler. -/
theorem generateChecked_sound {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut} {fuel : Nat}
    (hi : InputProfile gi) (h : generateChecked fuel gi = some o) :
    Generates gi o ∧ LoweringV3.ValidV3 (renderOf gi o) := by
  cases hg : generate gi with
  | error e => simp [generateChecked, hg] at h
  | ok out =>
    simp only [generateChecked, hg] at h
    split at h
    · next checks =>
      cases h
      simp only [Bool.and_eq_true] at checks
      exact ⟨hg, valid hg (supported hi hg checks.1.1.1 checks.1.1.2) checks.1.2 checks.2⟩
    · cases h

/-- The frozen template adds a second statement to reserve a node for L₀
when there are no public instances. The checked compiler reserves the
same node by changing the initial bound in the release pass. -/
def extraNode :=
  "\n                // No public instances still need one denominator slot so" ++
  "\n                // L_0 can be recovered for boundary identities." ++
  "\n                mptr_end := add(mptr_end, 0x20)"

def unbumped (n : Nat) (src : String) : String :=
  if n = 0 then src.replace extraNode "" else src

theorem unbumped_pos {n : Nat} (h : 0 < n) (src : String) :
    unbumped n src = src := by rw [unbumped,ite_eq_right h.ne']

#assert_axioms unbumped_pos [propext, Classical.choice, Quot.sound] native []

def normalizedParts (m : Model) : VerifierParts :=
  let p := partsOf m
  {p with lagrange := unbumped m.numInstances p.lagrange}

/-- Exact verifier and key source bytes in this order. No BUILD_ID substitution. -/
def sources (o : CertOut) : Bytes × Bytes :=
  let m := o.out.model
  ((renderHalo2Verifier (rootCtxOfVerifier m) (normalizedParts m)).toUTF8,
   (renderHalo2VerifyingKey o.out.plan.vk).toUTF8)

def emitChecked (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) : Option (Bytes × Bytes) :=
  (generateChecked fuel gi).map sources

/-- This links the two files to the same output. It gives no semantics to Solidity. -/
theorem emitChecked_sound {gi : GenInput p G₁ G₂ Gₜ} {files : Bytes × Bytes} {fuel : Nat}
    (hi : InputProfile gi) (h : emitChecked fuel gi = some files) :
    ∃ o, Generates gi o ∧ LoweringV3.ValidV3 (renderOf gi o) ∧ sources o = files := by
  obtain ⟨o, ho, he⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨hg, hv⟩ := generateChecked_sound hi ho
  exact ⟨o, hg, hv, he⟩

omit [DecidableEq G₂] in
/-- What the lowering specification buys on its common domain. Require existence
    as well as agreement of *every* honest run. Keep the unfinished lowering
    explicit and avoid any dependence on its current proof term. -/
theorem honest_observations {r : Render p G₁ G₂ Gₜ} {product : PairingProduct}
    (lower : LoweringV3.LoweringEquivalenceV3 r product)
    {w : ExecEnv} {layout : EVM.Layout} {vkAddr : U256} {cd : Bytes} {st : EvmState}
    (dep : DeploymentV2 r w keccak256 vkAddr)
    (entry : LoweringV3.EntryFrameV3 r w layout keccak256 cd st)
    (pc : Eip2537.Holds r.E.g1 ⟨r.encG2⟩ product)
    (codec : LoweringV3.G1CodecHeadlineLaws r.E.g1)
    (ss : SoundSide r keccak256 cd) (cs : CompleteSide r keccak256 cd) :
    let run := RunBody r vkAddr 0 (callsOf product) (ExternalGas.ofFun fun _ => 0) st
    (∃ o, run o) ∧ ∀ o, run o →
      (o.view = returnView st ↔ LeanAccepts r keccak256 cd) ∧
      (¬ LeanAccepts r keccak256 cd → o.isRevertOrHalt ∧ o.worldUnchanged st) := by
  obtain ⟨sound, complete, outcomes, total⟩ := lower w layout keccak256 vkAddr cd st dep entry pc codec
  refine ⟨total _ (LoweringV3.gasTotal_ofFun _), ?_⟩
  intro o ho
  have hp := LoweringV3.runBody_mono r vkAddr 0 _ _ _ st o
    (LoweringV3.callsOf_le_permissive product) ho
  have forward (hv : o.view = returnView st) : LeanAccepts r keccak256 cd := by
    have hr : o.isReturn := ⟨abiTrue, congrArg ObsView.halted hv⟩
    exact (sound _ o hp hr ss).2
  exact ⟨⟨forward, fun ha => (complete ha cs).2 o ho⟩,
    fun hn => (outcomes _ o hp).resolve_left (fun hv => hn (forward hv))⟩

#assert_axioms v3_excludes_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms generateChecked_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms emitChecked_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms honest_observations [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator
