import Midfall.Compiler.Backend.ExampleHashes
import Midfall.Compiler.Backend.Constants

/-!
The exact constant tables for the two generated source pairs. The key
codehash and build identifier come from the separately verified hash
computations. Parsing uses the same source as the compiler.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance constModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance constModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


def exactCtx (m : Model) : PartialCtx :=
   {partialCtxOfVerifier m with expectedVkCodehash := some keyHash, buildId := buildId}

def exactRows (pv : Midfall.Lowering.PlanView) (m : Model) : Source.Table :=
  [("EXPECTED_VK_PAYLOAD_LENGTH",pv.vk.len),("EXPECTED_VK_LENGTH",pv.vk.len + 1),
    ("EXPECTED_VK_CODEHASH_WORD",keyHash.toNat)] ++ (LoweringV3.expectedConsts pv m).drop 3

def rowCheck (o : CertOut) (ex : Source.Table) : Bool :=
  let R := renderOf input o
  let m := R.model
  let ctx := exactCtx m
  ctx.quotientExternal.isNone && !ctx.expectedHasAccumulator &&
    decide ((Text.table (Text.constants ctx)).map Text.quoted = exactRows R.pv m ++ ex)


def configured (o : CertOut) (ex : Source.Table) : Bool :=
  let R := renderOf input o
  let m := R.model
  rowCheck o ex &&
  decide (m.abiSelectorBytes = 4) && decide (m.abiProofHeadOffset = 64) &&
  decide (m.abiInstancesHeadCptr = 36) &&
  decide (128 ≤ Midfall.Lowering.ptrAddr R.pv.memory.g1IdentityMptr) &&
  decide (128 ≤ R.pv.memory.transcriptMptr) && decide (R.pv.memory.transcriptMptr < 2^256)

private theorem exactCtx_eq {o : CertOut} (h : Seals o) :
    exactCtx o.out.model = partialCtxOfVerifier o.out.model := by
  have hk : (partialCtxOfVerifier o.out.model).expectedVkCodehash = some keyHash := h.key
  have hi : (partialCtxOfVerifier o.out.model).buildId = buildId := h.id
  rw [exactCtx, ← hk, ← hi]

private theorem exactRows_eq {o : CertOut} (h : Seals o) :
    exactRows (renderOf input o).pv o.out.model =
      LoweringV3.expectedConsts (renderOf input o).pv o.out.model := by
  have he : keccak256 (renderOf input o).pv.vk.runtimeBytes = keyHash := h.runtime
  delta exactRows LoweringV3.expectedConsts
  rw [h.key,he]
  rfl

theorem configure_ok {o : CertOut} {ex : Source.Table} (h : Seals o)
    (hc : configured o ex = true) :
    Parameters (renderOf input o).pv o.out.model ex := by
  have hk : o.out.model.expectedVkCodehash.isSome = true := by rw [h.key]; rfl
  simp only [configured,rowCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',
    Option.isNone_iff_eq_none] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨he,ha⟩,ht⟩,sel⟩,ph⟩,ih⟩,lo⟩,tr⟩,hi⟩ := hc
  change (exactCtx o.out.model).quotientExternal = none at he
  change (exactCtx o.out.model).expectedHasAccumulator = false at ha
  change (Text.table (Text.constants (exactCtx o.out.model))).map Text.quoted =
    exactRows (renderOf input o).pv o.out.model ++ ex at ht
  rw [exactCtx_eq h] at he ha ht
  rw [exactRows_eq h] at ht
  exact ⟨(Text.table_reduced _ hk he ha).trans ht,sel,ph,ih,hk,lo,tr,hi⟩

#assert_axioms configure_ok [propext, Classical.choice, Quot.sound] native []


set_option maxRecDepth 32768 in
private theorem qConstants :
    (match qEval.val with
      | .ok q => configured q []
      | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 32768 in
private theorem dConstants :
    (match dEval.val with
      | .ok d => configured d.result (directTable d.build.layout)
      | _ => false) = true := by
  decide +kernel

theorem qConfig {q : CertOut} (hq : Generates input q) :
    Parameters (renderOf input q).pv q.out.model [] := by
  have h := qConstants
  unfold Generates at hq
  rw [← qEval.property,hq] at h
  exact configure_ok (qSeals hq) h

theorem dConfig {d : Direct.Product} (hd : Direct.generate input = .ok d) :
    Parameters (renderOf input d.result).pv d.result.out.model (directTable d.build.layout) := by
  have h := dConstants
  rw [← dEval.property,hd] at h
  exact configure_ok (dSeals hd) h

#assert_axioms qConfig [propext, Classical.choice, Quot.sound] native []
#assert_axioms dConfig [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
