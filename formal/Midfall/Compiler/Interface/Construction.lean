import Midfall.Compiler.Interface.Contract

/-!
The standalone verifier constructor checks a code size and a digest.
Its success alone gives no byte-for-byte identity. The latter follows
separately when the address is supplied by the paired key constructor.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs WorldEq Dialect)
open Midfall.CheckedGenerator.Direct (word)
open Midfall.CheckedGenerator.Source (Body Verifier)

variable {c : ExternalCalls} {gas : ExternalGas} {C : Context} {W world : ExecEnv}
  {cd src args suffix : Bytes} {v : Verifier} {out : CertOut} {o : Obs}
  {addr bid : U256} {product : PairingProduct} {res : Constructor.Result}
variable {files other : Parity.Files}
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ}

namespace Interface

def AcceptsKey (out : CertOut) (W : ExecEnv) (addr : U256) : Prop :=
  (W.extCodeOf addr).length = out.out.plan.vk.runtimeLen ∧
  keccak256 (ByteArray.mk (W.extCodeOf addr).toArray) = expectedVkCodehashOf out.out.plan.vk

instance (out : CertOut) (W : ExecEnv) (addr : U256) : Decidable (AcceptsKey out W addr) := by
  unfold AcceptsKey
  infer_instance

theorem guard_iff (pin : Source.pins out v) :
    Constructor.Guard v (Constructor.entry W args) addr ↔ AcceptsKey out W addr := by
  let s := Constructor.entry W args
  unfold Constructor.Guard AcceptsKey
  rw [pin.2.1,pin.2.2.1]
  refine and_congr_right fun hs => ?_
  have hn : (s.env.extCodeOf addr).length ≠ 0 := by
    change (s.env.extCodeOf addr).length = _ at hs
    rw [hs,Halo2VerifyingKey.runtimeLen,show vkRuntimePrefixLen = 1 by rfl]
    omega
  rw [LoweringV3.VkClean.projectedCodeHash_eq_keccak _ _ hn,BitVec.toNat_inj]
  rfl

theorem accepts_exact (he : W.extCodeOf addr = out.out.plan.vk.runtimeBytes.data.toList) :
    AcceptsKey out W addr := by
  unfold AcceptsKey
  rw [he,LoweringV3.VkWindow.runtimeBytes_length,Nat.add_comm out.out.plan.vk.len 1]
  exact ⟨rfl,by simp [expectedVkCodehashOf]⟩

/-- Expected result on raw creation bytes, independent of the parser tree. -/
def creation (out : CertOut) (W : ExecEnv) (args : Bytes) : Constructor.Result :=
  match Constructor.admit W args with
  | .error bs => .revert bs
  | .ok a =>
    if args.size ≤ 3936 then
      if AcceptsKey out W a then .installed a out.out.model.buildId
      else .revert Constructor.invalidKey
    else .revert Constructor.badMemory

theorem evaluate (hp : Source.verifier src = some v) (pin : Source.pins out v) :
    Constructor.evaluate src W args = some (creation out W args) := by
  rw [Constructor.evaluate,hp,Option.map_some,Constructor.predict,creation]
  cases ha : Constructor.admit W args with
  | error bs => rfl
  | ok a =>
    simp only [Constructor.bind,guard_iff pin,pinned_id pin]

theorem installed_iff :
    creation out W args = .installed addr bid ↔
    W.callvalue = 0 ∧ args.size ≤ 3936 ∧ Constructor.decode args = some addr ∧
    AcceptsKey out W addr ∧ bid = out.out.model.buildId := by
  constructor
  · intro h
    unfold creation at h
    cases ha : Constructor.admit W args with
    | error bs => rw [ha] at h; cases h
    | ok a =>
      simp only [ha] at h
      split_ifs at h
      · rename_i hs hk
        cases h
        exact ⟨(Constructor.admit_iff.mp ha).1,hs,(Constructor.admit_iff.mp ha).2.2,hk,rfl⟩
  · rintro ⟨hw,hs,hd,hk,rfl⟩
    have ha : Constructor.admit W args = .ok addr :=
      Constructor.admit_iff.mpr ⟨hw,by unfold Constructor.allocation;omega,hd⟩
    simp only [creation,ha,ite_eq_left hs,ite_eq_left hk]

end Interface

namespace PublicAPI

open Interface (AcceptsKey creation)

theorem constructorResult (h : PublicAPI gi out files product gas) :
    Constructor.Run (callsOf product) gas files.1 W args res ↔ res = creation out W args := by
  obtain ⟨_,hp,hpin⟩ := h.parsed
  rw [h.raw,Interface.evaluate hp hpin,Option.some.injEq,eq_comm]

theorem constructorTotal (h : PublicAPI gi out files product gas) (W : ExecEnv) (args : Bytes) :
    ∃! res, Constructor.Run (callsOf product) gas files.1 W args res :=
  ⟨_,h.constructorResult.mpr rfl,fun _ => h.constructorResult.mp⟩

theorem constructorPaid (h : PublicAPI gi out files product gas) (hw : W.callvalue ≠ 0) :
    Constructor.Run (callsOf product) gas files.1 W args res ↔ res = .revert [] := by
  obtain ⟨_,hp,_⟩ := h.parsed
  exact Constructor.nonpayable hp hw

theorem constructorOverflow (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0)
    (hs : 2^64 ≤ Constructor.allocation args) :
    Constructor.Run (callsOf product) gas files.1 W args res ↔ res = .revert Constructor.overflow := by
  simp only [h.constructorResult,creation,Constructor.admit,
    ite_eq_right (not_not.mpr hw),ite_eq_left hs]

theorem constructorMalformed (h : PublicAPI gi out files product gas) (hw : W.callvalue = 0)
    (hs : Constructor.allocation args < 2^64)
    (hb : args.size < 32 ∨ 2^160 ≤ (cdWord args 0).toNat) :
    Constructor.Run (callsOf product) gas files.1 W args res ↔ res = .revert [] := by
  obtain ⟨_,hp,_⟩ := h.parsed
  exact Constructor.malformed hp hw hs hb

theorem constructorOverlap (h : PublicAPI gi out files product gas)
    (ha : Constructor.admit W args = .ok addr) (hs : 3936 < args.size) :
    Constructor.Run (callsOf product) gas files.1 W args res ↔
      res = .revert Constructor.badMemory := by
  simp only [h.constructorResult,creation,ha,ite_eq_right (Nat.not_le_of_gt hs)]

theorem constructorMismatch (h : PublicAPI gi out files product gas)
    (ha : Constructor.admit W args = .ok addr) (hs : args.size ≤ 3936)
    (bad : ¬ AcceptsKey out W addr) :
    Constructor.Run (callsOf product) gas files.1 W args res ↔
      res = .revert Constructor.invalidKey := by
  simp only [h.constructorResult,creation,ha,ite_eq_left hs,ite_eq_right bad]

theorem install (h : PublicAPI gi out files product gas) :
    Constructor.Run (callsOf product) gas files.1 W args (.installed addr bid) ↔
      W.callvalue = 0 ∧ args.size ≤ 3936 ∧ Constructor.decode args = some addr ∧
      AcceptsKey out W addr ∧ bid = out.out.model.buildId :=
  h.constructorResult.trans (eq_comm.trans Interface.installed_iff)

#assert_axioms Interface.guard_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Interface.accepts_exact [propext, Quot.sound] native []
#assert_axioms Interface.installed_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorResult [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorTotal [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorPaid [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorOverflow [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorMalformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorOverlap [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructorMismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms install [propext, Classical.choice, Quot.sound] native []

end PublicAPI

end Midfall.CheckedGenerator.Solidity

