import Midfall.Compiler.Coverage.VkRelative

/-! The normal QVM operand validator accepts the relocated evaluation access at every instruction position. Addresses are checked against the actual populated window of the final layout. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkOperandG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkOperandG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


namespace Relative

open Midfall.Generator.PlanNew (pn)
open Midfall.Generator.QuotientValidator

variable {v : Halo2VerifyingKey} {m : ConstraintSystemMeta} {p : Ptr}
  {l : VerifierMemoryLayout} {d : Data} {rm : QuotientReadModel}

theorem aligned (m : ConstraintSystemMeta) (v : Halo2VerifyingKey) (p : Ptr)
    (c : VerifierMemoryLayoutConfig) :
    pn (VerifierMemoryLayout.new m v p c).thetaMptr % 32 = 0 := by
  let a := alignUp (pn p + v.len) Generator.wordBytes +
    m.challengeIndices.length * Generator.wordBytes
  change pn (ptrMemory (valueFromNat (alignUp a 32))) % 32 = 0
  have he : ∀ n, pn (ptrMemory (valueFromNat n)) = n :=
    fun n => by simp [pn,ptrMemory,valueFromNat,Value.asUsizeNat]
  rw [he,alignUp]
  exact Nat.mul_mod_left ..

private theorem ptr_ok {ptr : Ptr} {j : Nat} (h : (ptrValue ptr).asUsize = .ok j) :
    j = pn ptr := by
  unfold ptrValue at h
  unfold pn
  cases he : ptr.value with
  | integer i => rw [he] at h; cases h; rfl
  | identifier _ _ => rw [he] at h; cases h

theorem read_window (h : quotientReadModel m d v p l = .ok rm) :
    rm.tokenBase qMemTheta = some (pn l.thetaMptr) ∧
    (⟨"decoded_proof_evals",pn l.reversedEvalsMptr,m.numEvals*32⟩ : QuotientReadWindow) ∈
      rm.windows := by
  unfold quotientReadModel at h
  iterate 4
    obtain ⟨_,_,h⟩ := Generator.Certified.cert_except_bind_ok h
  obtain ⟨ev,hev,h⟩ := Generator.Certified.cert_except_bind_ok h
  iterate 6
    obtain ⟨_,_,h⟩ := Generator.Certified.cert_except_bind_ok h
  obtain ⟨th,hth,h⟩ := Generator.Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Generator.Certified.cert_except_bind_ok h
  cases h
  rw [ptr_ok hev,ptr_ok hth]
  exact ⟨rfl,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem operand_check (h : quotientReadModel m d v p l = .ok rm)
    (hl : Located l) (ha : pn l.thetaMptr % 32 = 0) (j : Nat) (hj : j < m.numEvals)
    (idx : Nat) : checkQuotientMemOperand rm idx (.token qMemTheta (offset j)) = .ok () := by
  obtain ⟨ht,hw⟩ := read_window h
  let a := pn l.thetaMptr + offset j
  have hx : (rm.windowFor a).isSome = true := by
    rw [QuotientReadModel.windowFor,Option.isSome_map,List.find?_isSome]
    refine ⟨_,hw,?_⟩
    have he : pn l.reversedEvalsMptr = pn l.thetaMptr + start := by
      unfold Located at hl
      rw [hl]
      exact (show ∀ n, pn (ptrMemory (valueFromNat n)) = n from
        fun n => by simp [pn,ptrMemory,valueFromNat,Value.asUsizeNat]) _
    simp only [QuotientReadWindow.containsWord,he,a,offset,Bool.and_eq_true,bne_iff_ne,
      decide_eq_true_eq,show Generator.wordBytes = 32 from rfl]
    omega
  have hp : ¬a < pn l.thetaMptr := Nat.not_lt_of_ge (Nat.le_add_right ..)
  have hz : a % 32 = 0 := by unfold a offset; rw [start_value]; omega
  obtain ⟨name,hn⟩ := Option.isSome_iff_exists.mp hx
  simp only [checkQuotientMemOperand,ht,show Generator.wordBytes = 32 from rfl,bind,Except.bind]
  dsimp only [a] at hp hz hn
  rw [ite_eq_right hp]
  simp [hz,hn]

end Relative


end Vk

#assert_axioms Vk.Relative.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.read_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.operand_check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

