import Midfall.Compiler.DirectGenerated

/-! Mode-specific validation of the exact Direct output. Table words are
compared to the image following INVALID, at the same offsets used by MLOAD.
The legacy VM-only predicate is left intact. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew
open Midfall.LoweringV2 Midfall.Generator.Certified

deriving instance DecidableEq for DirectQuotientRendering

def carried (vk : Halo2VerifyingKey) (words : List VkTableWord) : Bool :=
  let off := vk.quotientConstOffsetWords.getD 0
  words.zipIdx.all fun (w, i) =>
    decide (Vm.slice vk.runtimeBytes (1 + 32 * (off + i)) 32 = bytesToNats (wordToBytesBE w.value))

theorem carried_word {vk : Halo2VerifyingKey} {words : List VkTableWord}
    (h : carried vk words = true) {i : Nat} {w : VkTableWord} (hi : words[i]? = some w) :
    let off := vk.quotientConstOffsetWords.getD 0
    Vm.slice vk.runtimeBytes (1 + 32 * (off + i)) 32 = bytesToNats (wordToBytesBE w.value) := by
  have hm : (w,i) ∈ words.zipIdx := List.mem_iff_getElem?.mpr
    ⟨i, by simp [List.getElem?_zipIdx, hi]⟩
  simp only [carried, List.all_eq_true] at h
  have hh := h (w,i) hm
  simpa only [decide_eq_true_eq] using hh

def Specific (o : Product) : Prop :=
  let p := o.result.out.plan
  let vk := p.vk
  let m := o.result.out.model
  let b := o.build
  let l := b.layout
  let off := vk.quotientConstOffsetWords.getD 0
  l.Valid b.gs ∧ l.free b.yp ∧ l.free b.dest ∧
  p.meta_.protocol.quotient.gates = b.gs.length ∧
  m.quotientDirect = some b.render ∧ m.quotientProgram.isNone ∧ m.quotientExternal.isNone ∧
  vk.quotientProgramWords = 0 ∧ vk.quotientConstOffsetWords = some off ∧
  vk.quotientConstWords = (table b.gs).length ∧
  l.constBase = pn p.vkMptr + 32 * off ∧
  1 + 32 * (off + vk.quotientConstWords) ≤ vk.runtimeBytes.size ∧
  carried vk (table b.gs) = true

instance (o : Product) : Decidable (Specific o) := by
  unfold Specific
  dsimp only
  infer_instance

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]

def validate (gi : GenInput r G₁ G₂ Gₜ) (o : Product) : Bool :=
  checkShared gi o.result && decide (Specific o) && Vm.arities gi.vk o.result.out.plan

def compile (gi : GenInput r G₁ G₂ Gₜ) (typed : Bool := false) : Option Product := do
  let o ← (generate gi typed).toOption
  if validate gi o then some o else none

structure Certificate (gi : GenInput r G₁ G₂ Gₜ) (o : Product) : Prop where
  generated : Generated gi o
  common : Shared gi o.result
  mode : Specific o
  widths : Vm.arities gi.vk o.result.out.plan = true

theorem compile_iff (gi : GenInput r G₁ G₂ Gₜ) (o : Product) (typed : Bool := false) :
    compile gi typed = some o ↔ Certificate gi o ∧ generate gi typed = .ok o := by
  constructor
  · intro h
    obtain ⟨o', he, hv⟩ := Option.bind_eq_some_iff.mp h
    split at hv
    · rename_i hg
      cases hv
      simp only [validate, Bool.and_eq_true, checkShared_iff, decide_eq_true_eq] at hg
      have hx : generate gi typed = .ok o := by
        cases ho : generate gi typed with
        | error e => rw [ho] at he; cases he
        | ok x => rw [ho] at he; cases he; rfl
      exact ⟨⟨generated hx, hg.1.1, hg.1.2, hg.2⟩,hx⟩
    · contradiction
  · rintro ⟨h,hg⟩
    simp [compile, hg, Except.toOption, validate, checkShared_iff,
      h.common, h.mode, h.widths]

def files (gi : GenInput r G₁ G₂ Gₜ) : Option (Bytes × Bytes) :=
  (compile gi).map fun product => sources product.result

theorem files_iff (gi : GenInput r G₁ G₂ Gₜ) (out : Bytes × Bytes) :
    files gi = some out ↔ ∃ o, (Certificate gi o ∧ generate gi = .ok o) ∧ sources o.result = out := by
  simp only [files, Option.map_eq_some_iff, compile_iff]

theorem Certificate.word {gi : GenInput r G₁ G₂ Gₜ} {o : Product} (h : Certificate gi o)
    {i : Nat} {w : VkTableWord} (hi : (table o.build.gs)[i]? = some w) :
    let p := o.result.out.plan
    let offset := o.build.layout.constPtr i - pn p.vkMptr
    Vm.slice p.vk.runtimeBytes (1 + offset) 32 = bytesToNats (wordToBytesBE w.value) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, base, _, hh⟩ := h.mode
  dsimp only
  rw [Layout.constPtr, base, Nat.add_assoc, Nat.add_sub_cancel_left, ← Nat.mul_add]
  exact carried_word hh hi

#assert_axioms compile_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms files_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Certificate.word [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
