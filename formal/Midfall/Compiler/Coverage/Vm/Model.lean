import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Stack

/-! The concrete verifier memory determines a total operand model. This includes the implicit public-instance token read from the challenge slot window and the full VM stack after sharing with the modular exponentiation frame. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {m : VerifierMemoryLayout} {layout : VerifierMemoryLayoutConfig}
  {a : ConstraintSystemMeta} {d : Data} {x : Halo2VerifyingKey} {p : Ptr}
  {b : QuotientProgramBuild} {sf : SelectorFoldPlan}
  {rm : QuotientReadModel} {model : QuotientOperandModel}
  {s : Streams} {v : Key} {j n k : Nat} {cs : Array Nat}

def Number (p : Ptr) := (ptrValue p).asUsize = .ok (pn p)

structure Concrete (d : Data) (p : Ptr) (m : VerifierMemoryLayout) : Prop where
  theta : Number d.thetaMptr
  instance_ : Number m.instanceEvalMptr
  key : Number p
  challenge : Number d.challengeMptr
  evals : Number m.reversedEvalsMptr
  first : Number m.l0Mptr
  last : Number m.lLastMptr
  blind : Number m.lBlindMptr
  beta : Number m.betaMptr
  gamma : Number m.gammaMptr
  x : Number m.xMptr
  challengeBase : Number m.thetaMptr
  trash : Number m.trashChallengeMptr
  same : d.thetaMptr = m.thetaMptr
  public_eq : pn m.instanceEvalMptr = pn m.thetaMptr + 992
  aligned : pn m.thetaMptr % 32 = 0
  located : Vk.Relative.Located m

theorem public_eq (a : ConstraintSystemMeta) (x : Halo2VerifyingKey) (p : Ptr)
    (c : VerifierMemoryLayoutConfig) :
    let m := VerifierMemoryLayout.new a x p c
    pn m.instanceEvalMptr = pn m.thetaMptr + 992 := by
  let base := alignUp (alignUp (pn p + x.len) Generator.wordBytes +
    a.challengeIndices.length * Generator.wordBytes) Generator.wordBytes
  have he : ∀ j, pn (ptrMemory (valueFromNat j)) = j :=
    fun j => by simp [pn,ptrMemory,valueFromNat,Value.asUsizeNat]
  change pn (ptrMemory (valueFromNat (base+992))) =
    pn (ptrMemory (valueFromNat base)) + 992
  rw [he,he]

theorem concrete (hp : Number p) (a : ConstraintSystemMeta) (x : Halo2VerifyingKey)
    (c : VerifierMemoryLayoutConfig) (s : Streams) :
    let m := VerifierMemoryLayout.new a x p c
    Concrete (Allocation.result s x m) p m :=
  ⟨rfl,rfl,hp,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,public_eq ..,
    Vk.Relative.aligned ..,Vk.Relative.layout ..⟩

theorem Concrete.read (h : Concrete d p m) (a : ConstraintSystemMeta)
    (x : Halo2VerifyingKey) : ∃ rm, quotientReadModel a d x p m = .ok rm := by
  have ⟨ht,hi,hp,hc,he,h0,hl,hb,hβ,hγ,hx,hθ,ht',_,_,_,_⟩ := h
  unfold Number at *
  simp only [quotientReadModel,ht,hi,hp,hc,he,h0,hl,hb,hβ,hγ,hx,hθ,ht',
    bind,Except.bind,pure,Except.pure]
  exact ⟨_,rfl⟩

theorem Concrete.instance_window (h : Concrete d p m)
    (hr : quotientReadModel a d x p m = .ok rm) :
    rm.tokenBase qMemInstanceEval = some (pn m.instanceEvalMptr) ∧
      (⟨"challenge_and_common_slots",pn m.thetaMptr,
        (pn m.instanceEvalMptr+32)-pn m.thetaMptr⟩ : QuotientReadWindow) ∈ rm.windows := by
  have ⟨ht,hi,hp,hc,he,h0,hl,hb,hβ,hγ,hx,hθ,ht',_,_,_,_⟩ := h
  unfold Number at *
  simp only [quotientReadModel,ht,hi,hp,hc,he,h0,hl,hb,hβ,hγ,hx,hθ,ht',
    bind,Except.bind,pure,Except.pure] at hr
  cases hr
  rw [h.same]
  exact ⟨rfl,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

theorem Concrete.public_allowed (h : Concrete d p m)
    (hr : quotientReadModel a d x p m = .ok rm) (i : Nat) :
    checkQuotientMemOperand rm i (.token qMemInstanceEval 0) = .ok () := by
  obtain ⟨ht,hw⟩ := h.instance_window hr
  have hx : (rm.windowFor (pn m.instanceEvalMptr)).isSome = true := by
    rw [QuotientReadModel.windowFor,Option.isSome_map,List.find?_isSome]
    refine ⟨_,hw,?_⟩
    simp only [QuotientReadWindow.containsWord,h.public_eq,Bool.and_eq_true,bne_iff_ne,
      decide_eq_true_eq,show Generator.wordBytes = 32 from rfl]
    omega
  have hz : pn m.instanceEvalMptr % 32 = 0 := by
    have := h.aligned
    rw [h.public_eq]
    omega
  obtain ⟨_,hn⟩ := Option.isSome_iff_exists.mp hx
  simp [checkQuotientMemOperand,ht,show Generator.wordBytes = 32 from rfl,bind,Except.bind,hz,hn]

theorem Concrete.construct (h : Concrete d p m) (a : ConstraintSystemMeta)
    (x : Halo2VerifyingKey) (b : QuotientProgramBuild) (sf : SelectorFoldPlan) :
    ∃ op, quotientOperandModel a d x p m b sf = .ok op := by
  obtain ⟨rm,hr⟩ := h.read a x
  rw [quotientOperandModel,hr]
  exact ⟨_,rfl⟩

structure Fields (a : ConstraintSystemMeta) (d : Data) (x : Halo2VerifyingKey)
    (p : Ptr) (m : VerifierMemoryLayout) (b : QuotientProgramBuild) (sf : SelectorFoldPlan)
    (model : QuotientOperandModel) : Prop where
  read : quotientReadModel a d x p m = .ok model.read
  consts : model.numConsts = b.consts.length
  selectors : model.numSelectorBuckets = a.numSimpleSelectors
  power : model.selectorMaxPower = sf.maxPower
  words : model.stackWords = (m.quotientStackHi - m.quotientStackMptr) / 32

theorem fields (hm : quotientOperandModel a d x p m b sf = .ok model) :
    Fields a d x p m b sf model := by
  rw [quotientOperandModel] at hm
  obtain ⟨z,h,he⟩ := Runs.bind.mp hm
  cases he
  exact ⟨h,rfl,rfl,rfl,rfl⟩

def StackRoom (m : VerifierMemoryLayout) (b : QuotientProgramBuild) : Prop :=
  ∃ k, m.quotientStackHi - m.quotientStackMptr = k*32 ∧ b.maxStack ≤ k

theorem stack_room (a : ConstraintSystemMeta) (x : Halo2VerifyingKey) (p : Ptr)
    (c : VerifierMemoryLayoutConfig) (hb : b.maxStack ≤ c.quotientStackWords) :
    StackRoom (VerifierMemoryLayout.new a x p c) b := by
  refine ⟨max c.quotientStackWords 6,?_,hb.trans (le_max_left ..)⟩
  let m := VerifierMemoryLayout.new a x p c
  change (m.quotientStackMptr + max (c.quotientStackWords * 32) (6 * 32))
    - m.quotientStackMptr = _
  rw [Nat.add_sub_cancel_left]
  omega

theorem Fields.capacity (h : Fields a d x p m b sf model) (hr : StackRoom m b) :
    m.quotientStackHi - m.quotientStackMptr = model.stackWords * 32 ∧
      b.maxStack ≤ model.stackWords := by
  obtain ⟨k,hk,hb⟩ := hr
  rw [h.words,hk]
  omega

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.public_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.concrete [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Concrete.read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Concrete.instance_window [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Concrete.public_allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Concrete.construct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.fields [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.stack_room [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Fields.capacity [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

