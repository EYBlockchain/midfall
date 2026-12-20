import Midfall.Compiler.Instruction

/-! Each symbolic instruction simulates exactly one step of the reference VM. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

private theorem ok_of {x : Except QVMFault Nat} {n : Nat} (h : x.toOption = some n) :
    x = .ok n := by
  cases x <;> simp_all [Except.toOption]

set_option maxHeartbeats 2000000 in
theorem run_step {op : Op} {bs : List Nat} {cs : List Word256} {pc : Nat}
    {keys : List (Nat × Nat)} {xs ys : List Term}
    (hr : op.operands bs cs pc keys) (hs : op.run xs = some ys) (m : Memory) :
    evalQuotientIdentityStep bs cs pc op.code (stackWords m xs) (memOfρ (raw m) keys) =
      .ok { stack := stackWords m ys, consumed := op.width,
            hConsumed := op.width_pos, mem := memOfρ (raw m) keys } := by
  cases op with
  | pushConst slot v =>
    obtain ⟨ha, hc⟩ := hr
    cases hs
    change (do
      let a ← readU16 bs (pc + 1)
      let v ← constAt cs a pc
      Except.ok ({ stack := v :: stackWords m xs, consumed := 3,
                   hConsumed := by decide, mem := memOfρ (raw m) keys } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hc]
    rfl
  | pushConstU8 slot v =>
    obtain ⟨ha, hc⟩ := hr
    cases hs
    change (do
      let a ← byteAt bs (pc + 1)
      let v ← constAt cs a pc
      Except.ok ({ stack := v :: stackWords m xs, consumed := 2,
                   hConsumed := by decide, mem := memOfρ (raw m) keys } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hc]
    rfl
  | pushMemLiteral p =>
    obtain ⟨ha, hc⟩ := hr
    cases hs
    change (do
      let a ← readU32 bs (pc + 1)
      let (v, mem) := (memOfρ (raw m) keys).literal a
      Except.ok ({ stack := v :: stackWords m xs, consumed := 5,
                   hConsumed := by decide, mem := mem } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, literal_read m keys p hc]
    rfl
  | pushMemU16 p =>
    obtain ⟨ha, hc⟩ := hr
    cases hs
    change (do
      let a ← readU16 bs (pc + 1)
      let (v, mem) := (memOfρ (raw m) keys).literal a
      Except.ok ({ stack := v :: stackWords m xs, consumed := 3,
                   hConsumed := by decide, mem := mem } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, literal_read m keys p hc]
    rfl
  | pushMemToken t =>
    obtain ⟨ha, hc⟩ := hr
    cases hs
    change (do
      let a ← byteAt bs (pc + 1)
      let (v, mem) := (memOfρ (raw m) keys).token a 0
      Except.ok ({ stack := v :: stackWords m xs, consumed := 2,
                   hConsumed := by decide, mem := mem } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, token_read m keys t 0 hc]
    rfl
  | pushMemTokenOffset t p =>
    obtain ⟨ha, hb, hc⟩ := hr
    cases hs
    change (do
      let a ← byteAt bs (pc + 1)
      let p ← readU32 bs (pc + 2)
      let (v, mem) := (memOfρ (raw m) keys).token a p
      Except.ok ({ stack := v :: stackWords m xs, consumed := 6,
                   hConsumed := by decide, mem := mem } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hb, token_read m keys t p hc]
    rfl
  | add =>
    obtain _ | ⟨y, xs⟩ := xs <;> [contradiction; skip]
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    simp only [stack_cons, word_add]
    rfl
  | mul =>
    obtain _ | ⟨y, xs⟩ := xs <;> [contradiction; skip]
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    simp only [stack_cons, word_mul]
    rfl
  | neg =>
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    simp only [stack_cons, word_neg]
    rfl
  | pow5 =>
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    simp only [stack_cons, word_mul]
    rfl
  | addConstU8 slot v =>
    obtain ⟨ha, hc⟩ := hr
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    change (do
      let a ← byteAt bs (pc + 1)
      let v ← constAt cs a pc
      Except.ok ({ stack := qvmFrAdd (x.word m) v :: stackWords m xs, consumed := 2,
                   hConsumed := by decide, mem := memOfρ (raw m) keys } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hc]
    rfl
  | mulConstU8 slot v =>
    obtain ⟨ha, hc⟩ := hr
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    change (do
      let a ← byteAt bs (pc + 1)
      let v ← constAt cs a pc
      Except.ok ({ stack := qvmFrMul (x.word m) v :: stackWords m xs, consumed := 2,
                   hConsumed := by decide, mem := memOfρ (raw m) keys } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hc]
    rfl
  | addConst slot v =>
    obtain ⟨ha, hc⟩ := hr
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    change (do
      let a ← readU16 bs (pc + 1)
      let v ← constAt cs a pc
      Except.ok ({ stack := qvmFrAdd (x.word m) v :: stackWords m xs, consumed := 3,
                   hConsumed := by decide, mem := memOfρ (raw m) keys } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hc]
    rfl
  | mulConst slot v =>
    obtain ⟨ha, hc⟩ := hr
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    change (do
      let a ← readU16 bs (pc + 1)
      let v ← constAt cs a pc
      Except.ok ({ stack := qvmFrMul (x.word m) v :: stackWords m xs, consumed := 3,
                   hConsumed := by decide, mem := memOfρ (raw m) keys } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, ok_of hc]
    rfl
  | addMemU16 p =>
    obtain ⟨ha, hc⟩ := hr
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    change (do
      let a ← readU16 bs (pc + 1)
      let (v, mem) := (memOfρ (raw m) keys).literal a
      Except.ok ({ stack := qvmFrAdd (x.word m) v :: stackWords m xs, consumed := 3,
                   hConsumed := by decide, mem := mem } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, literal_read m keys p hc]
    rfl
  | mulMemU16 p =>
    obtain ⟨ha, hc⟩ := hr
    obtain _ | ⟨x, xs⟩ := xs <;> [contradiction; skip]
    cases hs
    change (do
      let a ← readU16 bs (pc + 1)
      let (v, mem) := (memOfρ (raw m) keys).literal a
      Except.ok ({ stack := qvmFrMul (x.word m) v :: stackWords m xs, consumed := 3,
                   hConsumed := by decide, mem := mem } : IdentityStep) : Except QVMFault IdentityStep) = _
    rw [ok_of ha]
    simp only [Bind.bind, Except.bind, literal_read m keys p hc]
    rfl

#assert_axioms run_step [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
