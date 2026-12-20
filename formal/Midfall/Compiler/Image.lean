import Midfall.Compiler.Packets

/-!
Semantic theorem for every interpreted identity in a checked image.
The address is computed from the preceding commands, including folds
and native markers. There is no free choice of a matching occurrence.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

def prefixSize (q : PlannedQuotient) (pre : List Packet) :=
  (pre.flatMap (Packet.bytes q.plan)).length

theorem body_in_image {vk : Halo2VerifyingKey} {q : PlannedQuotient} {c a : Nat}
    (hp : PayloadAt vk q c a) {f : Frame} {rows : Rows}
    (ok : checkStream f rows q = true)
    {pre post : List Packet} {p : Packet} (ord : packets q = pre ++ p :: post)
    {i : QuotientIdentity} (hi : p.item = .identity i) :
    slice vk.runtimeBytes (1 + 32*a + prefixSize q pre) p.body.length = p.body := by
  have he : bytesToNats q.build.bytes = pre.flatMap (Packet.bytes q.plan) ++
      (p.bytes q.plan ++ post.flatMap (Packet.bytes q.plan)) := by
    rw [← ((checkStream_iff _ _ _).mp ok).1, ord, List.flatMap_append, List.flatMap_cons]
  obtain ⟨tail, ht⟩ : ∃ tail, p.bytes q.plan = p.body ++ tail := by
    simp only [Packet.bytes, hi]
    cases i.target <;> exact ⟨_, rfl⟩
  rw [ht, List.append_assoc p.body] at he
  have bound : prefixSize q pre + p.body.length ≤ q.build.bytes.size := by
    have hlen := congrArg List.length he
    simp only [bytesToNats, List.length_map, Array.length_toList, List.length_append] at hlen
    change _ ≤ q.build.bytes.data.size
    unfold prefixSize
    omega
  rw [hp.segment bound, he]
  simp [prefixSize]

/-- The exact slice of the key is run through the real instruction interpreter.
    The last conjunct identifies the computed value in the *native* gate vector. -/
theorem interpreted {vk : Halo2VerifyingKey} {q : PlannedQuotient} {c a : Nat}
    (hp : PayloadAt vk q c a) {f : Frame} {rows : Rows}
    (ok : checkStream f rows q = true)
    {pre post : List Packet} {p : Packet} (ord : packets q = pre ++ p :: post)
    {i : QuotientIdentity} (hi : p.item = .identity i) :
    ∃ b e, rows[i.meta_.globalIndex]? = some (b, e) ∧ targetOk q.plan i b = true ∧
      ∀ m : Memory,
        let mem := memOfρ (raw m) (footprint f e)
        let v := e.eval (readSlot (alloc f) m)
        let bs := slice vk.runtimeBytes (1 + 32*a + prefixSize q pre) p.body.length
        evalQuotientIdentity bs q.build.consts mem = .ok (v.val, mem) ∧
        (evalRows (readSlot (alloc f) m) rows)[i.meta_.globalIndex]? = some (b, v) := by
  have hmem : p ∈ packets q := by rw [ord]; simp
  obtain ⟨b, e, he, ht, hc⟩ := checked_packet ok hmem hi
  refine ⟨b, e, he, ht, ?_⟩
  intro m
  dsimp only
  rw [body_in_image hp ok ord hi]
  exact ⟨(row_correct hc m).2.2, by simp [evalRows, he]⟩

#assert_axioms body_in_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms interpreted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
