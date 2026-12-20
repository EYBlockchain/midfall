import Midfall.Compiler.Frame
import Midfall.Compiler.Compile

/-!
Bind QVM instructions and constants to the deployed-key *image* returned by
the generator. Offsets in the plan are relative to the payload following
the leading INVALID. Constructor execution is a separate obligation.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

def tableBytes (cs : List Word256) : List Nat :=
  cs.flatMap fun c => bytesToNats (wordToBytesBE c)

def slice (image : Bytes) (pos len : Nat) : List Nat :=
  ((bytesToNats image).drop pos).take len

def PayloadAt (vk : Halo2VerifyingKey) (q : PlannedQuotient) (c p : Nat) : Prop :=
  vk.quotientConstOffsetWords = some c ∧ vk.quotientProgramOffsetWords = some p ∧
  c + vk.quotientConstWords ≤ p ∧
  q.build.consts.length ≤ vk.quotientConstWords ∧
  q.build.bytes.size ≤ 32 * vk.quotientProgramWords ∧
  q.program.len = q.build.bytes.size ∧
  1 + 32 * (p + vk.quotientProgramWords) ≤ vk.runtimeBytes.size ∧
  slice vk.runtimeBytes (1 + 32*c) (32 * q.build.consts.length) = tableBytes q.build.consts ∧
  slice vk.runtimeBytes (1 + 32*p) q.build.bytes.size = bytesToNats q.build.bytes

instance (vk : Halo2VerifyingKey) (q : PlannedQuotient) (c p : Nat) :
    Decidable (PayloadAt vk q c p) := by
  unfold PayloadAt
  infer_instance

def pinned (vk : Halo2VerifyingKey) (q : PlannedQuotient) : Bool :=
  decide (PayloadAt vk q (vk.quotientConstOffsetWords.getD 0)
    (vk.quotientProgramOffsetWords.getD 0))

theorem pinned_iff (vk : Halo2VerifyingKey) (q : PlannedQuotient) :
    pinned vk q = true ↔ ∃ c p, PayloadAt vk q c p := by
  simp only [pinned, decide_eq_true_eq]
  constructor
  · exact fun h => ⟨_, _, h⟩
  · rintro ⟨c, p, h⟩
    rw [h.1, h.2.1]
    exact h

theorem slice_part {image : Bytes} {pos len start n : Nat}
    {bs : List Nat} (h : slice image pos len = bs) (bound : start + n ≤ len) :
    slice image (pos + start) n = (bs.drop start).take n := by
  subst bs
  simp only [slice, List.drop_take, List.take_take, List.drop_drop,
    Nat.min_eq_left (show n ≤ len - start from by omega)]

theorem PayloadAt.segment {vk : Halo2VerifyingKey} {q : PlannedQuotient} {c p : Nat}
    (h : PayloadAt vk q c p) {start n : Nat} (bound : start + n ≤ q.build.bytes.size) :
    slice vk.runtimeBytes (1 + 32*p + start) n =
      ((bytesToNats q.build.bytes).drop start).take n :=
  slice_part h.2.2.2.2.2.2.2.2 bound

#assert_axioms pinned_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms PayloadAt.segment [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
