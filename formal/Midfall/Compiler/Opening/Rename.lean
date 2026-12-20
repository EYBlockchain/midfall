import Midfall.Compiler.NativeSchedule.Check
import Midfall.LoweringV3.QuotientFresh

/-!
Static queries carry natural-number point tokens and scalar tokens in Fr.
Their interpretation changes commitment payloads, labels, evaluations and
the challenge scale at once. Only the allocation slot and the equality
pattern of evaluation points determine the three native grouping passes.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.LoweringV3 (findIdx?_congr listReplaceAt_map except_bind_ok)
open Midfall.CheckedGenerator.NativeSchedule (key)


abbrev Ref (G : Type) := CommitmentReference (Fr r) G
abbrev Query (G : Type) := VerifierQuery (Fr r) G
abbrev Data (G : Type) := CD (Fr r) G

def slotEq (a b : Ref Nat) : Bool := key a == key b

structure Rename (G : Type) where
  x : Fr r
  point : Nat → G
  label : Ref Nat → CommitmentLabel
  eval : Fr r → Fr r
  zero : eval 0 = 0
  bases : Array G
  scalars : Array (Fr r)
  labels : Array CommitmentLabel

variable {G : Type}

def Rename.ref (u : Rename G) : Ref Nat → Ref G
  | .onePiece s i => .onePiece s (u.point i)
  | .linear _ _ _ => .linear u.bases u.scalars u.labels

def Rename.scale (u : Rename G) (p : Fr r) : Fr r := u.x * p

def Rename.query (u : Rename G) (q : Query Nat) : Query G :=
  ⟨u.scale q.point,u.label q.commitment,u.ref q.commitment,u.eval q.eval⟩

def Rename.data (u : Rename G) (d : Data Nat) : Data G :=
  ⟨u.label d.commitment,u.ref d.commitment,d.setIndex,d.pointIndices,d.evals.map u.eval⟩

def Rename.index (u : Rename G) (e : Ref Nat × List Nat) : Ref G × List Nat := (u.ref e.1,e.2)

def Rename.Respects (u : Rename G) (eqC : Ref G → Ref G → Bool) : Prop :=
  ∀ a b, eqC (u.ref a) (u.ref b) = slotEq a b

section Native

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]

theorem Rename.respects_kzg (u : Rename G) : u.Respects (kzgCommitBeq (P := P)) := by
  intro a b
  cases a <;> cases b <;> try rfl
  apply kzgCommitBeq_linear_self
  · intro x _
    cases P.decEqG₁ x x with
    | isTrue _ => rfl
    | isFalse hn => exact absurd rfl hn
  · intro x _
    simp

end Native

variable {u : Rename G} {eqC : Ref G → Ref G → Bool}

theorem Rename.find (hx : u.x ≠ 0) (ps : List (Fr r)) (z : Fr r) :
    (ps.map u.scale).findIdx? (fun p => p == u.scale z) = ps.findIdx? (fun p => p == z) := by
  rw [List.findIdx?_map]
  apply findIdx?_congr
  intro y _
  exact Bool.eq_iff_iff.mpr (by simp [scale,mul_right_inj' hx])

theorem map_at {α β : Type} (f : α → β) (xs : List α) (i : Nat) :
    listAt (xs.map f) i = (listAt xs i).map f := by
  rw [listAt,listAt,← List.map_drop,List.head?_map]

theorem map_setD {α β : Type} (f : α → β) (xs : Array α) (i : Nat) (x : α) :
    (arraySetD xs i x).map f = arraySetD (xs.map f) i (f x) := by
  by_cases hi : i < xs.size <;> simp [arraySetD,hi]

theorem map_replicate {α β : Type} (f : α → β) (n : Nat) (x : α) :
    (arrayReplicate n x).map f = arrayReplicate n (f x) := by
  rw [arrayReplicate,arrayReplicate,List.map_toArray,List.map_replicate]

end Midfall.CheckedGenerator.Opening
