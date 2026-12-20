import Midfall.Compiler.Production.Joint

/-! Negative controls. A changed represented point or an inconsistent
weighted basis forces a genuine zero reply. Even a fabricated success
word with all fields in place cannot count as an observation of a
lawful implementation on that frame. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
local instance negativeG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance negativeG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.LoweringV2
variable {p : PairingProduct} {origin : Origin} {name : String}
  {entry : Option Report} {f : Option Bytes} {query : Bytes}

variable {x y : Ceremony.Input} {s t : G2fold}

/-- The mathematical G1 multiple named by a represented public point.
Used only in proofs, including the rejection tests. -/
noncomputable def multiple (s : G2fold) : G₁z := gsmul (p := r) s.toAdd g1zGen

theorem multiple_injective : Function.Injective multiple := by
  intro s t e
  have hn : Additive.ofMul g1zGen ≠ 0 := fun he => g1zGen_ne_one (Additive.ofMul.injective he)
  have hs : s.toAdd = t.toAdd :=
    smul_left_injective (ZMod blsR) hn (congrArg Additive.ofMul e)
  exact Multiplicative.toAdd.injective hs

theorem product_iff (law : Law p) (hs : x.Represents s) :
    p x.frame = true ↔
      srsTauCommitment x.basis x.key.domain.getOmega = multiple s := by
  refine (Ceremony.Input.oracle_iff hs law).trans ((Ceremony.Input.attested_iff hs).trans ?_)
  unfold srsTauIsConsistent
  dsimp only
  rw [decideBool_eq_true_iff]
  have e := congrArg Additive.toMul (pairing_base (srsTauCommitment x.basis x.key.domain.getOmega))
  exact ⟨fun h => e.symm.trans h,fun h => e.trans h⟩

theorem no_reply (he : p x.frame = false) :
    pairingOutput p x.frame = some (wordToBytesBE 0) := by
  rw [pairingOutput,ite_eq_left x.frame_valid,he,pairingOutputWord,bytesNatBE_eq_natToBytesBE]
  rfl

theorem changed_point (law : Law p) (hs : x.Represents s) (ht : y.Represents t)
    (ok : p x.frame = true) (same : srsTauCommitment x.basis x.key.domain.getOmega =
      srsTauCommitment y.basis y.key.domain.getOmega) (ne : x.point.bytes ≠ y.point.bytes) :
    p y.frame = false ∧ pairingOutput p y.frame = some (wordToBytesBE 0) := by
  have bad : p y.frame = false := by
    apply Bool.eq_false_iff.mpr
    intro ok'
    have eq := multiple_injective (((product_iff law hs).mp ok).symm.trans
      (same.trans ((product_iff law ht).mp ok')))
    exact ne (hs.trans ((congrArg g2foldToEip eq).trans ht.symm))
  exact ⟨bad,no_reply bad⟩

theorem changed_basis (law : Law p) (hs : x.Represents s) (ht : y.Represents s)
    (ok : p x.frame = true) (ne : srsTauCommitment x.basis x.key.domain.getOmega ≠
      srsTauCommitment y.basis y.key.domain.getOmega) :
    p y.frame = false ∧ pairingOutput p y.frame = some (wordToBytesBE 0) := by
  have bad : p y.frame = false := by
    apply Bool.eq_false_iff.mpr
    intro ok'
    exact ne (((product_iff law hs).mp ok).trans ((product_iff law ht).mp ok').symm)
  exact ⟨bad,no_reply bad⟩

theorem changed_sum (bad : x.basis.foldl (· * ·) 1 ≠ g1zGen) :
    checkKeys x y query = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact bad (checkKeys_iff.mp h).2.1

theorem changed_bytes (ne : x.point.bytes ≠ y.point.bytes) : x.frame ≠ y.frame := by
  intro eq
  exact ne ((point_at x).symm.trans ((congrArg (fun q => bytesSlice q 512 256) eq).trans (point_at y)))

theorem reject_zero : some (wordToBytesBE 0) ≠ some Ceremony.success := by
  intro eq
  have h := congrArg bytesToWordBE (Option.some.inj eq)
  rw [Ceremony.success,bytesToWordBE_wordToBytesBE,bytesToWordBE_wordToBytesBE] at h
  exact (by decide : (0 : Word256) ≠ 1) h

theorem forged (bad : p x.frame = false) :
    ¬ Observed p (some ⟨origin,name,x.frame,some Ceremony.success⟩) := by
  intro ho
  exact reject_zero ((no_reply bad).symm.trans (ho _ rfl).symm)

theorem malformed {reply : Bytes} (bad : reply.size ≠ 32) :
    matchesReply origin name f (some ⟨origin,name,query,some reply⟩) = false := by
  apply bad_reply
  intro he
  exact bad ((congrArg ByteArray.size (Option.some.inj he)).trans (wordToBytesBE_size _))

theorem negative :
    matchesReply origin name f (some ⟨origin,name,query,some (wordToBytesBE 0)⟩) = false :=
  bad_reply _ reject_zero

theorem absent :
    matchesReply origin name f (some ⟨origin,name,query,none⟩) = false :=
  bad_reply _ (by simp)

theorem no_query : matchesReply origin name none entry = false := by cases entry <;> rfl

theorem changed_endpoint {label : String} (ne : label ≠ name) {reply : Option Bytes} :
    matchesReply origin name f (some ⟨origin,label,query,reply⟩) = false := by
  cases f <;> simp [matchesReply,ne]

theorem anonymous : matchesReply origin "" f entry = false := by
  cases f <;> cases entry <;> simp [matchesReply]

#assert_axioms multiple_injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms product_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_reply [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_point [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_basis [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_sum [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms reject_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms forged [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms negative [propext, Classical.choice, Quot.sound] native []
#assert_axioms absent [propext, Classical.choice, Quot.sound] native []
#assert_axioms no_query [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_endpoint [propext, Classical.choice, Quot.sound] native []
#assert_axioms anonymous [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

