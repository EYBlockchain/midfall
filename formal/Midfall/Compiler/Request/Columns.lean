import Midfall.Compiler.Request.Sequence

/-! All column kinds, phases, selectors and queries in declaration order.
Unlike the verifier's rotation comparison, the wire tags distinguish
`.cur` from `.value 0`, and similarly for the other named rotations. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

namespace Codec

local infixr:60 " ×ᶜ " => pair

def phase : Codec Phase := natural.map Phase.val Phase.mk (fun _ => rfl)

def advice : Codec Advice := phase.map Advice.phase Advice.mk (fun _ => rfl)

def kind : Codec Halo2.Any where
  put
    | .advice a => 0 :: advice.put a
    | .fixed => [1]
    | .instance => [2]
  get
    | 0::s => (advice.get s).map fun (a,t) => (.advice a,t)
    | 1::s => some (.fixed,s)
    | 2::s => some (.instance,s)
    | _ => none
  read x tail := by
    cases x with
    | advice a =>
      change (advice.get (advice.put a ++ tail)).map _ = _
      rw [advice.read]
      rfl
    | fixed | «instance» => rfl

def rotation : Codec Rotation where
  put
    | .cur => [0]
    | .next => [1]
    | .prev => [2]
    | .value i => 3 :: integer.put i
  get
    | 0::s => some (.cur,s)
    | 1::s => some (.next,s)
    | 2::s => some (.prev,s)
    | 3::s => (integer.get s).map fun (i,t) => (.value i,t)
    | _ => none
  read x tail := by
    cases x with
    | cur | next | prev => rfl
    | value i =>
      change (integer.get (integer.put i ++ tail)).map _ = _
      rw [integer.read]
      rfl

theorem unknown_kind {b : UInt8} (hb : 3 ≤ b.toNat) (s : Octets) :
    kind.get (b::s) = none := by
  simp [kind,show b ≠ 0 by rintro rfl; contradiction,show b ≠ 1 by rintro rfl; contradiction,show b ≠ 2 by rintro rfl; contradiction]

theorem unknown_rotation {b : UInt8} (hb : 4 ≤ b.toNat) (s : Octets) :
    rotation.get (b::s) = none := by
  simp [rotation,show b ≠ 0 by rintro rfl; contradiction,show b ≠ 1 by rintro rfl; contradiction,show b ≠ 2 by rintro rfl; contradiction,show b ≠ 3 by rintro rfl; contradiction]

def column : Codec Column :=
  (natural ×ᶜ kind).map
    (fun x => (x.index, x.columnType))
    (fun (a1,a2) => ⟨a1,a2⟩)
    (fun _ => rfl)

def selector : Codec Selector :=
  (natural ×ᶜ boolean).map
    (fun x => (x.index, x.isSimple))
    (fun (a1,a2) => ⟨a1,a2⟩)
    (fun _ => rfl)

def selectorFlag : Codec SelectorFlag :=
  (boolean ×ᶜ natural.option).map
    (fun x => (x.isSimple, x.colIdx))
    (fun (a1,a2) => ⟨a1,a2⟩)
    (fun _ => rfl)

def fixedQuery : Codec FixedQuery :=
  (natural.option ×ᶜ natural ×ᶜ rotation).map
    (fun x => (x.index, x.columnIndex, x.rotation))
    (fun (a1,a2,a3) => ⟨a1,a2,a3⟩)
    (fun _ => rfl)

def instanceQuery : Codec InstanceQuery :=
  (natural.option ×ᶜ natural ×ᶜ rotation).map
    (fun x => (x.index, x.columnIndex, x.rotation))
    (fun (a1,a2,a3) => ⟨a1,a2,a3⟩)
    (fun _ => rfl)

def adviceQuery : Codec AdviceQuery :=
  (natural.option ×ᶜ natural ×ᶜ rotation ×ᶜ phase).map
    (fun x => (x.index, x.columnIndex, x.rotation, x.phase))
    (fun (a1,a2,a3,a4) => ⟨a1,a2,a3,a4⟩)
    (fun _ => rfl)

def challenge : Codec Challenge :=
  (natural ×ᶜ phase).map
    (fun x => (x.index, x.phase))
    (fun (a1,a2) => ⟨a1,a2⟩)
    (fun _ => rfl)

def cell : Codec VirtualCell :=
  (column ×ᶜ rotation).map
    (fun x => (x.column, x.rotation))
    (fun (a1,a2) => ⟨a1,a2⟩)
    (fun _ => rfl)

def permutation : Codec PermutationArgument :=
  column.array.map PermutationArgument.columns PermutationArgument.mk (fun _ => rfl)

end Codec

#assert_axioms Codec.unknown_kind [propext, Quot.sound] native []
#assert_axioms Codec.unknown_rotation [propext, Quot.sound] native []
#assert_axioms Codec.rotation [propext, Quot.sound] native []
#assert_axioms Codec.adviceQuery [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Request

