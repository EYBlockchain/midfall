import Midfall.Compiler.Backend.Poseidon.Prepare

/-!
Share decoded transcript preimages across the ten lookups.
The byte lists match the previously certified cache entries exactly.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1memoModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1memoModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

open Lean

def refresh (e : Digest.Entry) (xs : List Nat)
    (h : e.key.data.toList = xs.map Nat.toUInt8) : Digest.Entry :=
  ⟨⟨⟨xs.map Nat.toUInt8⟩⟩,e.value, by
    have hb : e.key = ⟨⟨xs.map Nat.toUInt8⟩⟩ := ByteArray.ext (Array.toList_inj.mp h)
    rw [← hb]
    exact e.valid⟩

local syntax "preimage%" num : term
local elab_rules : term
  | `(preimage% $i:num) => do
    let some d := entries[i.getNat]? | throwError "unknown challenge {i}"
    return toExpr (d.key.data.toList.map UInt8.toNat)

private def challenge0 := refresh entries[0] (preimage% 0) (by decide +kernel)
private def challenge1 := refresh entries[1] (preimage% 1) (by decide +kernel)
private def challenge2 := refresh entries[2] (preimage% 2) (by decide +kernel)
private def challenge3 := refresh entries[3] (preimage% 3) (by decide +kernel)
private def challenge4 := refresh entries[4] (preimage% 4) (by decide +kernel)
private def challenge5 := refresh entries[5] (preimage% 5) (by decide +kernel)
private def challenge6 := refresh entries[6] (preimage% 6) (by decide +kernel)
private def challenge7 := refresh entries[7] (preimage% 7) (by decide +kernel)
private def challenge8 := refresh entries[8] (preimage% 8) (by decide +kernel)
private def challenge9 := refresh entries[9] (preimage% 9) (by decide +kernel)

def memo : Bytes → H256 :=
  Digest.lookup [challenge0,challenge1,challenge2,challenge3,challenge4,
    challenge5,challenge6,challenge7,challenge8,challenge9]

theorem memo_eq : hash = memo := hash_eq.trans (Digest.lookup_eq _).symm

#assert_axioms memo_eq [propext, Classical.choice, Quot.sound] native []

end Fast

end F1
end Midfall.CheckedGenerator.Backend
