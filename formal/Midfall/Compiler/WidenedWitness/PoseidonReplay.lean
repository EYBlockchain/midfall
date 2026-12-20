import Midfall.Compiler.WidenedWitness.PoseidonPinned
import Midfall.Compiler.Backend.Poseidon.Native
import Midfall.Compiler.Coverage.ReceiptPreview

/-! The independent F1 packet pair has opposite native results under the
external placement. Derive the pinned source replay, public setup
receipt, and first-pass source identity from generation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.F1.External

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance replayF1G1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance replayF1G2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open WidenedWitness DeciderRequest.Bootstrap

theorem distinct_verdicts : Opposite externalInput positive negative :=
  opposite accepted rejected

theorem replay_pinned {fuel : Nat} {a : Decider.Build}
    (hg : Decider.generate fuel externalInput pinned = some a) :
    Replay fuel externalInput pinned a positive negative :=
  replay hg distinct_verdicts

def provisionalInput : Backend.Input := { input with flags := widened.flags provisional }

theorem provisional_model : widened.Denotes provisional provisionalInput :=
  ⟨request.sG2,publicPoint_bytes,rfl⟩

theorem model : widened.Denotes pinned externalInput :=
  ⟨request.sG2,publicPoint_bytes,rfl⟩

def order (fuel : Nat) (source : Bytes) : Delivery.Job :=
  ⟨widenedBytes,.ceremony,pinned,some source,widened.key.domain.k,fuel⟩

theorem issue {n fuel : Nat} {first a : Decider.Build}
    (hi : Decider.generate n provisionalInput provisional = some first)
    (hg : Decider.generate fuel externalInput pinned = some a) :
    ∃ src receipt, preview widened.key.domain.k n widenedBytes = some (widened.frame,src) ∧
      a.files.evaluator = some src ∧ (order fuel src).issue = some receipt ∧
      Delivery.Receipt.check (order fuel src) receipt = true ∧
      Delivery.Evidence (order fuel src) receipt externalInput a ∧
      Decider.check fuel externalInput pinned a.files = true ∧
      Replay fuel externalInput pinned a positive negative := by
  obtain ⟨src,he,hp⟩ := Coverage.Preview.source advertised provisional_model model hi hg
    (le_refl widened.key.domain.k)
  obtain ⟨receipt,hj,hc,hr⟩ := Coverage.widened_receipt advertised model hg
    (order := order fuel src) rfl he.symm rfl rfl le_rfl rfl
  exact ⟨src,receipt,hp,he,hj,hc,hr,Decider.check_iff.mpr ⟨a,hg,rfl⟩,replay_pinned hg⟩

#assert_axioms distinct_verdicts [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay_pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms provisional_model [propext, Classical.choice, Quot.sound] native []
#assert_axioms model [propext, Classical.choice, Quot.sound] native []
#assert_axioms issue [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.F1.External
