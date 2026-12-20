import Midfall.Compiler.Parity.Check
import Midfall.Compiler.Constructor.Certificate

/-!
Observation transport for both source files. All statements hold
for an arbitrary external-call relation and gas model. In particular
the target need not have deterministic calls or any successful runs.
Results, reverts, divergence in the sense of no terminating derivation,
and the actual paired context transfer in both directions.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parity

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Header Verifier)


open Midfall.Generator.Certified Midfall.Halo2 Midfall.Assumptions
open Midfall.Yul.Bridge (Obs Dialect)

variable {L F : Files} {c : ExternalCalls} {g : ExternalGas}
  {C : Solidity.Context} {cd args : Bytes} {o : Midfall.Yul.Bridge.Obs}
  {addr : U256} {W world : ExecEnv} {s t : EvmState}
  {result : Constructor.Result} {outcome : YulSemantics.Outcome}

namespace SameFiles

theorem verifier_eq (h : SameFiles L F) {v w : Verifier}
    (hv : Source.verifier L.1 = some v) (hw : Source.verifier F.1 = some w) :
    v = w := Option.some.inj (hv.symm.trans (h.verifier.parsed.trans hw))

theorem key_eq (h : SameFiles L F) {x y : Body}
    (hx : Source.key L.2 = some x) (hy : Source.key F.2 = some y) :
    x = y := Option.some.inj (hx.symm.trans (h.key.parsed.trans hy))

/-- Original trees and binding environments agree before any inlining.
Every constant table, function declaration, formal, local, builtin
and branch is inside the shared AST, with no renaming. -/
theorem bindings (h : SameFiles L F) {v w : Verifier}
    (hv : Source.verifier L.1 = some v) (hw : Source.verifier F.1 = some w)
    (c : ExternalCalls) (g : ExternalGas) :
    v.head = w.head ∧ v.probe = w.probe ∧ v.first = w.first ∧ v.second = w.second ∧
    v.head.constants = w.head.constants ∧
    Solidity.top c g v.probe = Solidity.top c g w.probe ∧
    Solidity.top c g v.first = Solidity.top c g w.first ∧
    Solidity.top c g v.second = Solidity.top c g w.second ∧
    v.smoke = w.smoke ∧ ∀ a, v.body a = w.body a := by
  rw [h.verifier_eq hv hw]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

theorem key_runs (h : SameFiles L F) :
    Source.Key.Runs c g L.2 s outcome t ↔ Source.Key.Runs c g F.2 s outcome t := by
  unfold Source.Key.Runs
  rw [h.key.parsed]

theorem key_check (h : SameFiles L F) (vk : Halo2VerifyingKey) :
    Source.Key.check L.2 vk = Source.Key.check F.2 vk := by
  unfold Source.Key.check
  rw [h.key.parsed]

theorem key_run (h : SameFiles L F) {code : List UInt8} :
    Constructor.KeyRun c g L.2 W code ↔ Constructor.KeyRun c g F.2 W code := by
  simp only [Constructor.KeyRun,h.key_runs]

theorem constructor_run (h : SameFiles L F) :
    Constructor.Run c g L.1 W args result ↔ Constructor.Run c g F.1 W args result := by
  unfold Constructor.Run
  rw [h.verifier.parsed]

theorem pair_run (h : SameFiles L F) :
    Constructor.PairRun c g L W addr args world result ↔
      Constructor.PairRun c g F W addr args world result := by
  simp only [Constructor.PairRun,h.key_run,h.constructor_run]

theorem evaluate (h : SameFiles L F) :
    Constructor.evaluate L.1 W args = Constructor.evaluate F.1 W args := by
  unfold Constructor.evaluate
  rw [h.verifier.parsed]

theorem runs (h : SameFiles L F) :
    Solidity.Runs c g L.1 addr s o ↔ Solidity.Runs c g F.1 addr s o := by
  unfold Solidity.Runs
  rw [h.verifier.parsed]

theorem run (h : SameFiles L F) :
    Solidity.Run c g L.1 C cd o ↔ Solidity.Run c g F.1 C cd o := by
  unfold Solidity.Run
  rw [h.verifier.parsed]

theorem calls (h : SameFiles L F) (c : ExternalCalls) (g : ExternalGas) :
    Solidity.Run c g L.1 = Solidity.Run c g F.1 := by
  funext C cd o
  exact propext h.run

theorem constructors (h : SameFiles L F) (c : ExternalCalls) (g : ExternalGas) :
    Constructor.Run c g L.1 = Constructor.Run c g F.1 := by
  funext W args res
  exact propext h.constructor_run

theorem pairs (h : SameFiles L F) (c : ExternalCalls) (g : ExternalGas) :
    Constructor.PairRun c g L = Constructor.PairRun c g F := by
  funext W addr args world res
  exact propext h.pair_run

theorem key_runs_eq (h : SameFiles L F) (c : ExternalCalls) (g : ExternalGas) :
    Source.Key.Runs c g L.2 = Source.Key.Runs c g F.2 := by
  funext s out t
  exact propext h.key_runs

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

theorem validate (h : SameFiles L F) (gi : GenInput r G₁ G₂ Gₜ) :
    Constructor.validate gi L.1 = Constructor.validate gi F.1 := by
  unfold Constructor.validate
  rw [h.verifier.parsed]

#assert_axioms bindings [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_runs_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairs [propext, Classical.choice, Quot.sound] native []
#assert_axioms constructors [propext, Classical.choice, Quot.sound] native []
#assert_axioms calls [propext, Classical.choice, Quot.sound] native []
#assert_axioms validate [propext, Classical.choice, Quot.sound] native []

end SameFiles

end Midfall.CheckedGenerator.Parity
