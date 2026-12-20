import Midfall.Compiler.Optimized.Runtime
import Midfall.Compiler.Public.Derived

/-! The optimized public API and its deployment theorem. Both the
constructor and executable verifier are checked on the new source bytes.
Only the proof layout, setup, native verifier and key image are shared
with the canonical release. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Midfall.Yul.Bridge (Obs WorldEq)
open Solidity (Bundle Released scope viewOf At Exact Rejects fresh)
open Release (Artifact BackendLaws)
open Direct (Build heap word)
open Direct.Structured (guardText guardBody)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {fuel : Nat} {b : Bundle} {a : Artifact}
  {o : Direct.Product} {fs : Block} {d : Build} {gen : Emit.Generated} {opts : Options}
  {product : PairingProduct} {gas : ExternalGas} {cd : Bytes}


open Solidity (PublicAPI SourceYes Run)
open Solidity.Interface (Initialized Deployment CallResult)
open Release (Equivalent Agreement)
variable {C : Solidity.Context} {W : ExecEnv} {addr : U256}

theorem publicAPI (h : compile fuel gi opts = some a) (laws : BackendLaws gi product gas) :
    PublicAPI gi a.out a.files product gas := by
  obtain ⟨o,fs,gen,v⟩ := compile_sound h
  obtain ⟨p,hp,pins,_⟩ := v.emitted
  have hk : Source.Key.check a.files.2 a.out.out.plan.vk = true := by
    rw [v.printed]
    simp only [files,Release.Artifact.out]
    obtain ⟨_,hs⟩ := v.checked.source.source
    exact hs.keyOk
  refine ⟨⟨p,hp,pins⟩,v.constructor,hk,?_,?_,?_⟩
  · intro s t exit
    exact Source.Key.runs_iff hk (PointCheck.calls_functional _) laws.functional _ _ _
  · intro world args res
    exact Constructor.run_iff v.constructor laws.precompiles laws.functional
  · intro cd C hm h0 hC
    exact v.runtime laws hm h0 hC

theorem equivalent (h : compile fuel gi opts = some a) (laws : BackendLaws gi product gas)
    (h0 : C.world.callvalue = 0) (hC : C.Matches a.out) :
    Equivalent gi a product gas C := by
  obtain ⟨ref,href,he⟩ := base h
  exact Release.equivalent_of_api href he laws (publicAPI h laws) h0 hC

theorem deployed (h : compile fuel gi opts = some a) (laws : BackendLaws gi product gas)
    {args : Bytes} {bid : U256} (hi : Initialized a.files product gas W addr args bid C) :
    Deployment gi a.out a.files product gas W addr args bid C ∧ Equivalent gi a product gas C :=
  let d := (publicAPI h laws).initialized hi
  ⟨d,equivalent h laws d.value d.key⟩

theorem deploy (h : compile fuel gi opts = some a) (laws : BackendLaws gi product gas)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let C := Constructor.context a.out W addr
    Deployment gi a.out a.files product gas W addr (wordToBytesBE addr)
      a.out.out.model.buildId C ∧ Equivalent gi a product gas C :=
  deployed h laws ((publicAPI h laws).deploy hw ha).toInitialized

theorem checked_execution {pair : Release.Files} (h : checkFiles fuel gi opts pair = true)
    (laws : BackendLaws gi product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    ∃ a C, compile fuel gi opts = some a ∧ a.files = pair ∧
      Deployment gi a.out pair product gas W addr (wordToBytesBE addr) a.out.out.model.buildId C ∧
      (∀ cd, cd.size < 2^36 → CallResult a.out C cd (Run (callsOf product) gas pair.1 C cd)
        (LeanAccepts (a.render gi) keccak256 cd)) ∧ Equivalent gi a product gas C := by
  obtain ⟨a,hc,rfl⟩ := checkFiles_iff.mp h
  obtain ⟨d,eq⟩ := deploy hc laws hw ha
  exact ⟨a,_,hc,rfl,d,fun _ => (publicAPI hc laws).calls d.key,eq⟩

theorem agreement {budget : Nat} {q : Artifact} {X Y : Solidity.Context}
    (hq : Release.compile budget gi .qvm = some q) (h : compile fuel gi opts = some a)
    (laws : BackendLaws gi product gas)
    (hx₀ : X.world.callvalue = 0) (hx : X.Matches q.out)
    (hy₀ : Y.world.callvalue = 0) (hy : Y.Matches a.out) :
    Agreement gi q a product gas X Y := by
  obtain ⟨ref,href,he⟩ := base h
  have same : ref.out = a.out := congrArg (fun x : Bundle => x.base.output) he
  have replacement : ref.withFiles a.files = a := by
    unfold Release.Artifact.withFiles
    rw [he]
  have api := publicAPI h laws
  rw [← same] at api hy
  have both := Release.replacement_both hq href laws api hx₀ hx hy₀ hy
  rwa [replacement] at both

/-- A single deployment suffices for arbitrary supplied calldata and
for every compressed proof at the requested public-input arity. -/
theorem certified_compiler (h : compile fuel gi opts = some a)
    (laws : BackendLaws gi product gas) (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    let params := ParamsVerifierKZG.ofParams gi.srs.g2 gi.srs.sG2
    ∃ C, Deployment gi a.out a.files product gas W addr (wordToBytesBE addr)
      a.out.out.model.buildId C ∧
      (∀ cd, Runtime.Method cd →
        Exact (fresh C.world cd) (Run (callsOf product) gas a.files.1 C cd)
          (LeanAccepts (a.render gi) keccak256 cd)) ∧
      (∀ π u, u.size = gi.cfg.numInstances →
        (verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok () ↔
          ∃ cd, a.encode gi π u = .ok cd ∧ SourceYes (callsOf product) gas a.files.1 C cd)) ∧
      (∀ cd, SourceYes (callsOf product) gas a.files.1 C cd ↔
        ∃ π u, u.size = gi.cfg.numInstances ∧ a.encode gi π u = .ok cd ∧
          verifyNative (Gₜ := Gₜ) gi.E Features.solidity params gi.vk u π = .ok ()) := by
  obtain ⟨d,eq⟩ := deploy h laws hw ha
  exact ⟨_, d, eq.runtime, eq.native, eq.caller⟩

#assert_axioms certified_compiler [propext, Classical.choice, Quot.sound] native []
#assert_axioms publicAPI [propext, Classical.choice, Quot.sound] native []
#assert_axioms equivalent [propext, Classical.choice, Quot.sound] native []
#assert_axioms deployed [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploy [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_execution [propext, Classical.choice, Quot.sound] native []
#assert_axioms agreement [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

