import Midfall.Compiler.Coverage.Receipt

/-!
Witness common to all three public inline lowerings. Both successful
encodings run in a single named-source deployment. Yes and No include
preservation of the fresh world and specify the exact halt result.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance witnessModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance witnessModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Sample


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

open Midfall.Yul.Bridge (Obs)
open Solidity (Context Native Yes No fresh)
open Scope.Lookup (Run Deployment Initialized)
open Release (Artifact)
open Release.Pinned (Request)

structure Inputs where
  live : Bytes
  changed : Bytes
  u : Array (Fr r)
  good : Bytes
  bad : Bytes

structure Pair (q : Request) (s : Inputs) : Prop where
  arity : s.u.size = q.instances
  different : s.good ≠ s.bad
  positive : Native q.input s.live s.u
  negative : ¬Native q.input s.changed s.u
  encoded : ∀ {fuel t a}, Codegen.generate fuel q.input t = some a →
    a.encode q.input s.live s.u = .ok s.good ∧ a.encode q.input s.changed s.u = .ok s.bad

structure Call (src : Bytes) (C : Context) (cd : Bytes)
    (answer : EvmState → Obs → Prop) : Prop where
  method : Runtime.Method cd
  run : ∃! o, Run (callsOf product) gas src C cd o
  result : ∀ o, Run (callsOf product) gas src C cd o → answer (fresh C.world cd) o
  world : ∀ o, Run (callsOf product) gas src C cd o → o.worldUnchanged (fresh C.world cd)

structure Witness (q : Request) (s : Inputs) (j : Codegen.Job)
    (a : Artifact) (b : Codegen.Receipt) (C : Context) : Prop where
  domain : Coverage.BaseAdvertised j.target q
  denotes : j.Denotes q
  proviso : j.Proviso
  generated : Codegen.generate j.fuel q.input j.target = some a
  issued : j.issue = some b
  files : Codegen.check j.fuel q.input j.target a.files = true
  checked : Codegen.Receipt.check j b = true
  bound : Codegen.Evidence j b q a
  laws : Release.BackendLaws q.input product gas
  initialized : Initialized b.files product gas {} 0x100
    (wordToBytesBE 0x100) a.out.out.model.buildId C
  messages : Pair q s
  goodEncoding : a.encode q.input s.live s.u = .ok s.good
  badEncoding : a.encode q.input s.changed s.u = .ok s.bad
  yes : Call b.files.1 C s.good Yes
  no : Call b.files.1 C s.bad No

variable {q : Request} {s : Inputs} {j : Codegen.Job} {a : Artifact} {b : Codegen.Receipt}
  {C : Context} {t : Codegen.Target} {fuel : Nat}

theorem from_generation (hd : Coverage.BaseAdvertised t q) (hw : Pair q s)
    (hj : j.Denotes q) (hp : j.Proviso) (ht : j.target = t) (hn : j.fuel = fuel)
    (hg : Codegen.generate fuel q.input t = some a) :
    ∃ b, Witness q s j a b (Constructor.context a.out {} 0x100) := by
  subst t fuel
  obtain ⟨b,hi,hc,he⟩ := Coverage.base_receipt hg hj hp rfl rfl
  obtain ⟨di,ex⟩ := he.deploy (W := {}) (addr := 0x100) rfl (by decide)
  obtain ⟨ey,en⟩ := hw.encoded hg
  obtain ⟨uy,ry⟩ := ex.observe ey
  obtain ⟨un,rn⟩ := ex.observe en
  have hy := fun o h => (ry o h).1.mpr hw.positive
  have hz := fun o h => (rn o h).2.mpr hw.negative
  have hm := (Release.Pinned.laws q).codec.toG1CodecLaws
  refine ⟨b,hd,hj,hp,hg,hi,(Codegen.files_iff hg).mpr rfl,hc,he,
    Release.Pinned.laws q,di.toInitialized,hw,ey,en,?_,?_⟩
  · rw [he.sources]
    exact ⟨Codegen.method hg hm ey,uy,hy,fun o h => (hy o h).2.2⟩
  · rw [he.sources]
    exact ⟨Codegen.method hg hm en,un,hz,fun o h => (hz o h).2.2⟩

def Complete (q : Request) (s : Inputs) (p : Ceremony.Point) (t : Codegen.Target)
    (fuel : Nat) : Prop :=
  ∃ a b b' C,
    Witness q s (Coverage.disclosed q t fuel) a b C ∧
    Witness q s (Coverage.publicPoint q p t fuel) a b' C

theorem both (hd : Coverage.BaseAdvertised t q) (hw : Pair q s) {p : Ceremony.Point}
    (hp : p.bytes = g2foldToEip q.sG2) (hg : Codegen.generate fuel q.input t = some a) :
    Complete q s p t fuel := by
  obtain ⟨dx,px⟩ := Coverage.disclosed_input q t fuel
  obtain ⟨dy,py⟩ := hd.point fuel hp
  obtain ⟨x,hx⟩ := from_generation hd hw dx px rfl rfl hg
  obtain ⟨y,hy⟩ := from_generation hd hw dy py rfl rfl hg
  exact ⟨a,x,y,_,hx,hy⟩

#assert_axioms both [propext, Classical.choice, Quot.sound] native []

end Sample
end Midfall.CheckedGenerator.Backend
