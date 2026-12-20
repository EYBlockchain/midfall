import Midfall.Compiler.Backend.ExampleModes
import Midfall.Compiler.Public.Both

/-!
An executable receipt for the example. Checking it binds both complete
source pairs and the two concrete calls. The proof below links every
successful receipt check to initialized contexts and opposite verified
verdicts in both modes. The runtime smoke test lives in scripts/ExampleRun.lean.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance callModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance callModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


open Solidity.Interface (Initialized)
open Midfall.Yul.Bridge (Obs)

/-- The four files in compiler order and the two caller byte strings. -/
structure Receipt where
  qvm : Release.Files
  direct : Release.Files
  good : Bytes
  bad : Bytes

def issue (fuel : Nat) : Option Receipt := do
  let (q,d) ← Release.compilePair fuel input
  let yes ← packet 1
  let no ← packet g1zGen
  pure ⟨q.files,d.files,yes,no⟩

def Receipt.check (r : Receipt) (fuel : Nat) : Bool :=
  Release.checkFiles fuel input .qvm r.qvm &&
  Release.checkFiles fuel input .direct r.direct &&
  decide (packet 1 = some r.good) && decide (packet g1zGen = some r.bad)

private theorem method {q : CertOut} {π cd : Bytes}
    (h : LoweringV3.calldataOfV3 (renderOf input q) π #[0] = .ok cd)
    (hs : cd.size = 964) : Runtime.Method cd := by
  refine ⟨?_,by omega⟩
  obtain ⟨ms,_,eq⟩ := (encoded_iff_wire (renderOf input q) (u := #[0]) rfl).mp h
  rw [eq]
  unfold Midfall.Lowering.calldataOf Midfall.Lowering.encodeCalldataRaw
    Midfall.Generator.encodeCalldata
  simp only [Midfall.Generator.bytesFromNats, Midfall.Generator.bytesToNats,
    Midfall.Generator.fnSigVerifyProof, bytesTake]
  rfl

structure Calls (good bad : Bytes) : Prop where
  goodSize : good.size = 964
  badSize : bad.size = 964
  distinct : good ≠ bad
  goodMethod : Runtime.Method good
  badMethod : Runtime.Method bad

theorem packets :
    ∃ good bad, packet 1 = some good ∧ packet g1zGen = some bad ∧ Calls good bad := by
  obtain ⟨q,d,good,bad,hq,hd,hg,hb,hne,s,_⟩ := raw_witness
  have hw := (works hq hd).1
  exact ⟨good,bad,(emit hw 1).trans (congrArg Except.toOption s.goodWire),
    (emit hw g1zGen).trans (congrArg Except.toOption s.badWire),
    hg,hb,hne,method s.goodWire hg,method s.badWire hb⟩

variable {fuel : Nat} {x y : Release.Artifact} {m : Mode} {r : Receipt}

theorem issue_success (h : Release.compilePair fuel input = some (x,y)) :
    ∃ rcpt, issue fuel = some rcpt ∧ rcpt.check fuel = true ∧
      rcpt.qvm = x.files ∧ rcpt.direct = y.files := by
  obtain ⟨good,bad,hg,hb,_⟩ := packets
  obtain ⟨hx,hy⟩ := Release.compilePair_iff.mp h
  refine ⟨⟨x.files,y.files,good,bad⟩,?_,?_,rfl,rfl⟩
  · simp only [issue,h,hg,hb,Option.bind_eq_bind,Option.bind_some]
    rfl
  · simp only [Receipt.check,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨(Release.exact_files hx).mpr rfl, (Release.exact_files hy).mpr rfl⟩, hg⟩, hb⟩

private theorem packet_encoded {π : G₁z} {cd : Bytes} (h : Release.compile fuel input m = some x)
    (eq : packet π = some cd) : x.encode input (proof π) #[0] = .ok cd := by
  have hp : packet π = (x.encode input (proof π) #[0]).toOption := by
    simp only [packet,Release.layout h,env_eq,Option.bind_eq_bind,Option.bind_some]
    rfl
  rw [hp] at eq
  cases hh : x.encode input (proof π) #[0] with
  | ok bs => rw [hh] at eq; cases eq; rfl
  | error e => rw [hh] at eq; cases eq

#assert_axioms packets [propext, Classical.choice, Quot.sound] native []
#assert_axioms issue_success [propext, Classical.choice, Quot.sound] native []


structure CallVerdicts (src : Bytes) (C : Context) (good bad : Bytes) : Prop where
  goodRun : ∃! o, Run (callsOf product) gas src C good o
  goodYes : SourceYes (callsOf product) gas src C good
  badRuns : Rejects (fresh C.world bad) (Run (callsOf product) gas src C bad)
  badNo : ¬ SourceYes (callsOf product) gas src C bad

private theorem result {C : Context} (h : Release.compile fuel input m = some x)
    (e : Release.Equivalent input x product gas C)
    (hg : packet 1 = some r.good) (hb : packet g1zGen = some r.bad) (hc : Calls r.good r.bad) :
    CallVerdicts x.files.1 C r.good r.bad := by
  have yes := (e.encoded _ _ _ (packet_encoded h hg)).mp accepted
  have no := mt (e.encoded _ _ _ (packet_encoded h hb)).mpr changed_opening
  refine ⟨(e.runtime r.good hc.goodMethod).unique,yes,?_,no⟩
  obtain ⟨o,runs,ok|err⟩ := e.runtime r.bad hc.badMethod
  · exact (no ((e.decoded _).mpr ok.1)).elim
  · exact ⟨o,err.2,runs⟩

/-- Two key installations from the received files in fresh worlds.
The constructor arguments encode the chosen installation addresses. -/
structure Replay (r : Receipt) (fuel : Nat) (x y : Release.Artifact) (X Y : Context) : Prop where
  vmBuilt : Release.compile fuel input .qvm = some x
  directBuilt : Release.compile fuel input .direct = some y
  vmFiles : x.files = r.qvm
  directFiles : y.files = r.direct
  vmInit : Initialized r.qvm product gas {} 0x100 (wordToBytesBE 0x100) x.out.out.model.buildId X
  directInit : Initialized r.direct product gas {} 0x101 (wordToBytesBE 0x101) y.out.out.model.buildId Y
  agreement : Release.Agreement input x y product gas X Y
  calls : Calls r.good r.bad
  qvm : CallVerdicts r.qvm.1 X r.good r.bad
  direct : CallVerdicts r.direct.1 Y r.good r.bad

theorem Receipt.sound (h : r.check fuel = true) :
    ∃ x y X Y, Replay r fuel x y X Y := by
  simp only [Receipt.check,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hq,hd⟩,hg⟩,hb⟩ := h
  obtain ⟨g,b,eg,eb,c⟩ := packets
  have hc : Calls r.good r.bad := by
    rw [Option.some.inj (hg.symm.trans eg),Option.some.inj (hb.symm.trans eb)]
    exact c
  obtain ⟨x,y,X,Y,hx,hy,xq,yd,xi,yi,e⟩ := Release.checkPair
    hq hd (product := product) (gas := gas) ⟨holds,codec,functional⟩
    (W₁ := {}) (W₂ := {}) (a₁ := 0x100) (a₂ := 0x101) rfl rfl (by decide) (by decide)
  refine ⟨x,y,X,Y,hx,hy,xq,yd,xi,yi,e,hc,?_,?_⟩
  · rw [← xq]
    exact result hx e.qvm hg hb hc
  · rw [← yd]
    exact result hy e.direct hg hb hc

theorem replay (h : Release.compilePair fuel input = some (x,y)) :
    ∃ r X Y, issue fuel = some r ∧ r.check fuel = true ∧ Replay r fuel x y X Y := by
  obtain ⟨r,hr,hc,_,_⟩ := issue_success h
  obtain ⟨x',y',X,Y,e⟩ := Receipt.sound hc
  obtain ⟨hx,hy⟩ := Release.compilePair_iff.mp h
  rw [Option.some.inj (hx.symm.trans e.vmBuilt),Option.some.inj (hy.symm.trans e.directBuilt)]
  exact ⟨r,X,Y,hr,hc,e⟩

#assert_axioms Receipt.sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms replay [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
