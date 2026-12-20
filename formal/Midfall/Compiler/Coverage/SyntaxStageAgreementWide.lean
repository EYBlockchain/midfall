import Midfall.Compiler.Coverage.SyntaxStageDelivery
import Midfall.Compiler.DeciderRequest.Deploy

/-! Construct both widened builds and compare every call in the initialized source contexts. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)

open Direct (Write)
variable {o : Direct.Product} {family : Source.Body} {d : Direct.Build}
  {g : Optimized.Emit.Generated} {opts : Optimized.Options}

variable {x : Release.Pinned.Request} {c : Codegen.Target} {m : Solidity.Mode}
  {rel : Bool} {ar : Release.Artifact}
namespace Agreement
open Scope.Lookup (Initialized Run)
open Solidity (Context fresh Yes No)
open Backend (product gas)
variable {c' : Codegen.Target} {a a' : Release.Artifact}
    {X Y : Context} {W W' : ExecEnv} {addr addr' bid bid' : U256} {args args' : Bytes}
    {t' : Decider.Target} {gi' : DeciderRequest.Model}
    {C C' : Decider.Context} {job job' : Decider.Build} {site site' : Decider.Site}
    {r r' : Delivery.Receipt} {budget : Nat}


open Decider (Site)

def Wide (gi gi' : DeciderRequest.Model) (job job' : Decider.Build) (C C' : Decider.Context) : Prop :=
  (∀ π u, job.encode gi π u = job'.encode gi' π u) ∧
  (∀ cd, Decider.Accepts product gas job.files C cd ↔
    Decider.Accepts product gas job'.files C' cd) ∧
  (∀ cd, Runtime.Method cd → ∀ x y,
    Decider.Run product gas job.files C cd x → Decider.Run product gas job'.files C' cd y →
    (Yes (fresh C.world cd) x ↔ Yes (fresh C'.world cd) y) ∧
    (No (fresh C.world cd) x ↔ No (fresh C'.world cd) y))

def Started (gi : DeciderRequest.Model) (job : Decider.Build)
    (site : Decider.Site) (W : ExecEnv) (addr : U256) (C : Decider.Context) : Prop :=
  Decider.Initialized product gas job.files (Site.put site W) addr
    (Decider.Deploy.encode addr (Site.account site)) C ∧
    Decider.Execution gi job product gas C

theorem start (h : Delivered fuel q t gi job r)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (hr : Site.Ready site addr) (hp : t.pin = Site.pin site) :
    ∃ C, Started gi job site W addr C :=
  h.evidence.certified.start hw ha hr hp

theorem compare (h : Delivered fuel q t gi job r)
    (k : Delivered budget q t' gi' job' r')
    (hi : Started gi job site W addr C) (ki : Started gi' job' site' W' addr' C') :
    Wide gi gi' job job' C C' := by
  have hc : DeciderRequest.Certified fuel (DeciderRequest.encode q) t gi job :=
    h.evidence.certified
  have kc : DeciderRequest.Certified budget (DeciderRequest.encode q) t' gi' job' :=
    k.evidence.certified
  exact hc.agreement kc hi.1 ki.1

theorem widened (ha : Advertised t q) (hb : Advertised t' q)
    (hu : Rotation.Fits q.key q.instances)
    (hw : W.callvalue = 0) (hd : addr.toNat < 2^160)
    (hr : Site.Ready site addr) (hp : t.pin = Site.pin site)
    (hw' : W'.callvalue = 0) (hd' : addr'.toNat < 2^160)
    (hr' : Site.Ready site' addr') (hp' : t'.pin = Site.pin site') :
    ∃ gi gi' job job' r r' C C',
      Delivered (deliveryBudget q t) q t gi job r ∧
      Delivered (deliveryBudget q t') q t' gi' job' r' ∧
      Started gi job site W addr C ∧ Started gi' job' site' W' addr' C' ∧
      Wide gi gi' job job' C C' := by
  obtain ⟨gi,job,r,h⟩ := widenedCoverage ha hu
  obtain ⟨gi',job',r',k⟩ := widenedCoverage hb hu
  obtain ⟨C,hi⟩ := start h hw hd hr hp
  obtain ⟨C',ki⟩ := start k hw' hd' hr' hp'
  exact ⟨gi,gi',job,job',r,r',C,C',h,k,hi,ki,compare h k hi ki⟩

end Agreement

#assert_axioms Agreement.start [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agreement.compare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agreement.widened [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
