import Midfall.Compiler.Opening.Active
import Midfall.Compiler.Opening.Interface
import Midfall.Compiler.Opening.Native
import Midfall.Compiler.Opening.Run

/-!
The checked multipoint opening stage. On the actual closed Yul block
the original Lean KZG preparation either succeeds with the exact pair
of points at the two output addresses or fails with a target revert.
Both alternatives start from the post-quotient state, in either mode.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)
open Midfall.LoweringV2
open Midfall.Lowering.Stage
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (ExecStmts FunEnv VEnv)
open Solidity (Bundle)

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]

variable {gi : GenInput r G G₂ Gₜ} {b : Bundle} {x : SnapXcript r G}
    {ms : List (Msg FrR G)} {inst : Array FrR} {es : Direct.Terms r}
    {t₁ t₂ t₃ : Transcript} {s t u : EvmState}
    {gas : ExternalGas} {product : PairingProduct}
    {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}

theorem Valid.outputs {ι : Inputs G} {p : Program} {vk : VerifyingKey FrR G} {l : Vm.Plan}
    {out : Heap} {gs : List Term} (h : Valid p vk l out gs) (hr : Ready ι s t out) :
    Paired ι.codec l (ι.point (pn l.memory.piMptr)) (sumPoint ι (p.rhs vk l)) s t := by
  obtain ⟨a,ha,h₁⟩ := h.lhs
  obtain ⟨b,hb,h₂⟩ := h.rhs
  refine ⟨hr.toFrame,?_,?_,hr.kept h.g2,hr.kept h.negSG2⟩
  · rw [hr.point ha,samePoint_sound h₁,sumPoint_unit]
  · rw [hr.point hb,samePoint_sound h₂]

theorem combine {ι : Inputs G} {p : Program} {v : Rename G}
    (hc : Certificate gi.vk b.base.output b.reads ((renderOf gi b.base.output).slice .pcs) p)
    (he : Middle.collect gi b x es = .ok (p.qs.map v.query))
    (hv : Interprets ι v gi.vk b.base.output p P.g₁ (tailOf x.r))
    (hm : ι.codec = gi.E.g1)
    (hn : Conforms ι p gi.vk b.base.output (tailOf x.r) t₃ (native gi (p.qs.map v.query) t₂))
    (hp : Preconditions (p.ctx gi.vk b.base.output.out.plan) ι t f V)
    (hr : Ready ι t t (initial gi.vk b.base.output
      (symbols gi.vk b.base.output.out.plan b.reads))) :
    ResultOf product gas gi b x es t₂ t₃ f V t := by
  obtain ⟨out,gs,ht,hout⟩ := hc.trace
  have hrun := run_sound hp hr (fuel := testFuel ((renderOf gi b.base.output).slice .pcs))
    (body := (renderOf gi b.base.output).slice .pcs) ht
  have hg : gs = p.gs gi.vk b.base.output := hout.guards_eq
  rw [hg] at hrun
  refine ⟨_,he,?_⟩
  rcases hn with ⟨clean,d,hprep,hd⟩ | ⟨dirty,e,hh⟩
  · obtain ⟨w,hw,hready⟩ := (hrun.resolve_right (fun h => h.1 clean)).2
    refine .inl ⟨d,w,hprep,hw,?_⟩
    have pair := hout.outputs hready
    rw [hm,hv.pi] at pair
    rw [hd.1,hd.2]
    exact pair
  · obtain ⟨W,w,bs,hw,hhalt⟩ := (hrun.resolve_left (fun h => dirty h.1)).2
    exact .inr ⟨e,W,w,bs,hh,hw,hhalt⟩

set_option maxHeartbeats 1100000 in
theorem execute_pcs
    (ok : check gi.vk b.base.output b.reads ((renderOf gi b.base.output).slice .pcs) = true)
    (hc : G1CodecLaws gi.E.g1)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hf : gi.E.field.numBits = 255) (hn : inst.size < 2^31)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hv : Live gi.E.g1 P.g₁ gi.vk b.base.output x.trace x.alg es (tailOf x.r) u t)
    (hi : HasInverse f (scratch b.base.output.out.plan))
    (hr : V.get "r" = some (Direct.word r)) (hon : V.get "success" = some 1) :
    ResultOf product gas gi b x es t₂ t₃ f V t := by
  obtain ⟨p,hp⟩ := checked ok
  have hand := hp.counts hn reads.parse reads.algebra
  let pub := Weights.publicValue gi.vk x.alg.x x.alg.xn inst
  let ι := p.inputs gi.vk b.base.output gi.E.g1 t pub (tailOf x.r)
  let v := activeRename ι gi.vk b.base.output x.alg.x es
  have hmem : ScalarMemory ι.scalar t pub (tailOf x.r) := full_memory _ _ _ _ _
  have ht := tokens hp.addresses hand hv.evaluations hmem
  have hd := hand.lengths hp.addresses ht
  have hpoints := point_facts hc hp.addresses hand hd hv
  have hs := scalar_facts hp.addresses hmem hv
  have he : Middle.collect gi b x es = .ok (p.qs.map v.query) :=
    collector_active hp.source hp.addresses hand hpoints hs ht
  have hι : Interprets ι v gi.vk b.base.output p P.g₁ (tailOf x.r) :=
    interprets_active hp.addresses hpoints hv pub p
  have hprep := hι.native (P := P) hp hf reads.openings gi.E.fewerPointSetsRuntime
  refine combine hp he hι rfl hprep ?_ (ready hp.addresses hand hpoints hv pub p)
  exact ⟨prepared_context hp.addresses hv pub p,Curve.of_holds (P := P) hc holds,hi,hr,hon⟩

#assert_axioms execute_pcs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
