import Midfall.Compiler.Optimized.Continue
import Midfall.Compiler.Optimized.Invoke

/-! End-to-end behavior of the verifier method in the generated
optimized Solidity source, including malformed ABI, invalid points,
size mismatches, parser failures and all algebraic outcomes. -/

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


open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Solidity (Call Bounds Eligible Run startLocals call_of_context entered rejectABI
  matchesSize shape_iff load_open load_revert copied copied_bytes accepted_eligible has_fail
  bounds_of_envelope invalid_no)
variable {C : Solidity.Context}

set_option maxHeartbeats 1200000 in
theorem Verified.entry (v : Verified fuel gi opts a o fs gen) (laws : BackendLaws gi product gas)
    (call : Call (a.render gi) C.authorized cd (fresh C.world cd)) :
    let s := fresh C.world cd
    Exact s (At (scope (callsOf product) gas gi a.bundle.base C.authorized) s [] s
      (assembly gi a.bundle o.build gen.body C.authorized))
      (LeanAccepts (a.render gi) keccak256 cd) := by
  let s := fresh C.world cd
  let u := touchMemory s 64 32
  let addr := C.authorized
  let f := scope (callsOf product) gas gi a.bundle.base addr
  let R := renderOf gi a.bundle.base.output
  have h := v.checked
  have hc := LoweringV3.callsOf_functional product
  have hg := laws.functional
  have hb : cd.size < 2^256 := lt_trans call.method.2 (by decide)
  have hi := shape_iff h.source.load h.source.entry cd call.method.1 hb
  have hm : pfxMemWord s.memory R.pv.memory.transcriptMptr = 0 :=
    (pfxMemWord_eq_zero _ _ h.source.constants.2.2.2.2.2.2.2).mpr call.memory
  have ok : PointCheck.check R.pv = true := h.suitable.2.2.2
  have elig : LeanAccepts R keccak256 cd → Eligible R cd :=
    accepted_eligible laws.precompiles laws.codec.eipRoundtrip
  have ht : u.env.calldata = cd.data.toList := call.calldata
  dsimp only [assembly]
  by_cases ha : pfxAbiWord cd.data.toList R.plan.proofLayout.proofEnd = 0
  · refine Exact.step s hc hg (entered f s h.source.entry addr (by rw [call.calldata]; exact ha) hm) ?_
    by_cases good : PointCheck.Good R.pv cd
    · obtain ⟨t,hp,frame⟩ := PointCheck.pass f (startLocals addr) ok ht hb good
      refine Exact.step u hc hg hp ?_
      by_cases hs : matchesSize R.pv cd.data.toList = true
      · have he : Eligible R cd := ⟨hi.mp ⟨ha,hs⟩,good⟩
        have hv := load_open f t h.source.load h.source.common.wire addr (frame.deployed call.key)
          (by rw [frame.env,ht]; exact hs)
        refine Exact.step t hc hg hv ?_
        rw [frame.copied ok]
        refine v.continuation (s := Solidity.prepared gi a.bundle.base s t.returndata)
          (s₀ := s) laws he ⟨rfl,rfl⟩
          (copied_bytes (touchMemory s 64 32) (viewOf gi a.bundle.base)) ?_ addr
        simp [WorldEq,Solidity.prepared,copied,touchMemory]
      · have hv := load_revert f t h.source.load h.source.common.wire
          (has_fail h.source.entry addr _) h.source.entry addr (frame.deployed call.key)
          (by rw [frame.env,ht]; exact Bool.eq_false_iff.mpr hs)
        exact (At.reject t hc hg hv rfl _).exact _ (fun hacc => hs (hi.mpr (elig hacc).1).2)
    · obtain ⟨t,hp,_⟩ := PointCheck.fail f (startLocals addr) ok ht hb good
      exact (At.reject u hc hg hp rfl _).exact _ (fun hacc => good (elig hacc).2)
  · have reject := rejectABI f s h.source.entry addr (by rw [call.calldata]; exact ha)
    exact (At.reject s hc hg reject rfl _).exact _ (fun hacc => ha (hi.mpr (elig hacc).1).1)

theorem Verified.runtime (v : Verified fuel gi opts a o fs gen) (laws : BackendLaws gi product gas)
    (hm : Runtime.Method cd) (h0 : C.world.callvalue = 0) (hC : C.Matches a.out) :
    Exact (fresh C.world cd) (Run (callsOf product) gas a.files.1 C cd)
      (LeanAccepts (a.render gi) keccak256 cd) := by
  have hc := LoweringV3.callsOf_functional product
  have hi := fun obs => v.invoke (obs := obs) hm h0 hc laws.functional
  by_cases hb : Bounds cd
  · exact Exact.finish _ (v.entry laws (call_of_context v.checked.toProtected hC hm))
      (fun obs => (hi obs).trans (by rw [ite_eq_left hb]))
  · have elig : LeanAccepts (a.render gi) keccak256 cd → Eligible (a.render gi) cd :=
      accepted_eligible laws.precompiles laws.codec.eipRoundtrip
    exact Rejects.exact _ ⟨_,invalid_no _,fun obs =>
      (hi obs).trans (by rw [ite_eq_right hb])⟩
      (fun hacc => hb (bounds_of_envelope (elig hacc).1 hm.2))

#assert_axioms Verified.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms Verified.runtime [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

