import Midfall.Compiler.DirectLive
import Midfall.Compiler.VmExecution.Guarded

/-! One mode-independent numerator contract for both emitted programs.
The inputs are the native openings read back from a concrete memory
image. All inverse failures and all selector coefficients are included. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open YulSemantics (Step EvalExpr ExecStmt ExecStmts VEnv FunEnv Outcome)
open Midfall.Yul
open Midfall.LoweringV3 (PfxFacts pfxHead pfxTail pfxVkEnv preBlock_of_facts)
open Direct (num number_eval word heap)

variable {c : ExternalCalls} {g : ExternalGas}
  (funs : FunEnv (Bridge.Dialect c g)) (s : EvmState)
open Direct.Structured (Bindings Output guardBody guardText guardValid bindings)
open Vm.Execution (Live vkBase ySlot window_loaded window_runtime resultSlot selectorSlot)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3.VkClean (wordFrom_append_head wordFrom_drop wordFrom_wordToBytesBE)
open Midfall.LoweringV3.VkWindow (runtimeBytes_length)
open Direct.Structured (Setup Constants)
open Direct (Build Product)

open Direct.Structured (folded inverseFault)
open Vm.Execution (mainSlot native_result specialize nativeRows)
open Midfall.CheckedGenerator.Fold (bucket linearizationFold)


def beforeWrites (l : Vm.Plan) (p : Nat) : Prop :=
  (p + 32 ≤ resultSlot l ∨ resultSlot l + 32 ≤ p) ∧ p + 32 ≤ l.memory.selectorAccMptr ∧
  p + 32 ≤ mainSlot l ∧ p + 32 ≤ l.memory.quotientStackMptr

structure Result (l : Vm.Plan) (M : Vm.Memory) (s t : EvmState) (es : Direct.Terms r) : Prop where
  main : heap t (mainSlot l) = frWord (folded es (M 0 (ySlot l)) none)
  expected : heap t (resultSlot l) = frWord (-folded es (M 0 (ySlot l)) none)
  selectors : ∀ k ∈ l.sortedSimple,
    heap t (selectorSlot l k) = frWord (folded es (M 0 (ySlot l)) (some k))
  absent : ∀ k, k ∉ l.sortedSimple → folded es (M 0 (ySlot l)) (some k) = 0
  frame : ∀ p, beforeWrites l p → heap t p = heap s p
  state : t = {s with memory := t.memory, activeWords := t.activeWords}

def Bundle.numeratorBlock (b : Bundle) :=
  guardBody b.pieces ++ closed b.base (numerator b.base)

def Computes (b : Bundle) (M : Vm.Memory) (s : EvmState)
    (f : FunEnv (Bridge.Dialect c g)) (V : VEnv (Bridge.Dialect c g)) :
    Except Fault (Direct.Terms r) → Prop
  | .ok es => ∃ t, ExecStmts (Bridge.Dialect c g) f V s b.numeratorBlock V t .normal ∧
      Result b.base.output.out.plan M s t es
  | .error e => e = inverseFault ∧
      ∃ t, ExecStmts (Bridge.Dialect c g) f V s b.numeratorBlock V t .halt ∧
      t = {s with activeWords := t.activeWords, halted := some (.revert, [])}

variable {B : Bindings} {O : Output} {M : Vm.Memory} {t : EvmState}
variable {es : Direct.Terms r} {l : Vm.Plan} {o : Product} {b : Bundle}

theorem vm_result (hd : Vm.Execution.Delivered l B M s t es.toList) :
    Result l M s t es :=
  ⟨hd.main, hd.expected, hd.selectors, hd.absent,
    fun p h => hd.frame p ⟨h.1, Or.inl h.2.1⟩, hd.state⟩

theorem direct_frame (hb : Direct.Bound l o.build)
    (h : Direct.Structured.Changes (Direct.Structured.modified o.build) s t) :
    ∀ p, beforeWrites l p → heap t p = heap s p := by
  intro p hp
  refine h.word p ?_
  rintro q (hint|hw|rfl)
  · left
    unfold beforeWrites mainSlot at hp
    rw [Direct.Layout.internal, hb.selector, hb.state] at hint
    omega
  · left
    unfold beforeWrites mainSlot at hp
    rw [Direct.Structured.writable, hb.state, hb.stack] at hw
    omega
  · rw [hb.result]; exact hp.1

theorem direct_absent (hb : Direct.Bound l o.build) (hv : o.build.layout.Valid o.build.gs)
    (I : Direct.Structured.Inputs) (M : Vm.Memory) (O : Output) (k : Nat)
    (hk : k ∉ l.sortedSimple) (y : Fr r) :
    bucket (some k) (linearizationFold y
      (specialize M (nativeRows I o.build.gs O))).1 = 0 := by
  apply Vm.Execution.missing_bucket
  intro e he
  rcases List.mem_append.mp he with he|he
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
    have ha' := hv.2.2.2.2.2.2 _ ha
    intro hx
    change a.1 = some k at hx
    rw [Direct.Layout.buckets, hb.columns, hx] at ha'
    exact hk (by simpa using ha')
  · obtain ⟨a, _, rfl⟩ := List.mem_map.mp he
    exact nofun

theorem direct_result (hb : Direct.Bound l o.build) (hv : o.build.layout.Valid o.build.gs)
    (hd : Direct.Structured.Delivered o.build s t (M 0 (ySlot l)) es)
    (hs : es.toList = specialize M (nativeRows B.input o.build.gs O)) : Result l M s t es := by
  constructor
  · have hx := hd.buckets none (by simp [Direct.Layout.buckets])
    rw [Direct.Layout.bucket, hb.state] at hx
    exact hx
  · rw [resultSlot, ← hb.result]; exact hd.main
  · intro k hk
    have hx := hd.buckets (some k) (by simp [Direct.Layout.buckets, hb.columns, hk])
    rw [Direct.Layout.bucket, hb.columns, hb.selector] at hx
    exact hx
  · intro k hk
    rw [folded, hs]
    exact direct_absent hb hv _ _ _ k hk _
  · exact direct_frame s hb hd.frame
  · exact hd.frame.state

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}

def Bundle.native (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (M : Vm.Memory) :=
  Direct.native gi.vk (b.reads.input.args M) (b.reads.input.values gi.vk.cs M)

def WeightsOK (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (M : Vm.Memory) : Prop :=
  let I := b.reads.input
  lagrangeTriple gi.vk (I.x.eval M) (I.xn.eval M) = .ok (I.lagrange M)

theorem numerator_correct (h : Protected gi m b) (hl : Live b.base.output.out.plan b.reads M s)
    (hw : WeightsOK gi b M) (addr : U256) (V : VEnv (Bridge.Dialect c g))
    (hr : VEnv.get V "r" = some (word r)) :
    Computes b M s (scope c g gi b.base addr) V (b.native gi M) := by
  cases b with
  | mk a B O gs =>
    cases a with
    | qvm o =>
      have hv := Vm.Execution.guarded h.source
        (show Vm.Execution.check 1024 gi.vk o B O = true from h.evaluated)
        h.resolved h.structured h.covered hl hw addr V hr
      unfold Bundle.native
      cases he : Direct.native gi.vk (B.input.args M) (B.input.values gi.vk.cs M) with
      | error e =>
        rw [he] at hv
        exact hv
      | ok es =>
        rw [he] at hv
        obtain ⟨t, ht, hd⟩ := hv
        exact ⟨t, ht, vm_result s hd⟩
    | direct o fs =>
      have cert : Direct.Certificate gi o := by
        cases h.source.evidence with
        | direct hc _ => exact hc
      obtain ⟨hp, heval⟩ := Bool.and_eq_true _ _ |>.mp h.evaluated
      have setup := direct_setup s cert (of_decide_eq_true hp) hl
      have hg := cert.generated.gates
      obtain ⟨t, u, ht, hm⟩ := Direct.Structured.guarded
        (scope c g gi (.direct o fs) addr) V (fuel := 2048)
        (cs := constTableOf o.result.out.model) (fs := fs)
        heval h.covered h.structured hg hr setup hw
      rw [Direct.Structured.guardedCode_eq] at ht
      have hn := native_result hg h.structured M hw
      unfold Bundle.native
      rw [hn] at hm ⊢
      by_cases hg' : O.good M
      · rw [ite_eq_left hg'] at hm ⊢
        cases hm with
        | success hd =>
          exact ⟨t, ht, direct_result (B := B) (O := O) s cert.generated.plan cert.mode.1 hd
            (by simp)⟩
      · rw [ite_eq_right hg'] at hm ⊢
        cases hm with
        | inverse hx => exact ⟨rfl, t, ht, hx⟩

#assert_axioms vm_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_result [propext, Classical.choice, Quot.sound] native []
#assert_axioms numerator_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
