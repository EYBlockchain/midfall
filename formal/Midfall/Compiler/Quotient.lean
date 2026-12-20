import Midfall.Compiler.Numerator
import Midfall.Compiler.Commitment
import Midfall.Compiler.LinearNative
import Midfall.Compiler.Dispatch

/-! The shared quotient interface includes the scalar, coefficients, limb
powers, labels, and rejection on a source inversion error. A protected
address may be on either side of the scalar result. -/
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

open Vm.Execution (ySlot resultSlot mainSlot selectorSlot nativeRows specialize native_result)
open Direct.Structured (folded inverseFault)
open Midfall.CheckedGenerator.Fold (linearQuery)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {art : Artifact} {v : Verifier} {m : Mode}
variable {b : Bundle} {M : Vm.Memory} {es : Direct.Terms r} {t : EvmState}
  {alg : Halo2.Verifier.AlgebraRead FrR G₁}

abbrev LinearRead (G : Type) := Halo2.Verifier.AlgebraRead FrR G

def Bundle.query (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (alg : LinearRead G₁)
    (y : FrR) (es : Direct.Terms r) :=
  linearQuery gi.vk.fixedCommitments alg.quotientLimbComs alg.x y alg.xn
    alg.splittingFactor es.toList (Fold.active (es.toList.map Prod.fst) b.base.output.out.plan.sortedSimple)

theorem Protected.query (h : Protected gi m b) (hw : WeightsOK gi b M)
    (he : b.native gi M = .ok es) (alg : LinearRead G₁) (y : FrR) :
    computeLinearizationCommitment es gi.vk alg.x y alg.xn alg.splittingFactor
      alg.quotientLimbComs = .ok (b.query gi alg y es) := by
  unfold Bundle.native at he
  rw [native_result h.gates h.structured M hw] at he
  apply Fold.query_correct
  split at he
  · cases he
    rw [List.toList_toArray]
    simpa only [specialize, List.map_map, Function.comp_def] using h.suitable.1
  · cases he

def outsideLinear (o : CertOut) (p : Nat) : Prop :=
  p + 32 ≤ Source.quotientSlot o ∨ Source.quotientSlot o + 64 ≤ p

def Preserved (o : CertOut) (p : Nat) : Prop :=
  beforeWrites o.out.plan p ∧ outsideLinear o p

instance (o : CertOut) (p : Nat) : Decidable (Preserved o p) := by
  unfold Preserved beforeWrites outsideLinear
  infer_instance

def Slots (o : CertOut) : Prop :=
  let l := o.out.plan
  Preserved o (Source.xSlot o) ∧ outsideLinear o (resultSlot l) ∧
  outsideLinear o (mainSlot l) ∧
  ∀ k ∈ l.sortedSimple, outsideLinear o (selectorSlot l k)

instance (o : CertOut) : Decidable (Slots o) := by
  unfold Slots outsideLinear
  dsimp only
  infer_instance

structure Quotient (o : CertOut) (s t : EvmState) (alg : LinearRead G₁)
    (y : FrR) (es : Direct.Terms r) : Prop where
  scalar : heap t (resultSlot o.out.plan) = frWord (-folded es y none)
  accumulator : heap t (mainSlot o.out.plan) = frWord (folded es y none)
  coefficient : ∀ k ∈ o.out.plan.sortedSimple,
    heap t (selectorSlot o.out.plan k) = frWord (folded es y (some k))
  split : heap t (Source.quotientSlot o) = frWord alg.splittingFactor
  factor : heap t (Source.quotientSlot o + 32) = frWord (1 - alg.xn)
  frame : ∀ p, Preserved o p → heap t p = heap s p
  state : t = {s with memory := t.memory, activeWords := t.activeWords}

omit [Group G₁] [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)] in
theorem combine {a : Artifact} {u : EvmState}
    (h : Result a.output.out.plan M s t es)
    (hl : Delivered a t u alg) (hs : Slots a.output) :
    Quotient a.output s u alg (M 0 (ySlot a.output.out.plan)) es := by
  obtain ⟨_, hd, hm, hk⟩ := hs
  obtain ⟨hsp, hfac, hf, hu⟩ := hl
  refine ⟨(hf _ hd).trans h.expected, (hf _ hm).trans h.main,
    fun k hmem => (hf _ (hk k hmem)).trans (h.selectors _ hmem), hsp, hfac,
    fun p hp => (hf p hp.2).trans (h.frame p hp.1), ?_⟩
  calc
    u = _ := hu
    _ = _ := congrArg (fun x => {x with memory := u.memory, activeWords := u.activeWords}) h.state

def Bundle.quotientBlock (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) :=
  b.numeratorBlock ++ linearPart gi b.base

theorem revert_no (s₀ : EvmState) {bytes : List UInt8} (h : s.halted = some (.revert, bytes)) :
    No s₀ ⟨committedState s₀ s, .halt⟩ := by
  refine ⟨rfl, ⟨.revert, bytes, ?_, rfl⟩, ?_⟩ <;>
    simp [committedState, h, Obs.worldUnchanged, Bridge.WorldEq, HaltKind.commits]

variable {addr : U256} {V : VEnv (Bridge.Dialect c g)}

def QuotientDone (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (M : Vm.Memory) (s : EvmState)
    (f : FunEnv (Bridge.Dialect c g)) (V : VEnv (Bridge.Dialect c g)) (alg : LinearRead G₁) :
    Except Fault (Direct.Terms r) → Prop
  | .ok es =>
    let y := M 0 (ySlot b.base.output.out.plan)
    computeLinearizationCommitment es gi.vk alg.x y alg.xn alg.splittingFactor
      alg.quotientLimbComs = .ok (b.query gi alg y es) ∧
    ∃ t, ExecStmts (Bridge.Dialect c g) f V s (b.quotientBlock gi) V t .normal ∧
      Quotient b.base.output s t alg y es
  | .error e => e = inverseFault ∧
    ∃ t, ExecStmts (Bridge.Dialect c g) f V s (b.quotientBlock gi) V t .halt ∧
      t.halted = some (.revert, [])

theorem quotient_correct (h : Protected gi m b) (hs : Slots b.base.output)
    (hl : Vm.Execution.Live b.base.output.out.plan b.reads M s)
    (hw : WeightsOK gi b M) (addr : U256) (V : VEnv (Bridge.Dialect c g))
    (hr : V.get "r" = some (word r)) (ha : FromRead gi alg)
    (hx : heap s (Source.xSlot b.base.output) = frWord alg.x) :
    QuotientDone gi b M s (scope c g gi b.base addr) V alg (b.native gi M) := by
  have hn := numerator_correct s h hl hw addr V hr
  cases he : b.native gi M with
  | error e =>
    rw [he] at hn
    obtain ⟨hf, u, hu, hu'⟩ := hn
    refine ⟨hf, u, Sequence.stop hu (by decide) _, ?_⟩
    rw [hu']
  | ok es =>
    rw [he] at hn
    obtain ⟨u, hu, hu'⟩ := hn
    obtain ⟨_, t, _, _, ht, hd⟩ := linear_correct h.source addr ha (scope c g gi b.base addr)
      V u hr ((hu'.frame _ hs.1.1).trans hx)
    exact ⟨h.query hw he _ _, t, Sequence.append hu ht, combine s hu' hd hs⟩

theorem quotient_cut (h : Protected gi m b) (hs : Slots b.base.output)
    (hl : Vm.Execution.Live b.base.output.out.plan b.reads M s)
    (hw : WeightsOK gi b M) (addr : U256) (V : VEnv (Bridge.Dialect c g))
    (hr : V.get "r" = some (word r)) (ha : FromRead gi alg)
    (hx : heap s (Source.xSlot b.base.output) = frWord alg.x)
    (hc : c.Functional) (hg : g.Functional) (s₀ : EvmState) (q : Body) :
    let f := scope c g gi b.base addr
    let y := M 0 (ySlot b.base.output.out.plan)
    match b.native gi M with
    | .error e => e = inverseFault ∧ ∃ o, No s₀ o ∧ ∀ obs,
        At f s₀ V s (b.quotientBlock gi ++ q) obs ↔ obs = o
    | .ok es => computeLinearizationCommitment es gi.vk alg.x y alg.xn alg.splittingFactor
        alg.quotientLimbComs = .ok (b.query gi alg y es) ∧
      ∃ t, Quotient b.base.output s t alg y es ∧ ∀ obs,
        At f s₀ V s (b.quotientBlock gi ++ q) obs ↔ At f s₀ V t q obs := by
  have hn := quotient_correct s h hs hl hw addr V hr ha hx
  cases he : b.native gi M with
  | error e =>
    rw [he] at hn
    obtain ⟨hf, t, ht, hh⟩ := hn
    exact ⟨hf, _, revert_no t s₀ hh, fun obs => At.done s hc hg ht⟩
  | ok es =>
    rw [he] at hn
    obtain ⟨hq, t, ht, hd⟩ := hn
    exact ⟨hq, t, hd, fun obs => At.step s hc hg ht⟩

#assert_axioms Protected.query [propext, Classical.choice, Quot.sound] native []
#assert_axioms revert_no [propext, Classical.choice, Quot.sound] native []
#assert_axioms quotient_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms quotient_cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
