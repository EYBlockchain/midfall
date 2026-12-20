import Midfall.Compiler.VmExecution.Certificate

/-!
Compose the zero-denominator guard and the generated QVM slice. The
outcome is selected by the native evaluator. Its inversion fault becomes
an empty-data revert, while all successful outcomes carry the precise
linearization inputs and the frame relation.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Direct.Structured (Inputs Bindings Output)
open Midfall.CheckedGenerator.Fold (Bucket Row bucket weighted linearizationFold)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV2 Midfall.Generator.Certified

open Direct.Structured (guardBody guardValid guard_pass guard_fail inverseFault)

variable {c : ExternalCalls} {gas : ExternalGas} {s t u : EvmState}
  {funs : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)}
  {l : Plan} {B : Bindings} {O : Output} {m : Memory}

theorem Delivered.rebase {es : List (Row FrR)} (h : Delivered l B m u t es)
    (hu : u = {s with activeWords := u.activeWords}) : Delivered l B m s t es where
  live := h.live
  main := h.main
  expected := h.expected
  selectors := h.selectors
  absent := h.absent
  frame p hp := (h.frame p hp).trans (by rw [hu])
  state := h.state.trans (congrArg (fun a : EvmState =>
    {a with memory := t.memory, activeWords := t.activeWords}) hu)

def Behavior (l : Plan) (B : Bindings) (m : Memory)
    (funs : FunEnv (Dialect c gas)) (V : VEnv (Dialect c gas))
    (s : EvmState) (b : Block) : Except Fault (Direct.Terms r) → Prop
  | .ok es => ∃ t, ExecStmts (Dialect c gas) funs V s b V t .normal ∧
      Delivered l B m s t es.toList
  | .error e => e = inverseFault ∧ ∃ t, ExecStmts (Dialect c gas) funs V s b V t .halt ∧
      t = {s with activeWords := t.activeWords, halted := some (.revert, [])}

theorem Behavior.normal_iff {b : Block} {res : Except Fault (Direct.Terms r)}
    (h : Behavior l B m funs V s b res) (hc : c.Functional) (hg : gas.Functional) :
    (∃ W t, ExecStmts (Dialect c gas) funs V s b W t .normal) ↔ res.isOk = true := by
  cases res with
  | ok es =>
    obtain ⟨t,he,_⟩ := h
    exact ⟨fun _ => rfl, fun _ => ⟨V,t,he⟩⟩
  | error e =>
    obtain ⟨_,_,he,_⟩ := h
    constructor
    · rintro ⟨_,_,run⟩
      have absurd := (ExecStmts.det (dialect_deterministic hc hg) run he).2.2
      contradiction
    · intro impossible
      contradiction

theorem Behavior.unique {b : Block} {res : Except Fault (Direct.Terms r)}
    (h : Behavior l B m funs V s b res) (hc : c.Functional) (hg : gas.Functional)
    {W : VEnv (Dialect c gas)} {o : YulSemantics.Outcome}
    (runYul : ExecStmts (Dialect c gas) funs V s b W t o) :
    W = V ∧ match res with
      | .ok es => o = .normal ∧ Delivered l B m s t es.toList
      | .error e => e = inverseFault ∧ o = .halt ∧
        t = {s with activeWords := t.activeWords, halted := some (.revert, [])} := by
  cases res with
  | ok es =>
    obtain ⟨_,he,hd⟩ := h
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic hc hg) runYul he
    exact ⟨rfl,rfl,hd⟩
  | error e =>
    obtain ⟨err,_,he,hd⟩ := h
    obtain ⟨rfl,rfl,rfl⟩ := ExecStmts.det (dialect_deterministic hc hg) runYul he
    exact ⟨rfl,err,rfl,hd⟩

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {mode : Solidity.Mode} {out : CertOut}

theorem guarded {fuel : Nat} (cert : Solidity.Certified gi mode (.qvm out))
    (ok : check fuel gi.vk out B O = true)
    (hb : Direct.Structured.bindings gi.vk gi.E.delta out.out.plan = some B)
    (hc : Direct.Structured.compile gi.vk B.input = .ok O)
    (gv : guardValid B O = true) (h : Live out.out.plan B m s)
    (tri : lagrangeTriple gi.vk (B.input.x.eval m) (B.input.xn.eval m) =
      .ok (B.input.lagrange m))
    (addr : U256) (V : VEnv (Dialect c gas)) (mod : VEnv.get V "r" = some modulus) :
    Behavior out.out.plan B m (Solidity.scope c gas gi (.qvm out) addr) V s
      (guardBody O ++ program out) (Direct.native gi.vk (B.input.args m) (B.input.values gi.vk.cs m)) := by
  let f := Solidity.scope c gas gi (.qvm out) addr
  by_cases good : O.good m
  · obtain ⟨u,he,hu⟩ := guard_pass f V h.reads gv good
    have live : Live out.out.plan B m u := h.restrict (by rw [hu])
    obtain ⟨es,t,hn,exec,delivered⟩ := correct cert ok hb hc live tri good addr V mod
    rw [hn]
    exact ⟨t, Sequence.append he exec, delivered.rebase hu⟩
  · obtain ⟨_,_,_,_,_,v⟩ := check_iff.mp ⟨validated cert,ok⟩
    obtain ⟨t,he,ht⟩ := guard_fail f V h.reads gv good
    rw [v.native hc tri, ite_eq_right good]
    exact ⟨rfl,t,Sequence.stop he (by decide) _,ht⟩

#assert_axioms Behavior.normal_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Behavior.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
