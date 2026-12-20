import Midfall.Compiler.Decider.Assemble
import Midfall.Compiler.Middle.Ready

/-! Inline arithmetic for accumulator-aware QVM and Direct. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable [DecidableEq G₂]
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}

/-- The only possible non-local helper call from QVM arithmetic. It is
discharged by checking the actual closed program's hoisted declarations. -/
def Power (a : Artifact) (f : FunEnv (Dialect c gas)) : Prop :=
  match a with
  | .qvm out => Vm.Execution.Pow.Available (Vm.Execution.usePow out) f
  | .direct _ _ => True

section Virtual
open Vm.Execution (program usePow simulate modulus run_sound deliver)

variable {B : Bindings} {O : Output} {gs : List (Direct.Identity (Fr r))}

/- Validate the actual machine code against all native rows. This proof
does not impose the older, smaller opcode alphabet of Vm.validate. -/
omit [DecidableEq G₂] in
theorem qvm (ok : Vm.Execution.check fuel gi.vk out B O = true)
    (hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some gs)
    (hc : Direct.Structured.compile gi.vk B.input = .ok O)
    (gv : guardValid B O = true) (h : Live out.out.plan B M s)
    (tri : lagrangeTriple gi.vk (B.input.x.eval M) (B.input.xn.eval M) =
      .ok (B.input.lagrange M))
    (pow : Vm.Execution.Pow.Available (usePow out) f) (hr : V.get "r" = some modulus) :
    Vm.Execution.Behavior out.out.plan B M f V s (guardBody O ++ program out)
      (Direct.native gi.vk (B.input.args M) (B.input.values gi.vk.cs M)) := by
  rw [native_result hg hc M tri]
  by_cases good : O.good M
  · rw [ite_eq_left good]
    obtain ⟨u,he,hu⟩ := guard_pass f V h.reads gv good
    have live : Live out.out.plan B M u := h.restrict (by rw [hu])
    unfold Vm.Execution.check at ok
    dsimp only at ok
    rw [hg] at ok
    split at ok
    · rename_i q gs' hq hgs
      cases Option.some.inj hgs
      split at ok
      · rename_i ws sim
        simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
        obtain ⟨⟨⟨⟨_,_⟩,safe⟩,covered⟩,results⟩ := ok
        obtain ⟨t,ht,eff⟩ := run_sound sim f V M u hr (live.ready q) pow
        refine ⟨t,Sequence.append he ht,?_⟩
        rw [List.toList_toArray]
        exact (deliver live safe covered results eff).rebase hu
      · contradiction
    · contradiction
  · rw [ite_eq_right good]
    obtain ⟨t,he,ht⟩ := guard_fail f V h.reads gv good
    exact ⟨rfl,t,Sequence.stop he (by decide) _,ht⟩

end Virtual

theorem compute (h : Plan gi m b)
    (ok : Solidity.verifiedArithmetic gi b.reads b.pieces b.base = true)
    (hl : Live b.base.output.out.plan b.reads M s)
    (hw : Solidity.WeightsOK gi b M) (pow : Power b.base f) (hr : V.get "r" = some (word r)) :
    Solidity.Computes b M s f V (b.native gi M) := by
  cases b with
  | mk a B O gs =>
    cases a with
    | qvm o =>
      have hv := qvm (gi := gi) (out := o) (fuel := 1024) (B := B) (O := O)
        ok h.gates h.structured h.covered hl hw pow hr
      unfold Bundle.native
      cases he : Direct.native gi.vk (B.input.args M) (B.input.values gi.vk.cs M) with
      | error e => rw [he] at hv; exact hv
      | ok es =>
        rw [he] at hv
        obtain ⟨t, ht, hd⟩ := hv
        exact ⟨t, ht, Solidity.vm_result s hd⟩
    | direct o fs =>
      obtain ⟨hg,hv⟩ : Direct.Generated gi o ∧ Direct.Specific o := by
        cases h.lowered with
        | direct h _ hv => exact ⟨h,hv⟩
      obtain ⟨hp, heval⟩ := Bool.and_eq_true_iff.mp ok
      have setup : Setup o.build B M (M 0 (ySlot o.result.out.plan)) s :=
        ⟨hl.reads,by rw [hg.plan.challenge]; exact hl.y,
          Solidity.table_constants s hv (of_decide_eq_true hp) hl⟩
      obtain ⟨t, u, ht, hm⟩ := Direct.Structured.guarded f V (fuel := 2048)
        (cs := constTableOf o.result.out.model) (fs := fs)
        heval h.covered h.structured hg.gates hr setup hw
      rw [Direct.Structured.guardedCode_eq] at ht
      have hn := native_result hg.gates h.structured M hw
      unfold Bundle.native
      rw [hn] at hm ⊢
      by_cases good : O.good M
      · rw [ite_eq_left good] at hm ⊢
        cases hm with
        | success hd =>
          exact ⟨t,ht,Solidity.direct_result (B := B) (O := O) s hg.plan hv.1 hd (by simp)⟩
      · rw [ite_eq_right good] at hm ⊢
        cases hm with
        | inverse hx => exact ⟨rfl,t,ht,hx⟩

#assert_axioms qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms compute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
