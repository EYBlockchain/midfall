import Midfall.Compiler.Weights.Sweeps
import Midfall.Compiler.Weights.Batch

/-! Semantics of the checked compiler's zero-safe branch. If x^n=1,
the committed zero at the final word already equals its native inverse.
Otherwise every input to the actual batch helper is proved nonzero. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun restore)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst (yop yvar ylit yexpr ylet yset ysetN yif yfor ycall)
open Direct (word num heap number_eval)
open Opening (store Frame)
open Source (Body)

variable {c : ExternalCalls} {gas : ExternalGas} {f : FunEnv (Dialect c gas)}
    {V : VEnv (Dialect c gas)} {s : EvmState} {w : Config} {p q i : Nat}
    {x xn omega base weight common value : FrR}

open Midfall.LoweringV3.QuotientRows (venv_set_eq_self)
open Midfall.LoweringV3.LagrangeRows (frWord_one)

theorem zero_word : frWord (0 : FrR) = (0 : U256) := by
  rw [frWord, ZMod.val_zero]
  rfl

theorem one_eval : Eval f V s (ylit 1) (frWord (1 : FrR)) s := by
  rw [frWord_one]
  exact number_eval _ _ _ 1

private theorem assigned {args : List Expr} {t : EvmState}
    (hon : V.get "success" = some 1) (hoff : V.get "lagrange_precompile_failed" = some 0)
    (h : EvalExpr (Dialect c gas) ([]::f) V s (ycall "batch_invert" args) (.vals [1,0] t)) :
    One f V s (.block [ysetN ["success","lagrange_precompile_failed"] (ycall "batch_invert" args)]) V t := by
  have hstep : One ([]::f) V s (ysetN ["success","lagrange_precompile_failed"] (ycall "batch_invert" args))
      ((V.set "success" 1).set "lagrange_precompile_failed" 0) t := Step.assignVal h rfl
  rw [venv_set_eq_self hon, venv_set_eq_self hoff] at hstep
  exact Sequence.scope (Sequence.cons hstep) (restore_keep rfl)

variable {G : Type} {vk : VerifyingKey FrR G} {P : PairingProduct}
    {env : FunEnv (Dialect (callsOf P) gas)} {W : VEnv (Dialect (callsOf P) gas)}

private theorem arguments (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1) :
    EvalArgs (Dialect (callsOf P) gas) ([]::env) (testVars W w x xn omega w.stop) s w.batchArgs
      (.vals [1,word w.d,word w.limit,word w.scratch,word r] s) :=
  Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
    (Step.var hr)) (number_eval _ _ _ w.scratch))
      (add (p := w.stop) (Step.var rfl) (number_eval _ _ _ 32))) (number_eval _ _ _ w.d)) (Step.var hon)

theorem conditional (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hoff : W.get "lagrange_precompile_failed" = some 0)
    (hb : Batch.HasBatch env) (hf : Fits w) (hd : Domain vk w) (hxn : xn = x ^ vk.n)
    (hs : stored s w.d (((nodes vk w).map (x-·)) ++ [xn-1])) :
    ∃ t, One env (testVars W w x xn vk.domain.omega w.stop) s w.conditional
        (testVars W w x xn vk.domain.omega w.stop) t ∧
      Writes s t w.scratch w.limit ∧
      stored t w.d (((nodes vk w).map (prepared x xn)) ++ [(xn-1)⁻¹]) := by
  by_cases h : xn-1 = 0
  · have he : frWord (xn-1) = (0 : U256) := by rw [h,zero_word]
    refine ⟨s,Step.ifFalse (Step.var (v := frWord (xn-1)) rfl) he,Writes.refl ..,?_⟩
    unfold prepared
    simpa [h] using hs
  · have hlen : ((nodes vk w).map (x-·)).length = w.count := by simp
    have hne : (nodes vk w).map (x-·) ≠ [] := by
      have := hf.count_pos
      exact fun he => by rw [he,List.length_nil] at hlen; omega
    have ha := arguments (env := env) (x := x) (xn := xn) (omega := vk.domain.omega)
      (s := s) (w := w) hr hon
    obtain ⟨t,hcall,hw,hout⟩ := Batch.call hb.push ha hne (by rw [hlen]; rfl) hf.floor
      (by rw [hlen]; exact hf.space) hf.capacity hs (nonzero_denoms hd hxn h) h
    refine ⟨t,Step.ifTrue (Step.var (v := frWord (xn-1)) rfl) (Opening.frWord_ne_zero h)
      (assigned hon hoff hcall),hw,?_⟩
    unfold prepared
    simpa [h,Function.comp_def] using hout

theorem invert_exec (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hoff : W.get "lagrange_precompile_failed" = some 0)
    (hb : Batch.HasBatch env) (hf : Fits w) (hd : Domain vk w) (hxn : xn = x ^ vk.n)
    (hweight : heap s w.weight = frWord vk.domain.barycentricWeight)
    (hs : stored s w.d ((nodes vk w).map (x-·))) :
    ∃ t, Run env (firstVars W w x xn vk.domain.omega w.stop) s w.invert
        (secondVars W w x xn vk.domain.omega (numerator xn vk.domain.barycentricWeight) w.d) t ∧
      Writes s t w.scratch w.limit ∧ stored t w.d ((nodes vk w).map (prepared x xn)) ∧
      heap t w.stop = frWord (xn-1)⁻¹ := by
  let u := store s w.stop (frWord (xn-1))
  have hu : Writes s u w.stop w.limit := Writes.put ..
  have hlen : ((nodes vk w).map (x-·)).length = w.count := by simp
  have hstored : stored u w.d (((nodes vk w).map (x-·)) ++ [xn-1]) := by
    rw [stored_snoc, hlen]
    exact ⟨hu.preserve (.inl (by rw [hlen]; exact le_rfl)) hs, Writes.cell _⟩
  obtain ⟨t,hif,hw,hout⟩ := conditional hr hon hoff hb hf hd hxn hstored
  have hfit := hf.bounds
  have hframe := (hu.widen (a := w.scratch) (by omega) le_rfl).trans hw
  have hread : heap t w.weight = frWord vk.domain.barycentricWeight :=
    (hframe.word (.inl (by unfold Config.weight; have := hf.vk; omega))).trans hweight
  rw [stored_snoc, List.length_map, nodes_length] at hout
  refine ⟨touchMemory t w.weight 32,?_,hframe.trans (Writes.touch _ _ _ _),hout⟩
  unfold Config.invert
  refine Step.seqCons (declare _ (minus (x := xn) hr (Step.var rfl) one_eval)) ?_
  refine Step.seqCons (put (Step.var rfl) hfit.2.2.2 (Step.var (v := frWord (xn-1)) rfl)) ?_
  refine Step.seqCons hif ?_
  refine Step.seqCons (assign _ (number_eval _ _ _ w.d)) ?_
  refine Step.seqCons (declare _ (times (x := xn-1) hr (Step.var rfl)
    (deref (number_eval _ _ _ _) hf.read_bounds.2.2.2.1 hread))) ?_
  exact Step.seqNil

#assert_axioms conditional [propext, Classical.choice, Quot.sound] native []
#assert_axioms invert_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

