import Midfall.Compiler.Weights.Frame

/-! Compose the six loop proofs and the actual inversion call. Both
normal paths through the domain guard restore the surrounding locals. -/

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

variable {P : PairingProduct} {env : FunEnv (Dialect (callsOf P) gas)}
    {W : VEnv (Dialect (callsOf P) gas)} {G : Type} {vk : VerifyingKey FrR G}
    {inst : Array FrR}

def sweeps (w : Config) : Body :=
  w.start ++ [w.sweep Config.denomExpr] ++ w.invert ++ [w.sweep Config.weightExpr]

theorem sweep_sequence (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hoff : W.get "lagrange_precompile_failed" = some 0)
    (hb : Batch.HasBatch env) (hf : Fits w) (hd : Domain vk w) (hxn : xn = x ^ vk.n)
    (hx : heap s w.x = frWord x) (hv : HeaderMemory vk w s) :
    ∃ t, Run env W s (sweeps w)
        (secondVars W w x xn vk.domain.omega (numerator xn vk.domain.barycentricWeight) w.stop) t ∧
      Writes s t w.scratch w.limit ∧
      stored t w.d ((nodes vk w).map (slot x xn vk.domain.barycentricWeight)) ∧
      heap t w.stop = frWord (xn-1)⁻¹ := by
  have hstart := start_exec (f := env) hr hf hx hv.omega (hxn.trans (by rw [hd.2.1]))
  obtain ⟨v,he,hw,hs⟩ := first_exec (f := env) (x := x) (xn := xn) vk hr hf
    (s := afterStart w s) hv.first
  have hfit := hf.bounds
  have hp := hf.vk
  have hfw : Writes s v w.scratch w.limit :=
    (start_writes s w _ _).trans (hw.widen (by omega) (by unfold Config.limit; omega))
  have hwgt : heap v w.weight = frWord vk.domain.barycentricWeight :=
    (hfw.word (.inl (by unfold Config.weight; omega))).trans hv.weight
  obtain ⟨u,hi,hwi,hvalues,hinv⟩ := invert_exec hr hon hoff hb hf hd hxn hwgt hs
  have hsync := hfw.trans hwi
  have hfirst : heap u w.first = frWord (vk.domain.omegaInv ^ w.m) :=
    (hsync.word (.inl (by unfold Config.first; omega))).trans hv.first
  obtain ⟨t,he',hw',hs'⟩ := second_exec (f := env) vk hr hf hfirst hvalues
  exact ⟨t,Sequence.append (Sequence.append (Sequence.append hstart (Sequence.cons he)) hi)
    (Sequence.cons he'),
    hsync.trans (hw'.widen (by omega) (by unfold Config.limit; omega)),
    hs',(hw'.word (.inr le_rfl)).trans hinv⟩

def finishCode (w : Config) := w.blind ++ w.evaluateInstance ++ w.save

theorem finish_sequence (f : FunEnv (Dialect c gas)) (hr : V.get "r" = some (word r))
    (hf : Fits w) (hd : Domain vk w)
    (hbf : ∃ bf, vk.cs.blindingFactors = .ok bf ∧ w.m = bf+1)
    (hn : inst.size = w.n) (hi : Instances s w.instanceBase inst.toList)
    (hs : stored s w.d ((nodes vk w).map (slot x xn vk.domain.barycentricWeight)))
    (hinv : heap s w.stop = frWord (xn-1)⁻¹) :
    ∃ tri t,
      Run f (secondVars V w x xn vk.domain.omega (numerator xn vk.domain.barycentricWeight) w.stop)
        s (finishCode w)
        (finalVars V w x xn vk.domain.omega (numerator xn vk.domain.barycentricWeight) tri
          (publicValue vk x xn inst)) t ∧
      Writes s t w.out (w.out+192) ∧ lagrangeTriple vk x xn = .ok tri ∧
      stored t w.out (outputs xn tri (publicValue vk x xn inst)) := by
  obtain ⟨bf,hbf,hm⟩ := hbf
  obtain ⟨tri,v,rest,split⟩ := native_split hf hd hbf hm x xn
  rw [split.values,stored_cons,← List.cons_append,stored_append] at hs
  obtain ⟨hlast,hblind,hpublic⟩ := hs
  have hzero : w.d+32+32*(v::rest).length = w.zero := by
    have := split.length
    rw [Config.zero,List.length_cons]
    omega
  rw [hzero] at hpublic
  have hz : heap s w.zero = frWord tri.l0 := by simpa using hpublic 0 _ split.first
  let k := numerator xn vk.domain.barycentricWeight
  obtain ⟨u,he,hwu⟩ := blind_exec f hr hf split.length hblind x xn vk.domain.omega k
  rw [split.sum] at he
  obtain ⟨j,hj,hwj⟩ := instance_exec f hr hf hn (hi.frame hwu.toFrame)
    vk x xn vk.domain.omega k tri.lBlind (hwu.stored (public_prefix hpublic))
  have ht := hwu.trans hwj
  obtain ⟨t,hend,hw,hout⟩ := save_exec f V hf x xn vk.domain.omega k tri (publicValue vk x xn inst)
    ((ht.heap _).trans hinv) ((ht.heap _).trans hlast) ((ht.heap _).trans hz)
  exact ⟨tri,t,Sequence.append (Sequence.append he hj) hend,
    (ht.writes _ _).trans hw,split.native,hout⟩

theorem body_exec (hr : W.get "r" = some (word r)) (hon : W.get "success" = some 1)
    (hoff : W.get "lagrange_precompile_failed" = some 0)
    (hb : Batch.HasBatch env) (hf : Fits w) (hd : Domain vk w) (hxn : xn = x ^ vk.n)
    (hbf : ∃ bf, vk.cs.blindingFactors = .ok bf ∧ w.m = bf+1)
    (hx : heap s w.x = frWord x) (hv : HeaderMemory vk w s)
    (hn : inst.size = w.n) (hi : Instances s w.instanceBase inst.toList) :
    ∃ t, One env W s (.block w.body) W t ∧ Written w x xn vk inst s t := by
  obtain ⟨u,he,hw,hs,hinv⟩ := sweep_sequence hr hon hoff hb.push hf hd hxn hx hv
  obtain ⟨tri,t,hf',hw',htri,hout⟩ := finish_sequence ([]::env) hr hf hd hbf hn
    (hi.frame hw.toFrame) hs hinv
  refine ⟨t,?_,Changed.combine hw hw',tri,htri,hout⟩
  refine Sequence.scope ?_ (restore_final w x xn vk.domain.omega
    (numerator xn vk.domain.barycentricWeight) tri (publicValue vk x xn inst))
  rw [Config.hoist_empty]
  simpa only [Config.body,sweeps,finishCode,List.append_assoc] using Sequence.append he hf'

#assert_axioms sweep_sequence [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_sequence [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_exec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

