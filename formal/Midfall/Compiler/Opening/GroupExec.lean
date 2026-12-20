import Midfall.Compiler.Opening.Inverse
import Midfall.Compiler.Opening.Records

/-!
Progress and exact output for the guarded point calls. The prior value of
`success` survives both assignments because the EIP-2537 output is a
canonical 128-byte string and the honest oracle returns it in full.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


open Midfall.LoweringV3.PcsRows (venv_set_eq_self)
open Direct (word num number_eval)

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {s t : EvmState} {ctx : Context}
  {product : PairingProduct} {gas : ExternalGas}
  {V : VEnv (Dialect (callsOf product) gas)}
  {funs : FunEnv (Dialect (callsOf product) gas)} {σ τ : Machine} {ρ : Result}


variable {d : Call} {h : Heap} {qs : Point}

theorem call_builtin (product : PairingProduct) (gas : ExternalGas)
    (c : Curve ι.codec) (hr : Ready ι s t h)
    (hi : d.input < 2^256) (hn : d.len < 2^256) (ho : d.output < 2^256)
    (hc : callPoints h d = some qs) :
    (Dialect (callsOf product) gas).Builtin .staticcall
      [word d.gasN,word d.address,word d.input,word d.len,word d.output,word 128] t
      (.ok [1] (returned t d.input d.len d.output 128 (ι.codec.toEip (sumPoint ι qs)))) := by
  unfold callPoints at hc
  split at hc
  · rename_i he
    obtain ⟨xs,hx,hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨ys,hy,hc⟩ := Option.bind_eq_some_iff.mp hc
    cases hc
    have ha := add_record c hr hx hy
    rw [← he.2] at ha
    rw [he.1]
    exact staticcall_nat (picks_add product) d.gasN hi hn ho (by decide) ha.1 ha.2
  split at hc
  · rename_i he
    have hm := msm_records_full c hr he.2.1 he.2.2 hc
    rw [he.1]
    exact staticcall_nat (picks_msm product) d.gasN hi hn ho (by decide) hm.1 hm.2
  contradiction

theorem success_outer {xs : Locals} (m : Memory) (hv : VEnv.get V "success" = some 1)
    (hmiss : get "success" xs = none) :
    VEnv.get (D := Dialect (callsOf product) gas) (bindings m V xs) "success" = some 1 := by
  induction xs with
  | nil => exact hv
  | cons z xs ih =>
    obtain ⟨a,v⟩ := z
    rw [Vm.Execution.get] at hmiss
    split at hmiss
    · contradiction
    · rename_i h
      simp [bindings,VEnv.get,h] at ih ⊢
      exact ih hmiss

theorem success_assign {u : EvmState} {e : Expr}
    (hv : VEnv.get V "success" = some 1)
    (he : EvalExpr (Dialect (callsOf product) gas) funs V t e (.vals [1] u)) :
    ExecStmt (Dialect (callsOf product) gas) funs V t (.assign ["success"] e) V u .normal := by
  have hs := Step.assignVal (vars := ["success"]) he rfl
  have hh : VEnv.setMany V ["success"] [1] = V := venv_set_eq_self hv
  rw [hh] at hs
  exact hs

theorem success_and {k : Nat} (hv : VEnv.get V "success" = some 1)
    (hk : t.returndata.length = k) :
    EvalExpr (Dialect (callsOf product) gas) funs V t
      (.builtin .and [.var "success", .builtin .eq [.builtin .returndatasize [],num k]])
      (.vals [1] t) :=
  Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (returndata_eq hk))
    (Step.var hv)) (LoweringV2.pfxOkAnd 1 1)

theorem success_block {u : EvmState} (hv : VEnv.get V "success" = some 1)
    (he : (Dialect (callsOf product) gas).Builtin .staticcall
      [word d.gasN,word d.address,word d.input,word d.len,word d.output,word 128] t (.ok [1] u))
    (hk : u.returndata.length = 128) :
    ExecStmt (Dialect (callsOf product) gas) funs V t (.cond (.var "success") d.body)
      V u .normal := by
  refine Step.ifTrue (Step.var hv) (by change (1 : U256) ≠ 0; decide)
    (Sequence.scope (W := V) ?_ (by simp [YulSemantics.restore]))
  exact Step.seqCons (success_assign hv (Step.builtinOk
    (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
      (Step.argsCons Step.argsNil (number_eval _ _ _ _)) (number_eval _ _ _ _))
      (number_eval _ _ _ _)) (number_eval _ _ _ _)) (number_eval _ _ _ _))
      (number_eval _ _ _ _)) he))
    (Step.seqCons (success_assign hv (success_and hv hk)) Step.seqNil)

theorem call_sound {e : Expr} {b : Block}
    (c : Curve ι.codec) (hv : VEnv.get V "success" = some 1)
    (hr : Ready ι s t σ.heap) (he : call σ e b = some τ) :
    Executed ι s t funs V σ (plain τ) (.stmt (.cond e b)) := by
  obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨rfl,rfl⟩ := readCall_sound hd
  split at rest
  · rename_i hyp
    obtain ⟨hmiss,hi,hn,ho⟩ := hyp
    obtain ⟨qs,hq,hend⟩ := Option.bind_eq_some_iff.mp rest
    cases hend
    have hcall := call_builtin product gas c hr hi hn ho hq
    let out := ι.codec.toEip (sumPoint ι qs)
    have hk : out.size = 128 := c.width _
    have hs : (returned t d.input d.len d.output 128 out).returndata.length = 128 := by
      rw [returned_buffer,Array.length_toList,ByteArray.size_data,hk]
    exact plain_run (success_block (success_outer ι.scalar hv hmiss) hcall hs)
      (hr.insert (returned_frame ..) (.point qs)
        (returned_outside _ _ _ _ _ _) (returned_bytes _ _ _ _ out hk))
  contradiction

#assert_axioms call_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
