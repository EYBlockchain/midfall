import Midfall.Compiler.Batch.Mix

/-! Composition through both arguments of the pairing, with frame preservation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}

variable {V : VEnv (Dialect (callsOf product) gas)}
  {f : FunEnv (Dialect (callsOf product) gas)}
variable [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {src dst : Nat} {x y : G} {l : Layout}

theorem outside256 (h : Safe l q n) : Apart q n l.ptr 256 := by
  have hh := h.2
  unfold Apart at *
  omega

structure Update (codec : G1Codec G) (l : Layout) (s t : EvmState) (dst : Nat) (v : G) : Prop
    extends Frame s t where
  written : bytesAt t dst 128 = codec.toEip v
  saved : ∀ {q n}, Safe l q n → Apart q n dst 128 → bytesAt t q n = bytesAt s q n

theorem step (hc : Curve codec) (hb : V.get "batch_ptr" = some (word l.ptr))
    (hv : V.get "success" = some 1) (ha : V.get alphaName = some (frWord a))
    (h : Fits l) (hs : Safe l src 128) (hd : Safe l dst 128)
    (hx : bytesAt s src 128 = codec.toEip x) (hy : bytesAt s dst 128 = codec.toEip y) :
    ∃ t, ExecStmts (Dialect (callsOf product) gas) f V s (mix src dst) V t .normal ∧
      Update codec l s t dst (y * gsmul a x) := by
  have hp := h.1
  have hss := hs.1
  obtain ⟨hd,sep⟩ := hd
  unfold Apart at sep
  exact ⟨_,run_mix hc hb hv ha (by omega) (by omega) (by omega) (by unfold Apart; omega) hx hy,
    mix_frame ..,returned_bytes _ _ _ _ _ (hc.width _),
    fun {_ _} he hsep => mix_other _ _ _ _ _ _ _ _ (outside256 he) hsep⟩

structure Complete (codec : G1Codec G) (l : Layout) (s t : EvmState) (x y : G) : Prop
    extends Frame s t where
  lhs : bytesAt t l.result.lhs 128 = codec.toEip x
  rhs : bytesAt t l.result.rhs 128 = codec.toEip y
  g2 : bytesAt t l.result.base 256 = bytesAt s l.result.base 256
  neg : bytesAt t l.result.neg 256 = bytesAt s l.result.neg 256

variable {left right : G} {digest : Word256}

set_option maxHeartbeats 1500000 in
theorem execute (hc : Curve codec) (h : Fits l)
    (b : Live codec l s digest x y left right) (hh : useHash s)
    (hr : V.get "r" = some (word r)) (hs : V.get "success" = some 1) :
    let α := alphaOf (p := r) keccak256 digest codec x y left right
    ∃ t, ExecStmt (Dialect (callsOf product) gas) f V s (.block (block l)) V t .normal ∧
      Complete codec l s t (x * gsmul α left) (y * gsmul α right) := by
  let α := alphaOf (p := r) keccak256 digest codec x y left right
  let W := sampled α (based l V)
  let D := Dialect (callsOf product) gas
  let g := hoist D (block l) :: f
  have base : VEnv.get (D := D) W "batch_ptr" = some (word l.ptr) := rfl
  have on : VEnv.get (D := D) W "success" = some 1 := hs
  have va : VEnv.get (D := D) W alphaName = some (frWord α) := rfl
  let w := touched l s digest
  have frame : Frame s w := ⟨WorldEq.refl s,rfl,rfl⟩
  have saved : ∀ {q n}, Safe l q n → bytesAt w q n = bytesAt s q n := by
    intro q n he
    change bytesAt (message l s digest) _ _ = _
    exact safe_read he (by decide) (message_out l s digest)
  have hh' := h
  obtain ⟨_,_,hl,hr',hx,hy,hg,hn,hsep,hab,hg₁,hg₂,hn₁,hn₂⟩ := hh'
  obtain ⟨u,hu,du⟩ := step (f := g) hc base on va h hy hr'
    ((saved hy).trans b.accRhs) ((saved hr').trans b.rhs)
  obtain ⟨t,ht,dt⟩ := step (f := g) hc base on va h hx hl
    ((du.saved hx hab).trans ((saved hx).trans b.accLhs))
    ((du.saved hl hsep).trans ((saved hl).trans b.lhs))
  refine ⟨t,Sequence.scope (W := W) ?_ ?_,⟨frame.trans (du.toFrame.trans dt.toFrame),
    dt.written, (dt.saved hr' (Or.symm hsep)).trans du.written,
    (dt.saved hg hg₂).trans ((du.saved hg hg₁).trans (saved hg)),
    (dt.saved hn hn₂).trans ((du.saved hn hn₁).trans (saved hn))⟩⟩
  · exact Sequence.append (run_pack h b)
      (Sequence.append (run_challenge h b hh hr) (Sequence.append hu ht))
  · simp [W,sampled,based,YulSemantics.restore, Nat.add_assoc]


#assert_axioms step [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
