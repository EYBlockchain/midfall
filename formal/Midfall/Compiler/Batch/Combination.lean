import Midfall.Compiler.Batch.Step

/-! Match both concrete outputs to the native batched dual MSM. -/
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

open Midfall.LoweringW
open Solidity (At Exact)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {R : Render r G₁ G₂ Gₜ} {s₀ : EvmState}
  {d : DualMSM (Fr r) G₁ G₂ Gₜ} {acc : KzgAcc (Fr r) G₁ G₂ Gₜ}
  {iw : Array Word256}

/-- The two additions made by the native batched check. -/
def join (d : DualMSM (Fr r) G₁ G₂ Gₜ) (acc : KzgAcc (Fr r) G₁ G₂ Gₜ)
    (a : Fr r) : DualMSM (Fr r) G₁ G₂ Gₜ :=
  DualMSM.new (d.left.addMsm ((Halo2.MSMKZG.fromBase (acc.lhs.eval #[])).scale a))
    (d.right.addMsm ((Halo2.MSMKZG.fromBase (acc.rhs.eval #[])).scale a))

abbrev Aligned (d : DualMSM (Fr r) G₁ G₂ Gₜ) : Prop :=
  d.left.scalars.size = d.left.bases.size ∧ d.right.scalars.size = d.right.bases.size

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)] P in
theorem evaluated (h : Aligned d) :
    (join d acc a).left.eval = d.left.eval * gsmul a (acc.fullyCollapse #[]).1 ∧
    (join d acc a).right.eval = d.right.eval * gsmul a (acc.fullyCollapse #[]).2 := by
  unfold join DualMSM.new KzgAcc.fullyCollapse
  dsimp only
  constructor
  · rw [Lowering.MSMKZG.eval_addMsm (hm := h.1) (hn := Lowering.MSMKZG.wf_scale_fromBase _ _),
        Lowering.MSMKZG.eval_scale,Lowering.MSMKZG.eval_fromBase]
  · rw [Lowering.MSMKZG.eval_addMsm (hm := h.2) (hn := Lowering.MSMKZG.wf_scale_fromBase _ _),
        Lowering.MSMKZG.eval_scale,Lowering.MSMKZG.eval_fromBase]

def scalar (R : Render r G₁ G₂ Gₜ) (d : DualMSM (Fr r) G₁ G₂ Gₜ)
    (acc : KzgAcc (Fr r) G₁ G₂ Gₜ) : Fr r :=
  alphaOf keccak256 (vkDigestWordOf R) R.E.g1 d.left.eval d.right.eval
    (acc.fullyCollapse #[]).1 (acc.fullyCollapse #[]).2

def Carries (R : Render r G₁ G₂ Gₜ) (t : EvmState) (acc : KzgAcc (Fr r) G₁ G₂ Gₜ) : Prop :=
  loadWord t.memory (layout R.plan).digest = vkDigestWordOf R ∧
  bytesAt t (layout R.plan).left 128 = R.E.g1.toEip (acc.fullyCollapse #[]).1 ∧
  bytesAt t (layout R.plan).right 128 = R.E.g1.toEip (acc.fullyCollapse #[]).2

def Read (R : Render r G₁ G₂ Gₜ) (iw : Array Word256)
    (acc : KzgAcc (Fr r) G₁ G₂ Gₜ) : Prop :=
  ∃ enc, R.cfg.accumulator = some enc ∧
    decodeAcc (p := r) (G₂ := G₂) (Gₜ := Gₜ) (toExec enc) R.E.g1 #[] iw = some acc

theorem Read.check (h : Read R iw acc) :
    accFinalCheck R keccak256 iw d = (join d acc (scalar R d acc)).check R.params := by
  obtain ⟨enc,he,ha⟩ := h
  rw [accFinalCheck,he]
  simp only [accTable,ha]
  rfl

theorem paired (ha : Aligned d) (h : Carries R t acc)
    (hp : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s t)
    (fit : Fits (layout R.plan))
    (hc : Curve R.E.g1) (hh : useHash t)
    (hr : V.get "r" = some (word r)) (hs : V.get "success" = some 1) :
    let d' := join d acc (scalar R d acc)
    ∃ u, ExecStmt (Dialect (callsOf product) gas) f V t (.block (block (layout R.plan))) V u .normal ∧
      Opening.Paired R.E.g1 R.plan d'.left.eval d'.right.eval s u := by
  have hl : Live R.E.g1 (layout R.plan) t (vkDigestWordOf R) d.left.eval d.right.eval
      (acc.fullyCollapse #[]).1 (acc.fullyCollapse #[]).2 :=
    ⟨h.1,hp.lhs,hp.rhs,h.2.1,h.2.2⟩
  obtain ⟨u,he,hu⟩ := execute (f := f) hc fit hl hh hr hs
  dsimp only
  rw [(evaluated ha).1,(evaluated ha).2]
  exact ⟨u,he,hp.toFrame.trans hu.toFrame,hu.lhs,hu.rhs,hu.g2.trans hp.g2,hu.neg.trans hp.negSG2⟩


#assert_axioms evaluated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms paired [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
