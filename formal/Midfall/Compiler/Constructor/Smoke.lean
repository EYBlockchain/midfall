import Midfall.Compiler.Constructor.Reuse
import Midfall.Compiler.Dispatch

/-!
The complete parsed assembly block under committed EVM semantics.
The normal path has run all checks and preserves the code environment.
The failure path reverts, rolls back, and cannot bind an immutable.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Constructor

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop Outcome)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord
  bytesOfWords bytesNatBE katG1GenWords katG1DoubleWords katG1NegWords katG2GenWords
  katOffSubgroupWords)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Source (Body Verifier)
open Midfall.CheckedGenerator.Opening (Frame Outside bytesAt_add bytesAt_take bytesAt_size)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {product : PairingProduct}
variable {c : ExternalCalls} {g : ExternalGas} {l : Layout}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
  {s t u : EvmState} {p q n : Nat}


open Midfall.CheckedGenerator.Solidity (BodyRun top stmts)

variable {ok : Probe → Prop} {v : Verifier}

theorem run_program (f : FunEnv (Dialect c g)) (hl : l.Fits) (hc : Responds c l ok)
    (hs : (loadWord s.memory 64).toNat ≤ scratch) :
    Checks f [] s (program l) (allLocals c g l) (∀ a, ok a) (fun _ => True) := by
  obtain ⟨t,hr,hf⟩ := run_first f hs
  have h₁ := Checks.prepend hr hf (run_inverse f hl hc t)
  have h₂ := h₁.append (fun u _ => run_addition f hl hc u)
  have h₃ := h₂.append (fun u _ => run_scalar f hl hc u)
  have h₄ := h₃.append (fun u _ => run_pairing f hl hc u)
  have h₅ := h₄.append (fun u _ => run_large f hl hc u)
  apply h₅.congr
  constructor
  · rintro ⟨⟨⟨⟨hi,hz,ha⟩,hg,hs⟩,hc,ht⟩,hw,he⟩ a
    cases a <;> assumption
  · intro h
    exact ⟨⟨⟨⟨h _,h _,h _⟩,h _,h _⟩,h _,h _⟩,h _,h _⟩

def Ready (s : EvmState) : Prop := (loadWord s.memory 64).toNat ≤ scratch

def Smoke (c : ExternalCalls) (g : ExternalGas) (v : Verifier) (s : EvmState) (o : Obs) : Prop :=
  BodyRun c g v.smoke s o

def Passed (s : EvmState) (o : Obs) : Prop :=
  o.outcome = .normal ∧ Frame s o.state

def Aborted (s : EvmState) (o : Obs) : Prop :=
  o.outcome = .halt ∧ (∃ bs, o.state.halted = some (.revert,bs)) ∧
    WorldEq s o.state ∧ o.state.env = s.env

theorem aborted_of_halt {bs : List UInt8} (h : t.halted = some (.revert,bs)) :
    Aborted s ⟨committedState s t,.halt⟩ := by
  have hu : committedState s t = {s with halted := t.halted,returndata := t.returndata} := by
    rw [committedState,h]
    rfl
  rw [hu]
  exact ⟨rfl,⟨_,h⟩,WorldEq.refl _,rfl⟩

def badMemory : List UInt8 := [0xc9,0x88,0x8d,0x23]

theorem abort_first (c : ExternalCalls) (g : ExternalGas) (he : v.smoke = program l)
    (hn : ¬ Ready s) :
    ∃ o, Smoke c g v s o ∧ Aborted s o ∧ o.state.halted = some (.revert,badMemory) := by
  let a := Solidity.reject (touchMemory s 64 32) 0xc9888d23
  refine ⟨⟨committedState s a,.halt⟩,?_,aborted_of_halt (by rfl),rfl⟩
  unfold Smoke
  rw [he]
  let F := top c g (program l)
  have h₁ := reject_first F (lt_of_not_ge hn)
  have h₂ := Sequence.stop h₁ (by decide) (inverse l)
  have h₃ := Sequence.stop h₂ (by decide) (addition l)
  have h₄ := Sequence.stop h₃ (by decide) (scalar l)
  have h₅ := Sequence.stop h₄ (by decide) (pairing l)
  exact (stmts _).mpr ⟨_,_,Sequence.stop h₅ (by decide) (large l),rfl⟩

theorem abort_probe (g : ExternalGas) (he : v.smoke = program l)
    (hl : l.Fits) (hc : Responds c l ok) (hs : Ready s)
    (hn : ¬ ∀ a, ok a) :
    ∃ o, Smoke c g v s o ∧ Aborted s o ∧ o.state.halted = some (.revert,[]) := by
  obtain ⟨_,t,hr,_⟩ := (run_program (top c g (program l)) hl hc hs).halt hn
  refine ⟨⟨committedState s (reverted t),.halt⟩,?_,aborted_of_halt (bs := []) rfl,rfl⟩
  unfold Smoke
  rw [he]
  exact (stmts _).mpr ⟨_,_,hr,rfl⟩

theorem pass_probes (g : ExternalGas) (he : v.smoke = program l)
    (hl : l.Fits) (hc : Responds c l ok) (hs : Ready s)
    (hn : s.halted = none) (yes : ∀ a, ok a) :
    ∃ o, Smoke c g v s o ∧ Passed s o := by
  obtain ⟨_,hr,hf,_⟩ := (run_program (top c g (program l)) hl hc hs).normal yes
  refine ⟨⟨_,.normal⟩,?_,rfl,hf⟩
  unfold Smoke
  rw [he]
  refine (stmts _).mpr ⟨_,_,hr,?_⟩
  rw [committedState,hf.halted,hn]

theorem smoke (g : ExternalGas) (h : check gi v = true)
    (hc : Honest gi product) (hs : Ready s) (hn : s.halted = none) :
    ∃ o, Smoke (callsOf product) g v s o ∧ Passed s o := by
  obtain ⟨_,hl,ha,he⟩ := checked h
  exact pass_probes g he hl (responds hl ha hc) hs hn (fun _ => trivial)

theorem Smoke.unique {o o' : Obs} (h : Smoke c g v s o)
    (hc : c.Functional) (hg : g.Functional) (k : Smoke c g v s o') : o = o' :=
  Solidity.BodyRun.unique h hc hg k

#assert_axioms smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms abort_probe [propext, Classical.choice, Quot.sound] native []
#assert_axioms abort_first [propext, Quot.sound] native []
#assert_axioms Smoke.unique [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
