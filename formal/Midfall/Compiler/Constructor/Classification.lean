import Midfall.Compiler.Constructor.Deploy

/-!
Classification of every raw constructor argument string. Under the
public precompile agreement the parser, ABI, memory bound and key
comparison determine the only result. A failed probe in another
environment forces a revert before the key can be installed.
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
variable {W : ExecEnv} {args suffix src : Bytes} {addr : U256}
variable {c : ExternalCalls} {g : ExternalGas} {v : Verifier}
  {res other : Result} {o : Obs}


variable {l : Layout} {ok : Probe → Prop}

def predict (v : Verifier) (W : ExecEnv) (args : Bytes) : Result :=
  match admit W args with
  | .error bs => .revert bs
  | .ok a =>
    if args.size ≤ 3936 then bind v (entry W args) a
    else .revert badMemory

def evaluate (src : Bytes) (W : ExecEnv) (args : Bytes) : Option Result :=
  (Source.verifier src).map fun v => predict v W args

theorem Run.only (h : Run c g src W args res) (hc : c.Functional) (hg : g.Functional) :
    Run c g src W args other ↔ other = res :=
  ⟨fun k => k.unique hc hg h, fun he => he.symm ▸ h⟩

theorem overlap (c : ExternalCalls) (g : ExternalGas) (hp : Source.verifier src = some v)
    (he : v.smoke = program l) (ha : admit W args = .ok addr) (hs : 3936 < args.size) :
    Run c g src W args (.revert badMemory) := by
  have hn := mt (entry_ready W (admit_iff.mp ha).2.1).mp (Nat.not_le_of_gt hs)
  obtain ⟨_,hr,hab,hdata⟩ := abort_first c g he hn
  exact after_abort hp ha hr hab hdata

theorem failed_probe (g : ExternalGas) (hp : Source.verifier src = some v)
    (he : v.smoke = program l) (hl : l.Fits)
    (ha : admit W args = .ok addr) (hs : args.size ≤ 3936)
    (hc : Responds c l ok) {probe : Probe} (bad : ¬ ok probe) :
    Run c g src W args (.revert []) := by
  have hn := (entry_ready W (admit_iff.mp ha).2.1).mpr hs
  obtain ⟨_,hr,hab,hdata⟩ := abort_probe g he hl hc hn (fun h => bad (h probe))
  exact after_abort hp ha hr hab hdata

theorem run (g : ExternalGas) (hp : Source.verifier src = some v)
    (hv : check gi v = true) (hc : Honest gi product) (W : ExecEnv) (args : Bytes) :
    Run (callsOf product) g src W args (predict v W args) := by
  rw [predict]
  cases ha : admit W args with
  | error bs => exact (rejected hp ha).mpr rfl
  | ok addr =>
    dsimp only
    split
    · rename_i hs
      have hn := (entry_ready W (admit_iff.mp ha).2.1).mpr hs
      obtain ⟨_,hr,yes⟩ := smoke g hv hc hn rfl
      exact after_pass hp ha hr yes
    · rename_i hs
      obtain ⟨_,_,_,he⟩ := checked hv
      exact overlap _ _ hp he ha (lt_of_not_ge hs)

theorem run_iff (hv : validate gi src = true) (hc : Honest gi product) (hg : g.Functional) :
    Run (callsOf product) g src W args res ↔ evaluate src W args = some res := by
  obtain ⟨_,hp,hh⟩ := validated hv
  rw [(run g hp hh hc W args).only (PointCheck.calls_functional _) hg,evaluate,hp,
    Option.map_some,Option.some.injEq,eq_comm]

theorem actual (hp : Source.verifier src = some v)
    (hv : check gi v = true) (hc : Honest gi product) (hg : g.Functional)
    (ha : admit W args = .ok addr) (hs : args.size ≤ 3936) :
    Run (callsOf product) g src W args res ↔ res = bind v (entry W args) addr := by
  rw [(run g hp hv hc W args).only (PointCheck.calls_functional _) hg]
  simp only [predict,ha,ite_eq_left hs]

theorem key_mismatch (hp : Source.verifier src = some v)
    (hv : check gi v = true) (hc : Honest gi product) (hg : g.Functional)
    (ha : admit W args = .ok addr) (hs : args.size ≤ 3936)
    (bad : ¬ Guard v (entry W args) addr) :
    Run (callsOf product) g src W args res ↔ res = .revert invalidKey := by
  rw [actual hp hv hc hg ha hs,bind,ite_eq_right bad]

theorem install_iff (hp : Source.verifier src = some v)
    (hv : check gi v = true) (hc : Honest gi product) (hg : g.Functional)
    {bid : U256} :
    Run (callsOf product) g src W args (.installed addr bid) ↔
      W.callvalue = 0 ∧ args.size ≤ 3936 ∧ decode args = some addr ∧
      Guard v (entry W args) addr ∧ bid = word v.head.buildId := by
  constructor
  · intro hr
    have he := (run g hp hv hc W args).unique (PointCheck.calls_functional _) hg hr
    unfold predict at he
    cases ha : admit W args with
    | error bs => rw [ha] at he;cases he
    | ok a =>
      simp only [ha] at he
      split at he
      · rename_i hlen
        unfold bind at he
        split at he
        · rename_i hg
          cases he
          exact ⟨(admit_iff.mp ha).1,hlen,(admit_iff.mp ha).2.2,hg,rfl⟩
        · cases he
      · cases he
  · rintro ⟨hw,hs,hd,hguard,rfl⟩
    have ha : admit W args = .ok addr :=
      admit_iff.mpr ⟨hw,by unfold allocation;omega,hd⟩
    rw [actual hp hv hc hg ha hs,bind,ite_eq_left hguard]

#assert_axioms run_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms install_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms failed_probe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
