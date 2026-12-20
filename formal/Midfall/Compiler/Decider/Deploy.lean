import Midfall.Compiler.Decider.DeployRun
import Midfall.Compiler.Decider.DeployEntry

/-! Total source-constructor classification for the pair and pinned triple. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul.Bridge (Dialect Obs)
open Midfall.Yul (PairingProduct)
open Midfall.LoweringV2 (callsOf wordToBytesBE_size)
open YulSemantics.EVM
open Source (Verifier)
open Shell (Pin)

namespace Deploy

variable {pin : Pin} {v : Verifier} {p : Evaluator.Pin} {W : ExecEnv}
  {src args : Bytes} {addr q : U256} {qe : Option U256}

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {b : Solidity.Bundle} {z : Variant}
  {product : PairingProduct} {c : ExternalCalls} {gas : ExternalGas}
  {res other : Result} {o : Obs}

/-- Executable outcome for a parsed verifier in a conforming network. -/
def predict (pin : Pin) (v : Verifier) (W : ExecEnv) (args : Bytes) : Result :=
  match admit pin W args with
  | .error bs => .revert bs
  | .ok (a,q) =>
    if args.size ≤ limit pin then bind pin v (Solidity.fresh W Bytes.empty) a q
    else .revert Constructor.badMemory

def evaluate (pin : Pin) (src : Bytes) (W : ExecEnv) (args : Bytes) : Option Result :=
  (Shell.verifier pin src).map fun v => predict pin v W args

theorem overlap (c : ExternalCalls) (gas : ExternalGas) (H : Shell.Checked pin src v)
    (h : Linked gi b z v) (ha : admit pin W args = .ok (addr,qe))
    (hs : limit pin < args.size) :
    Run c gas pin src W args (.revert Constructor.badMemory) := by
  obtain ⟨_,_,_,he⟩ := Constructor.checked h.probe
  have hn := mt (ready (W := W) (admit_iff.mp ha).2.1).mp (Nat.not_le_of_gt hs)
  obtain ⟨_,hr,hab,hdata⟩ := Constructor.abort_first c gas he hn
  exact after_abort H ha hr hab hdata

theorem failed_probe (gas : ExternalGas) (H : Shell.Checked pin src v)
    {l : Constructor.Layout} {ok : Constructor.Probe → Prop}
    (he : v.smoke = Constructor.program l) (hl : l.Fits)
    (ha : admit pin W args = .ok (addr,qe)) (hs : args.size ≤ limit pin)
    (hc : Constructor.Responds c l ok) {probe : Constructor.Probe} (bad : ¬ ok probe) :
    Run c gas pin src W args (.revert []) := by
  have hn := (ready (W := W) (admit_iff.mp ha).2.1).mpr hs
  obtain ⟨_,hr,hab,hdata⟩ := Constructor.abort_probe gas he hl hc hn (fun h => bad (h probe))
  exact after_abort H ha hr hab hdata

private theorem smoke_open {s : EvmState} (net : Network product c gas)
    (h : Constructor.Smoke (callsOf product) gas v s o) : Constructor.Smoke c gas v s o := by
  rw [Constructor.Smoke,Solidity.stmts] at h ⊢
  obtain ⟨w,t,hr,ho⟩ := h
  exact ⟨w,t,net.run hr,ho⟩

theorem run (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product)
    (W : ExecEnv) (args : Bytes) : Run c gas pin src W args (predict pin v W args) := by
  rw [predict]
  cases ha : admit pin W args with
  | error bs => exact (rejected H ha).mpr rfl
  | ok a =>
    rcases a with ⟨addr,qe⟩
    dsimp only
    split
    · rename_i hs
      have hn := (ready (W := W) (admit_iff.mp ha).2.1).mpr hs
      obtain ⟨_,hr,yes⟩ := Constructor.smoke gas h.probe holds hn rfl
      exact after_pass H ha (smoke_open net hr) yes
    · rename_i hs
      exact overlap _ _ H h ha (lt_of_not_ge hs)

theorem run_iff (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product) :
    Run c gas pin src W args res ↔ evaluate pin src W args = some res := by
  have hr := run H h net holds W args
  rw [evaluate,H.parsed,Option.map_some,Option.some.injEq]
  exact ⟨fun k => hr.unique H net.calls net.gasFn k, fun he => he ▸ hr⟩

theorem actual (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product)
    (ha : admit pin W args = .ok (addr,qe)) (hs : args.size ≤ limit pin) :
    Run c gas pin src W args res ↔ res = bind pin v (Solidity.fresh W Bytes.empty) addr qe := by
  rw [run_iff H h net holds,evaluate,H.parsed,Option.map_some,Option.some.injEq,predict,ha]
  simp only [ite_eq_left hs,eq_comm]

theorem key_mismatch (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product)
    (ha : admit pin W args = .ok (addr,qe)) (hs : args.size ≤ limit pin)
    (bad : ¬ Constructor.Guard v (Solidity.fresh W Bytes.empty) addr) :
    Run c gas pin src W args res ↔ res = .revert Constructor.invalidKey := by
  rw [actual H h net holds ha hs,bind,ite_eq_right bad]

theorem quotient_mismatch (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product)
    (ha : admit pin W args = .ok (addr,qe)) (hs : args.size ≤ limit pin)
    (hk : Constructor.Guard v (Solidity.fresh W Bytes.empty) addr)
    (bad : ¬ Accepted pin (Solidity.fresh W Bytes.empty).env qe) :
    Run c gas pin src W args res ↔ res = .revert invalidQuotient := by
  rw [actual H h net holds ha hs,bind,ite_eq_left hk,ite_eq_right bad]

theorem install_iff (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product) :
    Run c gas pin src W args (.deployed addr qe) ↔ W.callvalue = 0 ∧
      args.size ≤ limit pin ∧ decode pin args = some (addr,qe) ∧
      Constructor.Guard v (Solidity.fresh W Bytes.empty) addr ∧
      Accepted pin (Solidity.fresh W Bytes.empty).env qe := by
  constructor
  · intro hr
    have he := (run H h net holds W args).unique H net.calls net.gasFn hr
    unfold predict at he
    cases ha : admit pin W args with
    | error bs => rw [ha] at he; cases he
    | ok a =>
      rcases a with ⟨vk,eval⟩
      simp only [ha] at he
      split at he
      · rename_i hs
        unfold bind at he
        split at he
        · rename_i hk
          split at he
          · rename_i hq
            cases he
            exact ⟨(admit_iff.mp ha).1,hs,(admit_iff.mp ha).2.2,hk,hq⟩
          · cases he
        · cases he
      · cases he
  · rintro ⟨hw,hs,hd,hk,hq⟩
    have ha : admit pin W args = .ok (addr,qe) := admit_iff.mpr ⟨hw,space hs,hd⟩
    rw [actual H h net holds ha hs,bind,ite_eq_left hk,ite_eq_left hq]

theorem canonical (H : Shell.Checked pin src v) (h : Linked gi b z v)
    (net : Network product c gas) (holds : Constructor.Honest gi product)
    (hw : W.callvalue = 0) (ha : addr.toNat < 2^160)
    (hq : ∀ q, qe = some q → q.toNat < 2^160)
    (hk : Constructor.Guard v (Solidity.fresh W Bytes.empty) addr)
    (he : Accepted pin (Solidity.fresh W Bytes.empty).env qe) :
    Run c gas pin src W (encode addr qe) (.deployed addr qe) :=
  (install_iff H h net holds).mpr
    ⟨hw,encode_bound pin addr qe,decode_canonical ha hq he.shape,hk,he⟩

#assert_axioms run [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms install_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms canonical [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms quotient_mismatch [propext, Classical.choice, Quot.sound] native []
#assert_axioms failed_probe [propext, Classical.choice, Quot.sound] native []

end Deploy

end Midfall.CheckedGenerator.Decider

