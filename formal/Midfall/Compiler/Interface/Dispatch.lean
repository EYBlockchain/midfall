import Midfall.Compiler.Interface.Selectors
import Midfall.Compiler.Observation

/-!
A disjoint partition of public calls. The sole branch with a
calldata bound or a deployed-key precondition is the unvalued
verifyProof selector. In particular, getters returning the integer
one still have getter semantics.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs WorldEq Dialect)
open Midfall.CheckedGenerator.Direct (word)
open Midfall.CheckedGenerator.Source (Body Verifier)

namespace Interface

variable {c : ExternalCalls} {gas : ExternalGas} {C : Context} {W world : ExecEnv}
  {cd src args suffix : Bytes} {v : Verifier} {out : CertOut} {o : Obs}
  {addr bid : U256} {product : PairingProduct} {res : Constructor.Result}

def Verifying (C : Context) (cd : Bytes) : Prop :=
  C.world.callvalue = 0 ∧ bytesTake cd 0 4 = some fnSigVerifyProof

instance (C : Context) (cd : Bytes) : Decidable (Verifying C cd) := by
  unfold Verifying
  infer_instance

def Unknown (cd : Bytes) : Prop :=
  bytesTake cd 0 4 ≠ some fnSigVerifyProof ∧ bytesTake cd 0 4 ≠ some buildSelector ∧
  bytesTake cd 0 4 ≠ some authorizedSelector

/-- Expected result on every call outside the verifier method. -/
def other (out : CertOut) (C : Context) (cd : Bytes) : Obs :=
  let init := fresh C.world cd
  if C.world.callvalue ≠ 0 then invalid init
  else if bytesTake cd 0 4 = some buildSelector then returns init out.out.model.buildId
  else if bytesTake cd 0 4 = some authorizedSelector then returns init C.authorized
  else invalid init

theorem short_unknown (hs : cd.size < 4) : Unknown cd := by
  have hn : ∀ b, bytesTake cd 0 4 ≠ some b := by
    intro b he
    have := bytesTake_bound he
    omega
  exact ⟨hn _,hn _,hn _⟩

theorem unknown (hp : Source.verifier src = some v) (hs : Unknown cd) :
    Run c gas src C cd o ↔ o = invalid (fresh C.world cd) := by
  rw [run_parsed hp]
  have hd : dispatch C.world.callvalue cd = .reject := by
    simp [dispatch,hs.1,hs.2.1,hs.2.2]
  simp only [Invoke,hd]

theorem malformed (hp : Source.verifier src = some v)
    (hs : bytesTake cd 0 4 = some fnSigVerifyProof) (hb : ¬ Bounds cd) :
    Run c gas src C cd o ↔ o = invalid (fresh C.world cd) := by
  rw [run_parsed hp]
  have hd : dispatch C.world.callvalue cd = .reject := by simp [dispatch,hs,hb]
  simp only [Invoke,hd]

theorem pinned_id (hp : Source.pins out v) : word v.head.buildId = out.out.model.buildId := by
  rw [hp.2.2.2.1]
  simp [word]

theorem other_iff (hp : Source.verifier src = some v) (hpin : Source.pins out v)
    (hn : ¬ Verifying C cd) :
    Run c gas src C cd o ↔ o = other out C cd := by
  by_cases hw : C.world.callvalue = 0
  · have hs : bytesTake cd 0 4 ≠ some fnSigVerifyProof := fun he => hn ⟨hw,he⟩
    rw [run_parsed hp]
    simp only [Invoke,dispatch,other,hw,ne_eq,not_true_eq_false,ite_false,hs,pinned_id hpin]
    split_ifs <;> rfl
  · simp only [nonpayable hp hw,other,ite_eq_left hw]

theorem other_terminal (out : CertOut) (C : Context) (cd : Bytes) :
    (other out C cd).outcome = .halt ∧
    (other out C cd).worldUnchanged (fresh C.world cd) := by
  unfold other
  dsimp only
  split_ifs <;> simp [invalid,returns,Obs.worldUnchanged,WorldEq]

/-- Includes one and only one observation, halting with an unchanged
world and no log entries. -/
def Terminal (C : Context) (cd : Bytes) (runs : Obs → Prop) : Prop :=
  ∃ o, (∀ y, runs y ↔ y = o) ∧ o.outcome = .halt ∧
    o.worldUnchanged (fresh C.world cd) ∧ o.state.logs = []

def CallResult (out : CertOut) (C : Context) (cd : Bytes)
    (runs : Obs → Prop) (accept : Prop) : Prop :=
  if Verifying C cd then Exact (fresh C.world cd) runs accept
  else ∀ o, runs o ↔ o = other out C cd

theorem CallResult.terminal {runs : Obs → Prop} {accept : Prop}
    (h : CallResult out C cd runs accept) : Terminal C cd runs := by
  unfold CallResult at h
  split at h
  · obtain ⟨x,hr,he|he⟩ := h
    all_goals exact ⟨x,hr,he.2.1,he.2.2.2,he.2.2.2.2.2.1.symm⟩
  · have ht := other_terminal out C cd
    exact ⟨_,h,ht.1,ht.2,ht.2.2.2.1.symm⟩

theorem Terminal.unique {runs : Obs → Prop} (h : Terminal C cd runs) :
    ∃! o, runs o := by
  obtain ⟨o,hr,_⟩ := h
  exact ⟨o,(hr _).mpr rfl,fun x => (hr x).mp⟩

theorem Terminal.effects {runs : Obs → Prop} (h : Terminal C cd runs) (ho : runs o) :
    o.outcome = .halt ∧ o.worldUnchanged (fresh C.world cd) ∧ o.state.logs = [] := by
  obtain ⟨x,hr,he⟩ := h
  exact (hr _).mp ho ▸ he

#assert_axioms short_unknown [propext, Quot.sound] native []
#assert_axioms unknown [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms other_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms CallResult.terminal [propext, Quot.sound] native []
#assert_axioms Terminal.unique [propext, Quot.sound] native []
#assert_axioms Terminal.effects [propext, Quot.sound] native []

end Interface

end Midfall.CheckedGenerator.Solidity

