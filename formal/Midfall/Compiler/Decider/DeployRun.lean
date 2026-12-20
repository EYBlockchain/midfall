import Midfall.Compiler.Decider.DeployAbi
import Midfall.Compiler.Decider.Network
import Midfall.Compiler.Decider.Program
import Midfall.Compiler.Scope.Lookup

/-! Run the raw constructor probe, then the parsed key and evaluator guards in source order. -/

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

inductive Result where
  | deployed (addr : U256) (qe : Option U256)
  | revert (bs : List UInt8)
  deriving DecidableEq, Repr

/-- ABI encoding of Error("invalid quotient"). -/
def invalidQuotient : List UInt8 :=
  [0x08,0xc3,0x79,0xa0] ++ (natToBytesBE 32 32).data.toList ++
    (natToBytesBE 16 32).data.toList ++ "invalid quotient".toUTF8.data.toList ++
    List.replicate 16 0

/-- The immutable evaluator is present exactly when the shell carries a
pin. Its runtime length and projected code hash must both match. -/
def Accepted : Pin → ExecEnv → Option U256 → Prop
  | none, _, none => True
  | some p, W, some q => Evaluator.Pinned p W q
  | _, _, _ => False

instance (pin : Pin) (W : ExecEnv) (qe : Option U256) : Decidable (Accepted pin W qe) := by
  cases pin <;> cases qe <;> simp only [Accepted,Evaluator.Pinned] <;> infer_instance

theorem Accepted.shape (h : Accepted pin W qe) : pin.isSome = qe.isSome := by
  cases pin <;> cases qe <;> first | rfl | exact h.elim

def bind (pin : Pin) (v : Verifier) (s : EvmState) (addr : U256) (qe : Option U256) : Result :=
  if Constructor.Guard v s addr then
    if Accepted pin s.env qe then .deployed addr qe
    else .revert invalidQuotient
  else .revert Constructor.invalidKey

def finish (pin : Pin) (v : Verifier) (addr : U256) (qe : Option U256) (o : Obs) :
    Option Result :=
  match o.outcome, o.state.halted with
  | .normal, none => some (bind pin v o.state addr qe)
  | .halt, some (.revert,bs) => some (.revert bs)
  | _, _ => none

/-- Lookup evaluates the original named assembly in the parsed constant
environment. A probe failure always precedes either installation guard. -/
def Invoke (c : ExternalCalls) (gas : ExternalGas) (pin : Pin) (v : Verifier)
    (W : ExecEnv) (args : Bytes) (res : Result) : Prop :=
  match admit pin W args with
  | .error bs => res = .revert bs
  | .ok (a,q) => ∃ o, Scope.Lookup.smoke c gas v (entry pin W args) o ∧
      finish pin v a q o = some res

def Run (c : ExternalCalls) (gas : ExternalGas) (pin : Pin) (src : Bytes)
    (W : ExecEnv) (args : Bytes) (res : Result) : Prop :=
  ∃ v, Shell.verifier pin src = some v ∧ Invoke c gas pin v W args res

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {b : Solidity.Bundle} {z : Variant}
  {product : PairingProduct} {c : ExternalCalls} {gas : ExternalGas}
  {res other : Result} {o : Obs}

theorem bind_same {s t : EvmState} (he : t.env = s.env) :
    bind pin v t addr qe = bind pin v s addr qe := by
  have hh : Constructor.Guard v t addr ↔ Constructor.Guard v s addr := by
    unfold Constructor.Guard
    rw [he]
  simp only [bind,hh,he]

theorem parsed (H : Shell.Checked pin src v) :
    Run c gas pin src W args res ↔ Invoke c gas pin v W args res := by
  simp only [Run,H.parsed,Option.some.injEq,exists_eq_left']

theorem smoke_iff (H : Shell.Checked pin src v) {s : EvmState} :
    Scope.Lookup.smoke c gas v s o ↔ Constructor.Smoke c gas v s o := by
  rw [Scope.Lookup.smoke,H.probe.committed,Constructor.Smoke,Solidity.stmts]
  rfl

theorem Run.unique (h : Run c gas pin src W args res) (H : Shell.Checked pin src v)
    (hc : c.Functional) (hg : gas.Functional) (k : Run c gas pin src W args other) :
    res = other := by
  have hr := (parsed H).mp h
  have hk := (parsed H).mp k
  unfold Invoke at hr hk
  cases he : admit pin W args with
  | error bs =>
    rw [he] at hr hk
    exact hr.trans hk.symm
  | ok a =>
    rcases a with ⟨vk,eval⟩
    rw [he] at hr hk
    obtain ⟨x,hx,rx⟩ := hr
    obtain ⟨y,hy,ry⟩ := hk
    have eq := ((smoke_iff H).mp hx).unique hc hg ((smoke_iff H).mp hy)
    subst y
    exact Option.some.inj (rx.symm.trans ry)

theorem rejected {bs : List UInt8} (H : Shell.Checked pin src v)
    (h : admit pin W args = .error bs) :
    Run c gas pin src W args res ↔ res = .revert bs := by rw [parsed H,Invoke,h]

theorem nonpayable (H : Shell.Checked pin src v) (hw : W.callvalue ≠ 0) :
    Run c gas pin src W args res ↔ res = .revert [] :=
  rejected H (by rw [admit,ite_eq_left hw])

theorem malformed (H : Shell.Checked pin src v) (hw : W.callvalue = 0)
    (hs : Constructor.allocation (reserve pin args) < 2^64)
    (hb : decode pin args = none) :
    Run c gas pin src W args res ↔ res = .revert [] :=
  rejected H (by rw [admit,ite_eq_right (not_not.mpr hw),
    ite_eq_right (Nat.not_le_of_gt hs),hb])

theorem after_probe (H : Shell.Checked pin src v) (ha : admit pin W args = .ok (addr,qe))
    (hr : Constructor.Smoke c gas v (entry pin W args) o) (he : finish pin v addr qe o = some res) :
    Run c gas pin src W args res := by
  rw [parsed H,Invoke,ha]
  exact ⟨_,(smoke_iff H).mpr hr,he⟩

theorem after_pass (H : Shell.Checked pin src v) (ha : admit pin W args = .ok (addr,qe))
    (hr : Constructor.Smoke c gas v (entry pin W args) o)
    (hs : Constructor.Passed (entry pin W args) o) :
    Run c gas pin src W args (bind pin v (Solidity.fresh W Bytes.empty) addr qe) := by
  refine after_probe H ha hr ?_
  rw [finish,hs.1,hs.2.halted]
  exact congrArg some (bind_same hs.2.env)

theorem after_abort {bs : List UInt8} (H : Shell.Checked pin src v)
    (ha : admit pin W args = .ok (addr,qe))
    (hr : Constructor.Smoke c gas v (entry pin W args) o)
    (hs : Constructor.Aborted (entry pin W args) o) (he : o.state.halted = some (.revert,bs)) :
    Run c gas pin src W args (.revert bs) :=
  after_probe H ha hr (by rw [finish,hs.1,he])

#assert_axioms Run.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms nonpayable [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_abort [propext, Classical.choice, Quot.sound] native []

end Deploy

end Midfall.CheckedGenerator.Decider

