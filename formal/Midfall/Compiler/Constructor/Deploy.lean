import Midfall.Compiler.Constructor.Abi
import Midfall.Compiler.Constructor.Validate

/-!
Operational source semantics of the only constructor shape accepted
by Source.verifier. Decode the raw arguments, run the full parsed
probe block, compare the key length and EXTCODEHASH projection, then
expose the AUTHORIZED_VK immutable and BUILD_ID constant to the caller.
Reverts do not expose an installation. The result concerns source
behavior, without a bytecode or transaction-deposit model.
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


inductive Result where
  | installed (authorized buildId : U256)
  | revert (bytes : List UInt8)
  deriving DecidableEq, Repr

/-- ABI-encoded Error("invalid vk"). -/
def invalidKey : List UInt8 :=
  [0x08,0xc3,0x79,0xa0] ++ (natToBytesBE 32 32).data.toList ++
    (natToBytesBE 10 32).data.toList ++ "invalid vk".toUTF8.data.toList ++ List.replicate 22 0

/-- ABI-encoded Panic(0x41) on an excessive allocation. -/
def overflow : List UInt8 := [0x4e,0x48,0x7b,0x71] ++ (natToBytesBE 0x41 32).data.toList

def admit (W : ExecEnv) (args : Bytes) : Except (List UInt8) U256 :=
  if W.callvalue ≠ 0 then .error []
  else if 2^64 ≤ allocation args then .error overflow
  else match decode args with
    | none => .error []
    | some a => .ok a

def Guard (v : Verifier) (s : EvmState) (addr : U256) : Prop :=
  (s.env.extCodeOf addr).length = v.head.runtime ∧
  (projectedCodeHash s.env s.env.balanceOf addr).toNat = v.head.codehash

instance (v : Verifier) (s : EvmState) (addr : U256) : Decidable (Guard v s addr) := by
  unfold Guard
  infer_instance

def bind (v : Verifier) (s : EvmState) (addr : U256) : Result :=
  if Guard v s addr then .installed addr (word v.head.buildId)
  else .revert invalidKey

def finish (v : Verifier) (addr : U256) (o : Obs) : Option Result :=
  match o.outcome, o.state.halted with
  | .normal, none => some (bind v o.state addr)
  | .halt, some (.revert,bs) => some (.revert bs)
  | _, _ => none

def Invoke (c : ExternalCalls) (g : ExternalGas) (v : Verifier)
    (W : ExecEnv) (args : Bytes) (res : Result) : Prop :=
  match admit W args with
  | .error bs => res = .revert bs
  | .ok addr => ∃ o, Smoke c g v (entry W args) o ∧ finish v addr o = some res

def Run (c : ExternalCalls) (g : ExternalGas) (src : Bytes)
    (W : ExecEnv) (args : Bytes) (res : Result) : Prop :=
  ∃ v, Source.verifier src = some v ∧ Invoke c g v W args res

variable {W : ExecEnv} {args suffix src : Bytes} {addr : U256}
variable {c : ExternalCalls} {g : ExternalGas} {v : Verifier}
  {res other : Result} {o : Obs}

theorem admit_iff : admit W args = .ok addr ↔
    W.callvalue = 0 ∧ allocation args < 2^64 ∧ decode args = some addr := by
  unfold admit
  split
  · rename_i h
    exact iff_of_false (fun e => by cases e) (fun he => h he.1)
  · rename_i h
    split
    · rename_i hx
      exact iff_of_false (fun e => by cases e) (fun he => Nat.not_lt_of_ge hx he.2.1)
    · rename_i hx
      rw [and_iff_right (not_not.mp h),and_iff_right (lt_of_not_ge hx)]
      cases decode args <;> simp

theorem admit_canonical (hw : W.callvalue = 0) (ha : addr.toNat < 2^160) :
    admit W (wordToBytesBE addr) = .ok addr :=
  admit_iff.mpr ⟨hw,by rw [allocation,wordToBytesBE_size];decide,canonical ha⟩

theorem bind_same {s t : EvmState} (he : t.env = s.env) :
    bind v t addr = bind v s addr := by
  have hh : Guard v t addr ↔ Guard v s addr := by unfold Guard;rw [he]
  simp only [bind,hh]

theorem parsed (hp : Source.verifier src = some v) :
    Run c g src W args res ↔ Invoke c g v W args res := by
  simp only [Run,hp,Option.some.injEq,exists_eq_left']

theorem Run.unique (h : Run c g src W args res) (hc : c.Functional) (hg : g.Functional)
    (k : Run c g src W args other) : res = other := by
  obtain ⟨v,hp,hr⟩ := h
  have hk := (parsed hp).mp k
  unfold Invoke at hr hk
  cases he : admit W args with
  | error bs =>
    rw [he] at hr hk
    exact hr.trans hk.symm
  | ok a =>
    rw [he] at hr hk
    obtain ⟨x,hx,rx⟩ := hr
    obtain ⟨y,hy,ry⟩ := hk
    have eq := hx.unique hc hg hy
    subst y
    exact Option.some.inj (rx.symm.trans ry)

theorem rejected {bs : List UInt8} (hp : Source.verifier src = some v)
    (h : admit W args = .error bs) :
    Run c g src W args res ↔ res = .revert bs := by rw [parsed hp,Invoke,h]

theorem nonpayable (hp : Source.verifier src = some v) (hw : W.callvalue ≠ 0) :
    Run c g src W args res ↔ res = .revert [] :=
  rejected hp (by rw [admit,ite_eq_left hw])

theorem malformed (hp : Source.verifier src = some v) (hw : W.callvalue = 0)
    (hs : allocation args < 2^64)
    (hb : args.size < 32 ∨ 2^160 ≤ (cdWord args 0).toNat) :
    Run c g src W args res ↔ res = .revert [] :=
  rejected hp (by rw [admit,ite_eq_right (not_not.mpr hw),
    ite_eq_right (Nat.not_le_of_gt hs),short_or_dirty.mpr hb])

theorem after_probe (hp : Source.verifier src = some v) (ha : admit W args = .ok addr)
    (hr : Smoke c g v (entry W args) o) (he : finish v addr o = some res) :
    Run c g src W args res := by
  rw [parsed hp,Invoke,ha]
  exact ⟨_,hr,he⟩

theorem after_pass (hp : Source.verifier src = some v) (ha : admit W args = .ok addr)
    (hr : Smoke c g v (entry W args) o) (hs : Passed (entry W args) o) :
    Run c g src W args (bind v (entry W args) addr) := by
  refine after_probe hp ha hr ?_
  rw [finish,hs.1,hs.2.halted]
  exact congrArg some (bind_same hs.2.env)

theorem after_abort {bs : List UInt8} (hp : Source.verifier src = some v)
    (ha : admit W args = .ok addr) (hr : Smoke c g v (entry W args) o)
    (hs : Aborted (entry W args) o) (he : o.state.halted = some (.revert,bs)) :
    Run c g src W args (.revert bs) :=
  after_probe hp ha hr (by rw [finish,hs.1,he])

#assert_axioms Run.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms nonpayable [propext, Classical.choice, Quot.sound] native []
#assert_axioms malformed [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_abort [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
