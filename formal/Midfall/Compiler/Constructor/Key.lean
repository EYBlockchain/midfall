import Midfall.Compiler.Constructor.Classification

/-!
Paired initialization. The address is supplied independently of the
constructor bytes. The returned byte list of the actual VK constructor
is installed at that account. Every subsequent size, code-hash or
copy observation uses this same list. Hash equality alone never
establishes code identity.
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

variable {W : ExecEnv} {args suffix src : Bytes} {addr : U256}
variable {c : ExternalCalls} {g : ExternalGas} {v : Verifier}
  {res other : Result} {o : Obs}
variable {out : CertOut} {files : Bytes × Bytes} {world : ExecEnv} {code : List UInt8}
  {vk : Halo2VerifyingKey} {cd : Bytes}


open Midfall.LoweringV3.VkWindow (runtimeBytes_length)
open Midfall.LoweringV3.VkClean (projectedCodeHash_eq_keccak)
open Midfall.CheckedGenerator.Solidity (Context fresh Deployed)

/-- The source-level environment update. This is the installation
boundary, with no transaction-level claim about how the address was
chosen or whether code-deposit gas was sufficient. -/
def attached (W : ExecEnv) (addr : U256) (code : List UInt8) : ExecEnv :=
  let E := {W with
    extCodeOf := fun x => if accountKey x = accountKey addr then code else W.extCodeOf x
    keccakOf := Yul.Bridge.hashOfBytes keccak256}
  {E with extCodeHashOf := fun a => projectedCodeHash E E.balanceOf a}

def context (out : CertOut) (W : ExecEnv) (addr : U256) : Context :=
  ⟨attached W addr out.out.plan.vk.runtimeBytes.data.toList,addr⟩

theorem attached_code (W : ExecEnv) (addr : U256) (code : List UInt8) :
    (attached W addr code).extCodeOf addr = code := by simp [attached]

theorem attached_value (W : ExecEnv) (addr : U256) (code : List UInt8) :
    (attached W addr code).callvalue = W.callvalue := by simp only [attached]

theorem attached_hash (W : ExecEnv) (addr : U256) (code : List UInt8) (a : U256) :
    (attached W addr code).extCodeHashOf a =
      projectedCodeHash (attached W addr code) (attached W addr code).balanceOf a := rfl

theorem attached_wf (h : W.WF) : (attached W addr code).WF := by
  refine ⟨attached_hash _ _ _,?_⟩
  simp only [attached]
  exact h.2

theorem attached_other {a : U256} (hne : accountKey a ≠ accountKey addr) :
    (attached W addr code).extCodeOf a = W.extCodeOf a := by simp [attached,hne]

theorem matchesContext (out : CertOut) (W : ExecEnv) (addr : U256) :
    (context out W addr).Matches out := attached_code _ _ _

theorem context_value (out : CertOut) (W : ExecEnv) (addr : U256) :
    (context out W addr).world.callvalue = W.callvalue := attached_value _ _ _

theorem context_deployed {pv : PlanView} (hp : pv.vk = out.out.plan.vk) :
    Deployed pv addr (fresh (context out W addr).world cd) := by
  constructor
  · rw [hp]
    exact matchesContext out W addr
  · rfl

theorem runtime_guard (hp : Source.pins out v) {s : EvmState}
    (hcode : s.env.extCodeOf addr = out.out.plan.vk.runtimeBytes.data.toList)
    (hhash : s.env.keccakOf = Yul.Bridge.hashOfBytes keccak256) :
    Guard v s addr := by
  have hn : (s.env.extCodeOf addr).length ≠ 0 := by
    rw [hcode,runtimeBytes_length]
    omega
  constructor
  · rw [hcode,runtimeBytes_length,hp.2.1,Halo2VerifyingKey.runtimeLen,
      show vkRuntimePrefixLen = 1 by rfl,Nat.add_comm]
  · rw [projectedCodeHash_eq_keccak _ _ hn,hhash,hcode,hp.2.2.1]
    simp [Yul.Bridge.hashOfBytes,expectedVkCodehashOf]

theorem guard_key (hp : Source.pins out v) :
    Guard v (entry (context out W addr).world args) addr :=
  runtime_guard hp (matchesContext _ _ _) rfl

def KeyRun (c : ExternalCalls) (g : ExternalGas) (src : Bytes) (W : ExecEnv)
    (code : List UInt8) : Prop :=
  W.callvalue = 0 ∧ ∃ t,
    Source.Key.Runs c g src (fresh W Bytes.empty) .halt t ∧ t.halted = some (.ret,code)

def PairRun (c : ExternalCalls) (g : ExternalGas) (files : Bytes × Bytes)
    (W : ExecEnv) (addr : U256) (args : Bytes) (world : ExecEnv) (res : Result) : Prop :=
  ∃ code, KeyRun c g files.2 W code ∧ world = attached W addr code ∧
    Run c g files.1 world args res

theorem key_iff (h : Source.Key.check src vk = true) (hc : c.Functional) (hg : g.Functional) :
    KeyRun c g src W code ↔ W.callvalue = 0 ∧ code = vk.runtimeBytes.data.toList := by
  constructor
  · rintro ⟨hw,t,hr,he⟩
    have ht := ((Source.Key.runs_iff h hc hg _ _ _).mp hr).2.2
    rw [he] at ht
    exact ⟨hw,(Prod.mk.inj (Option.some.inj ht)).2⟩
  · rintro ⟨hw,rfl⟩
    exact ⟨hw,_,Source.Key.runs h _,Source.Key.deposited _ _⟩

theorem pair_run_iff (h : Source.Key.check files.2 out.out.plan.vk = true)
    (hc : c.Functional) (hg : g.Functional) :
    PairRun c g files W addr args world res ↔ W.callvalue = 0 ∧
      world = (context out W addr).world ∧ Run c g files.1 world args res := by
  constructor
  · rintro ⟨code,hk,he,hr⟩
    obtain ⟨hw,rfl⟩ := (key_iff h hc hg).mp hk
    exact ⟨hw,he,hr⟩
  · rintro ⟨hw,he,hr⟩
    exact ⟨_,(key_iff h hc hg).mpr ⟨hw,rfl⟩,he,hr⟩

#assert_axioms runtime_guard [propext, Classical.choice, Quot.sound] native []
#assert_axioms attached_wf [propext, Quot.sound] native []
#assert_axioms pair_run_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
