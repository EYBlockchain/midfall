import Midfall.Compiler.Decider.Deployment

/-! Provisioning the optional evaluator image and a separate VK account. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle viewOf At Exact top front mainBlock fresh Yes No invalid returns)
open YulSemantics (FunEnv VEnv ExecStmts Outcome)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Source (Body Verifier)
variable [DecidableEq G₂] {b : Bundle} {fuel : Nat} {target : Target} {z : Variant}
  {files : Files} {job : Build} {v : Verifier} {addr : U256} {qe : Option U256}
  {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t : EvmState} {W : ExecEnv} {o : Obs} {p : Shell.Pin}
open Release (BackendLaws)
variable {C : Context} {q : U256} {src : Bytes}
open Solidity (Bounds buildSelector authorizedSelector)
open Direct (word)
open Midfall.Lowering.Stage (Decoded)
open Scope.Lookup (KeyBody KeyInit KeyRun)
open Solidity.Interface (keyOutput)
open Constructor (attached)
variable {args : Bytes} {code : List UInt8} {res : Deploy.Result}
  {exit : Outcome} {world : ExecEnv}

/-- None for inline evaluators. For an external evaluator this is its
address and the actual runtime image used by EXTCODESIZE and EXTCODEHASH.
The evaluator's *source* is always taken from the supplied files. -/
abbrev Site := Option (U256 × Bytes)

namespace Site

def account (site : Site) := site.map Prod.fst

def pin (site : Site) : Shell.Pin :=
  site.map fun e => (e.2.size,keccak256 e.2)

def put (site : Site) (W : ExecEnv) : ExecEnv :=
  match site with
  | none => W
  | some (q,code) => attached W q code.data.toList

def context (site : Site) (out : CertOut) (W : ExecEnv) (addr : U256) : Context :=
  ⟨attached (put site W) addr out.out.plan.vk.runtimeBytes.data.toList,addr,account site⟩

def Ready (site : Site) (addr : U256) : Prop :=
  ∀ q code, site = some (q,code) →
    q.toNat < 2^160 ∧ accountKey addr ≠ accountKey q ∧ Evaluator.Separate q ∧ code.size ≠ 0

variable {site : Site}

theorem value (site : Site) (W : ExecEnv) : (put site W).callvalue = W.callvalue := by
  rcases site with _ | ⟨q,code⟩
  · rfl
  · exact Constructor.attached_value ..

theorem Ready.address (h : Ready site addr) (hq : account site = some q) :
    q.toNat < 2^160 ∧ accountKey addr ≠ accountKey q ∧ Evaluator.Separate q := by
  obtain ⟨⟨q,code⟩,he,rfl⟩ := Option.map_eq_some_iff.mp hq
  have t := h _ _ he
  exact ⟨t.1,t.2.1,t.2.2.1⟩

theorem Ready.accepted (h : Ready site addr) (out : CertOut) (W : ExecEnv) :
    Deploy.Accepted (pin site) (fresh (context site out W addr).world Bytes.empty).env
      (account site) := by
  cases site with
  | none => trivial
  | some e =>
    rcases e with ⟨q,code⟩
    have good := h q code rfl
    let env := (fresh (context (some (q,code)) out W addr).world Bytes.empty).env
    have hk : env.extCodeOf q = code.data.toList := by
      change (attached (attached W q code.data.toList) addr _).extCodeOf q = _
      rw [Constructor.attached_other (Ne.symm good.2.1),Constructor.attached_code]
    have hn : (env.extCodeOf q).length ≠ 0 := by
      rw [hk,Array.length_toList]
      exact good.2.2.2
    change Evaluator.Pinned (code.size,keccak256 code) env q
    constructor
    · rw [hk,Array.length_toList]
      rfl
    · rw [VkClean.projectedCodeHash_eq_keccak _ _ hn,hk,
        show env.keccakOf = Bridge.hashOfBytes keccak256 from rfl]
      simp [Bridge.hashOfBytes]

theorem Ready.installed (h : Ready site addr) (hp : p = pin site)
    (out : CertOut) (W : ExecEnv) : Installed out p (context site out W addr) := by
  subst p
  exact ⟨Constructor.attached_code ..,h.accepted out W,
    fun _ hq => (h.address hq).2.1,fun _ hq => (h.address hq).2.2⟩

theorem inline (addr : U256) : Ready none addr := by
  rintro q code h
  cases h

end Site


#assert_axioms Site.value [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.Ready.address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.Ready.accepted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.Ready.installed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Site.inline [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
