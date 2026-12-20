import Midfall.Compiler.Constructor.Pair
import Midfall.Compiler.Stamp

/-!
Tie both stamped source strings to one initialized Solidity context.
The exact bytes come from the paired key return, including the leading
INVALID sentinel. Existing runtime and getter theorems consume the
same caller-visible context.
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
variable {out : CertOut} {files : Bytes × Bytes} {world : ExecEnv} {code : List UInt8}
  {vk : Halo2VerifyingKey} {cd : Bytes}


open Midfall.CheckedGenerator.Solidity (Stamped Bundle Mode Context fresh Deployed
  buildSelector authorizedSelector returns viewOf)

variable [DecidableEq G₂] {b : Bundle} {m : Mode}

theorem stamp_key (h : Stamped gi m b) :
    Source.Key.check (b.stamped gi).2 b.base.output.out.plan.vk = true := by
  obtain ⟨_,hsrc⟩ := h.source.source
  exact hsrc.keyOk

theorem raw (h : Stamped gi m b)
    (hv : validate gi (b.stamped gi).1 = true) (hc : Honest gi product) (hg : g.Functional) :
    PairRun (callsOf product) g (b.stamped gi) W addr args world res ↔
      W.callvalue = 0 ∧ world = (context b.base.output W addr).world ∧
      evaluate (b.stamped gi).1 world args = some res :=
  paired_raw (out := b.base.output) (stamp_key h) hv hc hg

theorem exact (h : Stamped gi m b)
    (hv : validate gi (b.stamped gi).1 = true) (hc : Honest gi product) (hg : g.Functional)
    (ha : addr.toNat < 2^160) :
    PairRun (callsOf product) g (b.stamped gi) W addr (wordToBytesBE addr) world res ↔
      W.callvalue = 0 ∧ world = (context b.base.output W addr).world ∧
      res = .installed addr b.base.output.out.model.buildId := by
  obtain ⟨_,hp,hpin,_⟩ := h.emitted
  exact paired_canonical (stamp_key h) hp hpin hv hc hg ha

structure Deployment (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (product : PairingProduct)
    (g : ExternalGas) (W : ExecEnv) (addr : U256) (C : Context) : Prop where
  pair : PairRun (callsOf product) g (b.stamped gi) W addr (wordToBytesBE addr)
    C.world (.installed C.authorized b.base.output.out.model.buildId)
  unique : ∀ world res, PairRun (callsOf product) g (b.stamped gi) W addr (wordToBytesBE addr)
    world res → world = C.world ∧ res = .installed C.authorized b.base.output.out.model.buildId
  authorized : C.authorized = addr
  value : C.world.callvalue = 0
  key : C.Matches b.base.output
  deployed : ∀ cd, Deployed (viewOf gi b.base) C.authorized (fresh C.world cd)
  call : ∀ cd, Runtime.Method cd →
    Solidity.Call (renderOf gi b.base.output) C.authorized cd (fresh C.world cd)
  getters : ∀ cd o,
    (bytesTake cd 0 4 = some buildSelector →
      (Solidity.Run (callsOf product) g (b.stamped gi).1 C cd o ↔
       o = returns (fresh C.world cd) b.base.output.out.model.buildId)) ∧
    (bytesTake cd 0 4 = some authorizedSelector →
      (Solidity.Run (callsOf product) g (b.stamped gi).1 C cd o ↔
       o = returns (fresh C.world cd) C.authorized))

theorem deploy (h : Stamped gi m b) (hv : validate gi (b.stamped gi).1 = true)
    (hc : Honest gi product) (hg : g.Functional) (hw : W.callvalue = 0)
    (ha : addr.toNat < 2^160) :
    Deployment gi b product g W addr (context b.base.output W addr) := by
  let C := context b.base.output W addr
  have hC : C.Matches b.base.output := matchesContext _ _ _
  have h0 : C.world.callvalue = 0 := (context_value _ _ _).trans hw
  refine ⟨(exact h hv hc hg ha).mpr ⟨hw,rfl,rfl⟩,?_,rfl,h0,hC,?_,?_,?_⟩
  · intro world res hr
    exact ((exact h hv hc hg ha).mp hr).2
  · intro cd
    exact context_deployed (out := b.base.output) (W := W) (addr := addr) rfl
  · intro cd hm
    exact Solidity.call_of_context h.toProtected hC hm
  · intro cd o
    obtain ⟨v,hp,hpin,_⟩ := h.emitted
    have hi : word v.head.buildId = b.base.output.out.model.buildId := by
      rw [hpin.2.2.2.1]
      simp [word]
    rw [← hi]
    exact Solidity.getters hp h0

#assert_axioms raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms deploy [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
