import Midfall.Compiler.Constructor.Key

/-!
Exact pair outcome on a real verifier file and its VK file.
The raw theorem includes arbitrary constructor bytes, with a
simpler installation theorem for all canonical addresses and any
suffix that keeps the probe allocation clear of scratch.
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


theorem paired_raw (hk : Source.Key.check files.2 out.out.plan.vk = true)
    (hv : validate gi files.1 = true) (hc : Honest gi product) (hg : g.Functional) :
    PairRun (callsOf product) g files W addr args world res ↔
      W.callvalue = 0 ∧ world = (context out W addr).world ∧
      evaluate files.1 world args = some res := by
  rw [pair_run_iff hk (PointCheck.calls_functional _) hg,run_iff hv hc hg]

theorem installed_key (hp : Source.verifier src = some v) (hpin : Source.pins out v)
    (hv : validate gi src = true) (hc : Honest gi product) (hg : g.Functional)
    (hw : W.callvalue = 0) (hd : decode args = some addr) (hs : args.size ≤ 3936) :
    Run (callsOf product) g src (context out W addr).world args res ↔
      res = .installed addr out.out.model.buildId := by
  have ha : admit (context out W addr).world args = .ok addr :=
    admit_iff.mpr ⟨(context_value _ _ _).trans hw,by unfold allocation;omega,hd⟩
  have he : word v.head.buildId = out.out.model.buildId := by
    rw [hpin.2.2.2.1]
    simp [word]
  rw [actual hp ((validate_iff hp).mp hv) hc hg ha hs,bind,
    ite_eq_left (guard_key hpin),he]

theorem paired_args (hk : Source.Key.check files.2 out.out.plan.vk = true)
    (hp : Source.verifier files.1 = some v) (hpin : Source.pins out v)
    (hv : validate gi files.1 = true) (hc : Honest gi product) (hg : g.Functional)
    (hd : decode args = some addr) (hs : args.size ≤ 3936) :
    PairRun (callsOf product) g files W addr args world res ↔
      W.callvalue = 0 ∧ world = (context out W addr).world ∧
      res = .installed addr out.out.model.buildId := by
  rw [pair_run_iff hk (PointCheck.calls_functional _) hg]
  constructor
  · rintro ⟨hw,rfl,hr⟩
    exact ⟨hw,rfl,(installed_key hp hpin hv hc hg hw hd hs).mp hr⟩
  · rintro ⟨hw,rfl,hr⟩
    exact ⟨hw,rfl,(installed_key hp hpin hv hc hg hw hd hs).mpr hr⟩

theorem paired_suffix (hk : Source.Key.check files.2 out.out.plan.vk = true)
    (hp : Source.verifier files.1 = some v) (hpin : Source.pins out v)
    (hv : validate gi files.1 = true) (hc : Honest gi product) (hg : g.Functional)
    (ha : addr.toNat < 2^160) (hs : suffix.size ≤ 3904) :
    PairRun (callsOf product) g files W addr (wordToBytesBE addr ++ suffix) world res ↔
      W.callvalue = 0 ∧ world = (context out W addr).world ∧
      res = .installed addr out.out.model.buildId :=
  paired_args hk hp hpin hv hc hg (by rw [decode_suffix,ite_eq_left ha])
    (by rw [ByteArray.size_append,wordToBytesBE_size];omega)

theorem paired_canonical (hk : Source.Key.check files.2 out.out.plan.vk = true)
    (hp : Source.verifier files.1 = some v) (hpin : Source.pins out v)
    (hv : validate gi files.1 = true) (hc : Honest gi product) (hg : g.Functional)
    (ha : addr.toNat < 2^160) :
    PairRun (callsOf product) g files W addr (wordToBytesBE addr) world res ↔
      W.callvalue = 0 ∧ world = (context out W addr).world ∧
      res = .installed addr out.out.model.buildId :=
  paired_args hk hp hpin hv hc hg (canonical ha) (by rw [wordToBytesBE_size];decide)

#assert_axioms paired_raw [propext, Classical.choice, Quot.sound] native []
#assert_axioms paired_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms paired_canonical [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Constructor
