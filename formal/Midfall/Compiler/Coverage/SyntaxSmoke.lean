import Midfall.Compiler.Coverage.SyntaxPackage
import Midfall.Compiler.Coverage.Flow.Closing

/-! Raw constructor AST, preserving every Solidity constant reference. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Smoke
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider (Accepted Lowered)
open Constants

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Constructor (Probe Expr Stmt addr reject Test clear write copy put)
open Source (Body Table Verifier)
open Direct (num)
open Flow (Upper Closing)
open Inline (inlineScan inlineContractConstants inlineStmtStep boundOf inExpr)
open YulSemantics.EVM
open Backend
abbrev ModelSize := Constructor.Layout

def gas : Probe → Expr
  | .inverse => .var "MODEXP_GAS"
  | .addZero | .addGen => .var "G1ADD_GAS"
  | .scaleGen => .var "G1MSM_GAS_1PAIR"
  | .subgroup => num 200000
  | .wide => .var "G1MSM_GAS_SMOKE"
  | .cancel | .twice | .identity => .var "PAIRING_GAS_2PAIR"

def condTest (p : Probe) (t : Test) : Expr :=
  match p with
  | .inverse =>
    .builtin .iszero [.builtin .eq [
      .builtin .mulmod [.builtin .mload [.var "scratch"],num 2,.var "FR_MODULUS"], num 1]]
  | _ => t.emit

def call (q : ModelSize) (p : Probe) : Expr :=
  .builtin .staticcall [gas p,num p.target,.var p.src,num (p.length q),
    addr p.out,num p.size]

def code (q : ModelSize) (p : Probe) : Body :=
  match p.test with
  | none => [.cond (call q p) reject]
  | some t =>
    [.cond (.builtin .iszero [call q p]) reject,
     .cond p.sizeCheck reject,.cond (condTest p t) reject]

def first : Body :=
  [.cond (.builtin .gt [.builtin .mload [num 64],num 4096])
      [.exprStmt (.builtin .mstore [num 0,.builtin .shl [num 224,.var "ERR_MEMORY_LAYOUT_VIOLATED"]]),
       .exprStmt (.builtin .revert [num 0,num 4])],
   .letDecl ["scratch"] (some (num 4096)),
   .exprStmt (.builtin .mstore [addr none,num 0x1234]),
   copy 32 none 32,
   .cond (Test.iszero (.eq (.read (some 32)) (.lit 0x1234))).emit reject]

def inverse (q : ModelSize) : Body :=
  write [32,32,32,2] 0 ++
    [put 4 (.builtin .sub [.var "FR_MODULUS",num 2]),put 5 (.var "FR_MODULUS")] ++ code q .inverse

def addition (q : ModelSize) : Body :=
  [clear "scratch" 24] ++ code q .addZero ++
    write katG1GenWords 0 ++ [copy 128 none 128] ++ code q .addGen

def scalar (q : ModelSize) : Body :=
  write (katG1GenWords ++ [2]) 0 ++ code q .scaleGen ++
    write (katOffSubgroupWords ++ [1]) 0 ++ code q .subgroup

def pairing (q : ModelSize) : Body :=
  write (katG1GenWords ++ katG2GenWords ++ katG1NegWords) 0 ++
    [copy 512 (some 128) 256] ++ code q .cancel ++
    write (katG1GenWords.drop 2) 14 ++ code q .twice

def large (q : ModelSize) : Body :=
  [clear "scratch" 24,.letDecl ["msm_scratch"] (some (num q.wide)),
    clear "msm_scratch" q.words] ++ code q .wide ++ code q .identity

def raw (q : ModelSize) : Body :=
  first ++ inverse q ++ addition q ++ scalar q ++ pairing q ++ large q

structure Names (cs : Table) (q : ModelSize) : Prop where
  upper : Upper cs
  error : cs.lookup "ERR_MEMORY_LAYOUT_VIOLATED" = some 0xc9888d23
  fr : cs.lookup "FR_MODULUS" = some r
  inv : cs.lookup "MODEXP_GAS" = some Yul.modexpGasScheduled
  add : cs.lookup "G1ADD_GAS" = some Yul.g1AddGasScheduled
  msm : cs.lookup "G1MSM_GAS_1PAIR" = some Yul.g1MsmOnePairGasScheduled
  wide : cs.lookup "G1MSM_GAS_SMOKE" = some (Yul.g1MsmGasPairs q.pairs)
  pair : cs.lookup "PAIRING_GAS_2PAIR" = some Yul.pairingTwoPairGasScheduled

variable {q : ModelSize} {cs : Table}

theorem names {pv : PlanView} {m : Model} (ar : Artifact)
    (p : Solidity.Parameters pv m ar.extra)
    (ht : m.templateConstants = templateConstantsDefault)
    (h : m.constructorG1msmSmokeGas = Yul.g1MsmGasPairs q.pairs) :
    Names (constTableOf m) q := by
  refine ⟨Flow.upper p,?_,?_,?_,?_,?_,?_,?_⟩
  · exact Flow.get_shared p (by decide +kernel) (by kernel_rfl)
  · exact Flow.get_shared p (by decide +kernel) (by kernel_rfl)
  · refine Eq.trans (Flow.get_shared (v := m.templateConstants.gas.modexp) p
      (by decide +kernel) (by kernel_rfl)) ?_
    rw [ht]; rfl
  · refine Eq.trans (Flow.get_shared (v := m.templateConstants.gas.g1add) p
      (by decide +kernel) (by kernel_rfl)) ?_
    rw [ht]; rfl
  · refine Eq.trans (Flow.get_shared (v := m.templateConstants.gas.g1msmOnePair) p
      (by decide +kernel) (by kernel_rfl)) ?_
    rw [ht]; rfl
  · rw [←h]
    exact Flow.get_shared p (by decide +kernel) (by kernel_rfl)
  · refine Eq.trans (Flow.get_shared (v := m.templateConstants.gas.pairingTwoPair) p
      (by decide +kernel) (by kernel_rfl)) ?_
    rw [ht]; rfl


theorem recover (q : ModelSize) : Constructor.recover (Constructor.program q) = some q := by
  change some (Constructor.Layout.mk q.wide (32*(5*q.pairs)/160)) = some q
  rw [show 32*(5*q.pairs)/160 = q.pairs by omega]

omit [DecidableEq G₂] in
theorem check {v : Verifier} (ha : Constructor.Aligned gi) (hf : q.Fits)
    (hv : v.smoke = Constructor.program q) : Constructor.check gi v = true := by
  simp only [Constructor.check,hv,recover,Lex.eq_body,Bool.and_true,decide_eq_true_eq]
  exact ⟨hf,ha⟩


def size (m : Model) : ModelSize :=
  ⟨m.memory.constructorG1msmSmokeScratchMptr,m.constructorG1msmSmokeInputBytes / 160⟩

structure Printed (ctx : PartialCtx) (q : ModelSize) : Prop where
  tc : ctx.templateConstants = templateConstantsDefault
  small : ctx.memory.constructorSmokeScratchMptr = 4096
  wide : ctx.memory.constructorG1msmSmokeScratchMptr = q.wide
  bytes : ctx.constructorG1msmSmokeInputBytes = q.width
  fits : q.Fits

private theorem cost {m : Model} (h : constructorG1msmSmokeGasOf
    m.constructorG1msmSmokeInputBytes = .ok m.constructorG1msmSmokeGas) :
    m.constructorG1msmSmokeGas = Yul.g1MsmGasPairs (size m).pairs ∧
    m.constructorG1msmSmokeInputBytes = (size m).width ∧ 0 < (size m).pairs := by
  unfold constructorG1msmSmokeGasOf at h
  split at h
  · cases h
  · rename_i hm
    have hmod : m.constructorG1msmSmokeInputBytes % 160 = 0 := by
      rw [←show Generator.g1MsmPairBytes = 160 by rfl]
      simpa using hm
    unfold g1msmGas at h
    split at h
    · cases h
    · rename_i hn
      refine ⟨(Except.ok.inj h).symm,?_,Nat.pos_of_ne_zero (fun he => hn (beq_iff_eq.mpr he))⟩
      change _ = 32 * (5 * (m.constructorG1msmSmokeInputBytes / 160))
      omega

omit [DecidableEq G₂] in
theorem profile (p : Published gi ar) (g : Origin z ar.output.out.plan cfg)
    (s : Small z) (c : Reserve cfg) :
    let m := ar.output.out.model
    Printed (partialCtxOfVerifier m) (size m) ∧
      Names (header gi ar).constants (size m) := by
  let m := ar.output.out.model
  have a := p.model
  have hs := Assembly.smoke a
  rw [←Assembly.smokeBytes a] at hs
  obtain ⟨hc,hw,hk⟩ := cost hs
  dsimp only
  rw [p.anchors.table]
  refine ⟨⟨Assembly.template a,?_,rfl,hw,hk,?_,?_,?_⟩,names ar p.params (Assembly.template a) hc⟩
  · change m.memory.constructorSmokeScratchMptr = 4096
    rw [show m.memory = _ from Assembly.memory a,g.memory]
    rfl
  · change 4096 + 800 ≤ m.memory.constructorG1msmSmokeScratchMptr
    rw [show m.memory = _ from Assembly.memory a,(Limits.at_end g).1]
    have h := z.evals_le
    unfold alignUp Flow.Site.edge
    omega
  · rw [←hw]
    change m.memory.constructorG1msmSmokeScratchMptr + m.constructorG1msmSmokeInputBytes ≤ _
    rw [show m.memory = _ from Assembly.memory a,(Limits.at_end g).1,
      show m.constructorG1msmSmokeInputBytes = _ from Assembly.smokeBytes a]
    have := Limits.smoke_bound g s c
    have := s.edge
    unfold alignUp; omega
  · rw [←hc]
    exact Limits.smoke_gas a g s c

#assert_axioms names [propext, Classical.choice, Quot.sound] native []
#assert_axioms recover [propext, Quot.sound] native []
#assert_axioms check [propext, Classical.choice, Quot.sound] native []
#assert_axioms profile [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Smoke
