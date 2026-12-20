import Midfall.Compiler.Optimized.Source

/-! Every optimized release retains the checked Direct plan and both
files are tied to its generated output. Constructor validation and the
raw and constant-substituted assembly comparisons are rerun after the
replacement, for all possible immutable key addresses. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Optimized

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open YulSemantics (Step EvalExpr EvalArgs FunEnv FDecl VEnv ExecStmt ExecStmts hoist lookupFun)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Vm.Execution (Value Values Locals Machine bindings Cells Constants Effects Ready Executes
  Expr Stmt Block Code Opcode modulus)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Midfall.Yul.Bridge (Obs WorldEq)
open Solidity (Bundle Released scope viewOf At Exact Rejects fresh)
open Release (Artifact BackendLaws)
open Direct (Build heap word)
open Direct.Structured (guardText guardBody)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {fuel : Nat} {b : Bundle} {a : Artifact}
  {o : Direct.Product} {fs : Block} {d : Build} {gen : Emit.Generated} {opts : Options}
  {product : PairingProduct} {gas : ExternalGas} {cd : Bytes}


open Midfall.Lowering.GenAst
open Midfall.LoweringV3 (pfxHead preBlock_of_facts)
open Solidity (front_guard firstBlock)
open Source (bindVk)

def Emitted (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) (d : Build) (body : Block) : Prop :=
  ∃ v, Source.verifier a.files.1 = some v ∧ Source.pins a.out v ∧
    v.first = abiGuardBlock a.out.out.model ∧ v.second = main gi a.bundle d body ∧
      ∀ addr, v.body addr = assembly gi a.bundle d body addr

structure Verified (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (opts : Options)
    (a : Artifact) (o : Direct.Product) (fs : Block) (gen : Emit.Generated) : Prop where
  canonical : ∃ ref, Release.compile fuel gi .direct = some ref ∧ ref.bundle = a.bundle
  checked : Released fuel gi .direct a.bundle
  direct : a.bundle.base = .direct o fs
  translated : Emit.translate o.build (constTableOf o.result.out.model) fs opts = some gen
  printed : a.files = files gi a.bundle o.build gen.body
  arithmetic : verify fuel o.build a.bundle.reads a.bundle.pieces gen.body = true
  constructor : Constructor.validate gi a.files.1 = true
  emitted : Emitted gi a o.build gen.body
  scope_ok : Scope.Checked a.files
  permissions : Permissions.Checked a.out.out.plan.vk.runtimeBytes a.files.1

theorem source_ok {body : Block} (h : Released fuel gi .direct a.bundle)
    (ok : matchesSource gi a d body = true) : Emitted gi a d body := by
  unfold matchesSource at ok
  split at ok
  · contradiction
  · rename_i v hp
    simp only [Source.compare, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨pins,first⟩,second⟩,closed⟩ := ok
    have hf := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ first
    have hb := YulSemantics.SyntaxEq.stmtsBeq_eq _ _ closed
    have hi := front_guard h.source.entry (v := v) hf pins.2.2.2.2.1
    refine ⟨v,hp,pins,hf,YulSemantics.SyntaxEq.stmtsBeq_eq _ _ second,?_⟩
    intro addr
    dsimp only [assembly] at hb ⊢
    rw [hi.fuse,hi.1,preBlock_of_facts h.source.entry] at hb ⊢
    simp only [firstBlock,pfxHead,bindVk,List.cons_append,List.nil_append,
      List.cons.injEq,true_and] at hb ⊢
    exact ⟨rfl,hb.2⟩

theorem verified {ref : Artifact} (href : Release.compile fuel gi .direct = some ref)
    (hs : ref.bundle = a.bundle) (hd : ref.bundle.base = .direct o fs)
    (ht : Emit.translate o.build (constTableOf o.result.out.model) fs opts = some gen)
    (hp : a.files = files gi a.bundle o.build gen.body)
    (ok : validate fuel gi a o.build gen.body = true) :
    Verified fuel gi opts a o fs gen := by
  have hr := (Release.released href).1
  rw [hs] at hr hd
  simp only [validate,Bool.and_eq_true] at ok
  exact ⟨⟨ref,href,hs⟩,hr,hd,ht,hp,ok.1.1.1,ok.1.1.2,source_ok hr ok.1.2,Scope.sound ok.2.1,
    Permissions.check_sound ok.2.2⟩

set_option maxRecDepth 8000 in
theorem compile_sound (h : compile fuel gi opts = some a) :
    ∃ o fs gen, Verified fuel gi opts a o fs gen := by
  obtain ⟨ref,href,ho⟩ := Option.bind_eq_some_iff.mp h
  unfold optimize at ho
  split at ho
  · rename_i o fs hd
    obtain ⟨gen,ht,hs⟩ := Option.bind_eq_some_iff.mp ho
    dsimp only at hs
    split at hs
    · rename_i ok
      cases hs
      refine ⟨o,fs,gen,verified href ?_ hd ht ?_ ok⟩
      · simp only [Release.Artifact.withFiles]
      · simp only [Release.Artifact.withFiles]
    · contradiction
  · contradiction

theorem base (h : compile fuel gi opts = some a) :
    ∃ ref, Release.compile fuel gi .direct = some ref ∧ ref.bundle = a.bundle := by
  obtain ⟨_,_,_,v⟩ := compile_sound h
  exact v.canonical

theorem checkFiles_iff {pair : Release.Files} :
    checkFiles fuel gi opts pair = true ↔ ∃ a, compile fuel gi opts = some a ∧ a.files = pair := by
  unfold checkFiles
  cases h : compile fuel gi opts <;> simp

theorem scope_ok (h : compile fuel gi opts = some a) : Scope.Checked a.files := by
  obtain ⟨_,_,_,v⟩ := compile_sound h
  exact v.scope_ok

theorem permissions (h : compile fuel gi opts = some a) :
    Permissions.Checked a.out.out.plan.vk.runtimeBytes a.files.1 := by
  obtain ⟨_,_,_,v⟩ := compile_sound h
  exact v.permissions

theorem checked_scope {pair : Release.Files} (h : checkFiles fuel gi opts pair = true) :
    Scope.Checked pair := by
  obtain ⟨a,ha,rfl⟩ := checkFiles_iff.mp h
  exact scope_ok ha

theorem exact_files {pair : Release.Files} (h : compile fuel gi opts = some a) :
    checkFiles fuel gi opts pair = true ↔ pair = a.files := by
  simp [checkFiles,h,eq_comm]

#assert_axioms permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms scope_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_scope [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms source_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms base [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkFiles_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Optimized

