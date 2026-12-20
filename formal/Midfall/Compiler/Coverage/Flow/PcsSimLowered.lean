import Midfall.Compiler.Coverage.Flow.PcsSimMemoryQvm

/-! Recover PCS reservation from the actual successful lowering in every supported generator path. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 450000

noncomputable section

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}


namespace Flow.PcsSim

open Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator

variable {n : Nat} {rel : Arithmetic.Candidate} {m : ConstraintSystemMeta} {δ : Fr r}
  {c : ConstraintSystem (Fr r)} {enc : Option Generator.AccumulatorEncoding}
  {l : Vm.Plan} {vk : Halo2VerifyingKey} {vp : Ptr} {mem : VerifierMemoryLayout}
  {o : CertOut} {typed : Bool} {gs : Direct.Gates} {db : Direct.Build}
  {gc : GeneratorConfig}

theorem lowered {ar : Solidity.Artifact} (h : Decider.Lowered gi ar) :
    Sized ar.output.out.plan := by
  cases h with
  | @qvm o g =>
    change Sized o.out.plan
    cases g with
    | relative g =>
      have ok := g.run
      unfold Arithmetic.generate Arithmetic.buildVM at ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨l,hl,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      split at ok
      · cases ok
        exact relative_pcs hl
      · cases ok
    | original g =>
      obtain ⟨_,_,_,_,_,ok⟩ := generate_spec g
      unfold generateAll at ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨l,hl,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
      split at ok
      · have he : l = o.out.plan := congrArg GenOut.plan (Except.ok.inj ok)
        rw [←he]
        exact original_pcs hl
      · cases ok
  | direct g _ _ =>
    obtain ⟨typed,ok⟩ := g.built
    unfold Direct.generate at ok
    split at ok
    · contradiction
    · cases hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList with
      | none => simp only [hg] at ok; contradiction
      | some gs =>
        simp only [hg] at ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨⟨_,_⟩,hl,ok⟩ := Certified.cert_except_bind_ok ok
        obtain ⟨_,_,ok⟩ := Certified.cert_except_bind_ok ok
        split at ok
        · cases ok
          exact direct_pcs hl
        · cases ok

#assert_axioms lowered [propext, Classical.choice, Quot.sound] native []
end Flow.PcsSim

end

end Midfall.CheckedGenerator.Coverage
