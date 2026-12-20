import Midfall.Compiler.Coverage.SyntaxPreamble

/-! Checked lexical entry points. The address is a Solidity local, with a synthetic Yul let only in the compatibility body. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000


open Source (Header Verifier bindVk)
open Midfall.LoweringV2 (mainGuardBlock)
variable {p : Decider.Shell.Pin} {cs : Table} {hdr : Header} {b : Body}
  {c : Bool} {extra : Prototypes} {q : Constructor.Layout}

structure Outer (cs : Table) (p : Decider.Shell.Pin) (c : Bool)
    (extra : Prototypes) (b : Body) : Prop where
  optional : Optional extra
  signature : prototypes b = funcs c extra
  main : Chunk (frame cs p c extra []) b

theorem Outer.checked (o : Outer cs p c extra b)
    (h : Supply common cs) (hc : Scope.Constants cs) :
    checkedInline cs (Decider.Shell.locals p) b = true := by
  apply Chunk.checked hc
  · cases p with
    | none => exact Or.inr (.inl rfl)
    | some => exact Or.inr (.inr rfl)
  · rw [o.signature]
    exact fresh_funcs h p c o.optional
  · rw [enter_eq o.signature]
    exact o.main

theorem Outer.joined (o : Outer cs none c extra b) (h : Supply common cs) :
    Source.cutSafe cs (Envelope.abi ++ bindVk 0 ++ b) = true ∧
      Inline.inlineExhaustedAt Inline.inlineFuel cs (Envelope.abi ++ bindVk 0 ++ b) = false := by
  constructor
  · apply cut h
    rw [List.flatMap_append]
    exact Local.append (by decide +kernel) o.main.safe
  · rw [Inline.inlineExhaustedAt,show Inline.inlineFuel = 63 + 1 from rfl,exhausted_append]
    exact Bool.or_eq_false_iff.mpr ⟨rfl,o.main.exhaustion (sh := ["vk"]) rfl⟩

theorem Outer.shell (o : Outer hdr.constants p c extra (mainGuardBlock ++ b))
    (h : Supply common hdr.constants) (hc : Scope.Constants hdr.constants) (hq : q.Fits) :
    Decider.Shell.wellScoped p (Envelope.shell hdr q b) = true := by
  simp only [Decider.Shell.wellScoped,Bool.and_eq_true]
  exact ⟨⟨smoke h hc hq,first_check h hc⟩,o.checked h hc⟩

theorem Outer.base (o : Outer hdr.constants none c extra (mainGuardBlock ++ b))
    (h : Supply common hdr.constants) (hc : Scope.Constants hdr.constants) (hq : q.Fits) :
    Source.wellScoped (Envelope.shell hdr q b) = true := by
  obtain ⟨hs,he⟩ := o.joined h
  simp only [Source.wellScoped,Bool.and_eq_true,Bool.not_eq_true']
  exact ⟨⟨⟨⟨hs,smoke h hc hq⟩,first_check h hc⟩,o.checked h hc⟩,he⟩

#assert_axioms Outer.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.joined [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.shell [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.base [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
