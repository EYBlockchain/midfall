import Midfall.Compiler.Coverage.Vm.DirectEvaluation

/-! The decimal-indexed gate names are local identifiers and can never shadow a verifier binding, a protected word, or an EVM builtin. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage.Tuned.Lexical
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open YulSemantics.EVM
open Scope (Ctx Names S Prototypes Signature prototypes expressionAllowance)
open Backend
open Syntax.Typing
open Source (Body)
open Direct (Build Layout Write num)
open Optimized.Emit (Stats Generated identityName letOne assign plus mul load put add modulusAt
    eachWord zeroWords powerHelper sumHelper argumentDecl clear powers finish)
open Syntax.Access (OptimizerInput)

variable {db : Build} {k : Bool} {st : Stats} {g : Generated} {es : List Scope.E}
  {l : Vm.Plan} {D : Direct.Structured.Bindings} {O : Direct.Structured.Output}
  {fs pre tail code : Body} {s : S} {γ δ : Ctx} {φ : Prototypes} {op : YulSemantics.EVM.Op}
  {p q r n i j d m : Nat} {e x y z : Scope.E} {w u : String} {ps rs vs xs ys : Names}
  {rows : Direct.Gates} {row : Direct.Identity FrR} {label : Option Nat}

open Syntax.Constants (Distinct series series_front)

theorem no_builtin (h : (w.front == 'q') = true) : YulSemantics.EVM.parse w = none := by
  unfold YulSemantics.EVM.parse
  split
  all_goals first | rfl | exact (Bool.false_ne_true h).elim

theorem digits (i : Nat) (c : Char) (hc : c ∈ (toString i).toList) :
    c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_') := by
  rw [Text.decimal_chars] at hc
  let good := fun c : Char => decide (c.toNat < 128 ∧ (c.isAlphanum = true ∨ c = '_'))
  have hd (d : Nat) (hl : d < 10) : good d.digitChar = true := by
    interval_cases d <;> decide
  exact of_decide_eq_true (ConstText.toDigits_chars (by decide) good hd i c hc)

theorem gate_word (i : Nat) : Scope.Grammar.Word (identityName i) := by
  have hw : Scope.Grammar.Word "qo_identity_" := by decide +kernel
  change Scope.Grammar.Word (series "qo_identity_" i)
  refine ⟨?_,by rw [series_front hw]; exact hw.2.1,?_⟩
  · intro h
    exact hw.1 (String.append_eq_empty_iff.mp h).1
  · intro c hc
    rw [series,String.toList_append] at hc
    exact (List.mem_append.mp hc).elim (hw.2.2 _) (digits i c)

theorem gate_name (i : Nat) : Name (identityName i) := by
  let reserved := ["let","if","for","switch","case","default","function","break","continue",
      "leave","true","false"]
  have hw := gate_word i
  have hd : Distinct "qo_identity_" Scope.forbidden := by decide +kernel
  have hr : Distinct "qo_identity_" reserved := by decide +kernel
  refine ⟨?_,hw.2.2,fun hx => hd.excludes hx i rfl,?_⟩
  · rw [Text.identTok]
    simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Bool.or_eq_true,beq_iff_eq]
    refine ⟨⟨⟨Bool.eq_false_iff.mpr (fun e => hw.1 (String.isEmpty_iff.mp e)),hw.2.1⟩,
      fun c hc => .inl (.inl (hw.2.2 _ hc).2)⟩,?_⟩
    exact Bool.eq_false_iff.mpr fun he => hr.excludes (List.contains_iff_mem.mp he) i rfl
  · apply no_builtin
    change ((series "qo_identity_" i).front == 'q') = true
    rw [series_front (by decide +kernel)]
    rfl

theorem gate_atom (i : Nat) : atom (identityName i) = true := by
  unfold atom Flow.lower
  change (("qo_identity_" ++ toString i).toList.head?.any Char.isLower || _) = true
  rw [String.toList_append]
  rfl

theorem gate_fresh (i : Nat) : identityName i ∉ optimizerScope.used := by
  have h : Distinct "qo_identity_" optimizerScope.used := by decide +kernel
  exact fun hi => h.excludes hi i rfl

#assert_axioms no_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms digits [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_name [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_atom [propext, Classical.choice, Quot.sound] native []
#assert_axioms gate_fresh [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Lexical
