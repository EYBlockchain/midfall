import Midfall.Compiler.Coverage.SyntaxEvalSpelled
import Midfall.Compiler.Coverage.SyntaxExcludeBody
import Midfall.Compiler.Evaluator.Generate

/-! Parse the exact evaluator and compare its entire inlined body, including all helper definitions. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Eval

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (cAddr)
open Evaluator
open Scope.Grammar (body statement declaration braces)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {l : Vm.Plan} {ext : QuotientExternal} {o : CertOut} {q : PlannedQuotient}
  {a : Window} {d : Ports} {c : PartialCtx}

open Scope.Grammar (Spelled)
open Parity (Token)
open Typing (Reserved)
variable {ts : List Token} {v : Parsed} {src : Bytes} {expected : Body}

theorem reader (h : Spelled src v.tokens ts) (hc : Scope.clean v.constants v.raw = true) :
    Evaluator.parse src = some v := by
  have hv := Scope.clean_sound hc
  have hu : ∀ p ∈ v.constants, Parse.Name p.1 :=
    fun p hp => Parse.name_of_safe (hv.table.2 _ hp).1
  have eq : v.tokens = Source.start contractName ++ (v.constants.flatMap declaration ++
      (introTokens ++ (braces (body v.raw) ++ ["}","}"]))) := by
    simp only [Parsed.tokens,Parsed.members,List.append_assoc]
  have hu' := Parse.uints hu (introTokens ++ (braces (body v.raw) ++ ["}","}"]))
    (Parse.NoStart.cons (by decide : "fallback" ≠ "uint256"))
  rw [Evaluator.parse,h.original.2,eq]
  simp only [Option.bind_eq_bind,Option.bind_some,Parse.eat_prefix,hu',
    (Parse.resolved hv.toResolved).readBlock]
  rfl

def Distinct (b : Body) := ∀ x, Reserved x → x ∉ body b

theorem unambiguous (hc : contractName ∉ v.constants.map Prod.fst)
    (hn : Distinct v.raw) (hs : BeforeFallback ts) : v.Unambiguous ts := by
  have hd : contractName ∉ v.constants.flatMap declaration := by
    intro h
    obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp h
    have he : contractName ≠ p.1 := fun e => hc (List.mem_map.mpr ⟨p,hp,e.symm⟩)
    have ht : contractName ≠ toString p.2 := Reserved.number (Or.inr rfl) _
    simp only [declaration,List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with h | h | h | h | h | h | h
    · exact (by decide : contractName ≠ "uint256") h
    · exact (by decide : contractName ≠ "internal") h
    · exact (by decide : contractName ≠ "constant") h
    · exact he h
    · exact (by decide : contractName ≠ "=") h
    · exact ht h
    · exact (by decide : contractName ≠ ";") h
  refine ⟨?_,hn _ (Or.inl rfl),hs⟩
  have hb : contractName ∉ braces (body v.raw) := Reserved.braces (Or.inr rfl) (hn _ (Or.inr rfl))
  simp only [Parsed.members,List.mem_append,not_or]
  exact ⟨⟨⟨hd,by decide +kernel⟩,hb⟩,by decide +kernel⟩

theorem compare_source (h : Spelled src v.tokens ts) (hc : Scope.clean v.constants v.raw = true)
    (ht : contractName ∉ v.constants.map Prod.fst)
    (hn : Distinct v.raw) (hs : BeforeFallback ts) (he : v.body = expected) :
    checkSource src expected = true := by
  rw [checkSource,reader h hc,Parity.lex_iff.mpr h.scanned]
  simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Parity.body_iff]
  exact ⟨⟨⟨hc,h.stream,unambiguous ht hn hs⟩,h.exact⟩,he⟩

#assert_axioms reader [propext, Classical.choice, Quot.sound] native []
#assert_axioms unambiguous [propext, Classical.choice, Quot.sound] native []
#assert_axioms compare_source [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
