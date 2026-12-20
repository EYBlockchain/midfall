import Midfall.Compiler.Coverage.SyntaxEvalBounds
import Midfall.Compiler.Coverage.SyntaxAgree
import Midfall.Compiler.Evaluator.Generate

/-! Recover lexical scoping of the evaluator, including function hoisting across both size checks. -/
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

open Typing
variable {p : QuotientProgram} {replies : Qvm.Replies} {n : Nat}

theorem Layout.assigned (h : Layout l ext) : Supply labels (constants l ext) :=
  Supply.of_scope h.scope (by rw [map_labels]; decide +kernel) (by rw [map_labels])

def site (cs : Table) (xs : Names) : Ctx :=
  ⟨cs,Qvm.signatures,xs,[],false,false,false⟩

theorem at_site {cs : Table} {xs a : Names} {γ : Ctx} (hs : Supply a cs)
    (hl : Local xs) (hv : γ.vars = xs) (hf : γ.functions = Qvm.signatures)
    (h0 : γ.inFun = false) (h1 : γ.inLoop = false) (h2 : γ.inInit = false) :
    Bridge a γ (site cs xs) := by
  refine ⟨hs,hl,by rw [hv];exact fun _ => id,?_,by rw [hf];exact fun _ _ => id,
    h0.symm,h1.symm,h2.symm⟩
  intro x hx
  simp only [site,Ctx.used,List.mem_append,List.not_mem_nil,or_false,hv,hf]
  exact fun hy => Or.inl (Or.imp_left Or.inl (hy.resolve_right (hs.disjoint x hx)))

theorem Layout.entry (h : Layout l ext) (hd : d.Fits) (ha : d.Contains a) :
    Chunk (site (constants l ext) []) (introBody a) :=
  Chunk.of_seq (at_site h.assigned rfl rfl rfl rfl rfl rfl) (intro_typing hd ha)

theorem Layout.core (h : Layout l ext) (hc : Qvm.Certificate c p replies) :
    Chunk (site (constants l ext) ["r"]) (Solidity.vmNumerator c) :=
  Chunk.of_seq (at_site h.supply rfl rfl rfl rfl rfl rfl)
    (Qvm.program_ok hc.active hc.bounds hc.valid hc.pow)

theorem Layout.final (h : Layout l ext) (hn : n < 2^256) :
    Chunk (site (constants l ext) ["r"]) (emitFinish n) :=
  Chunk.of_seq (at_site h.assigned rfl rfl rfl rfl rfl rfl) (finish_typing hn)

theorem Layout.clean (h : Layout l ext) (hd : d.Fits) (ha : d.Contains a)
    (hc : Qvm.Certificate c p replies) (hn : n < 2^256) :
    Scope.clean (constants l ext) (raw a c n) = true := by
  have hp := Qvm.parsed hc.active hc.bounds hc.valid hc.pow
  have hs : prototypes (raw a c n) = Qvm.signatures := by
    rw [raw,prototypes_append,prototypes_append,(intro_decl a).2,hp,Qvm.program_sig,finish_decl,
      List.nil_append,List.append_nil]
  apply Chunk.checked h.scope (Or.inl rfl)
  · rw [hs]
    suffices (Ctx.root (constants l ext) []).Fresh ["q_program_fail"] from this
    refine ⟨by decide,fun x hx => ?_⟩
    have e : x = "q_program_fail" := List.mem_singleton.mp hx
    subst x
    refine ⟨(name_iff _).mp (by decide +kernel),?_⟩
    simp only [Ctx.root,Ctx.used,map_labels]
    decide +kernel
  · rw [Ctx.enter,hs]
    change Chunk (site (constants l ext) []) _
    rw [raw]
    apply Chunk.append
    · apply Chunk.append (h.entry hd ha)
      rw [declared_after,(intro_decl a).1]
      exact h.core hc
    · rw [afterAll_append,after_none _ (show declared (Solidity.vmNumerator c) = [] by
        rw [hp,Qvm.program_decl]),declared_after,(intro_decl a).1]
      exact h.final hn

theorem distinct (hd : d.Fits) (ha : d.Contains a)
    (hc : Qvm.Certificate c p replies) (hn : n < 2^256) : Distinct (raw a c n) := by
  intro x hx
  have h1 : x ∉ labels := by rcases hx with rfl | rfl <;> decide +kernel
  have h2 : x ∉ Qvm.names := by rcases hx with rfl | rfl <;> decide +kernel
  have e : Kept x before := by
    rcases hx with rfl | rfl <;> constructor <;> decide +kernel
  have m : Kept x Qvm.root := by
    rcases hx with rfl | rfl <;> constructor <;> decide +kernel
  have f : Kept x after := by
    rcases hx with rfl | rfl <;> constructor <;> decide +kernel
  rw [raw,Envelope.body_append,Envelope.body_append]
  simp only [List.mem_append,not_or]
  exact ⟨⟨(hx.seq h1 (hx.excludes h1 63) e (intro_typing hd ha)).1,
    (hx.seq h2 (hx.excludes h2 63) m (Qvm.program_ok hc.active hc.bounds hc.valid hc.pow)).1⟩,
    (hx.seq h1 (hx.excludes h1 63) f (finish_typing hn)).1⟩

#assert_axioms Layout.clean [propext, Classical.choice, Quot.sound] native []
#assert_axioms distinct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
