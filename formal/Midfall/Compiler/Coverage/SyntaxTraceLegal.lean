import Midfall.Compiler.Coverage.SyntaxTraceEffects

/-! Safety of all actual parser effects follows from the generated site and its independent limits. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Midfall.Assumptions (r)
open Midfall.LoweringV3.TranscriptRows
open Vm.Execution (Code)
variable {σ τ ρ : Parser.Vars} {atom atom' : Parser.Atom} {value : Parser.Val}
  {tm fuel : Nat} {cell : Cell} {env : Funs} {code : Code}
  {res : Parser.Result} {events : List Parser.Effect} {es : List E}


open Midfall.CheckedGenerator.Parser (Slot Effect)
variable {z₀ : Flow.Site}

theorem allowed_public (ps : List Nat) (hl : boundary ≤ p) (hu : p + 32*ps.length ≤ 2^256) :
    ∀ e ∈ Parser.publicWords p ps, Permitted e := by
  induction ps generalizing p with
  | nil => simp [Parser.publicWords]
  | cons x ps ih =>
    rw [Parser.publicWords,List.forall_mem_cons]
    simp only [List.length_cons] at hu
    exact ⟨⟨hl,by omega,trivial⟩,ih (by omega) (by omega)⟩

theorem allowed_preamble (ps : List Nat) (hl : boundary ≤ p) (hu : p+32 ≤ 2^256)
    (ht : boundary + 192 + 32*ps.length ≤ 2^256) :
    ∀ e ∈ Parser.preamble boundary p n ps, Permitted e := by
  rw [Parser.preamble,List.forall_mem_append,List.forall_mem_append]
  refine ⟨⟨?_,allowed_public _ (by omega) ht⟩,by simp [Permitted]⟩
  haveI : Nonempty Effect := ⟨.check []⟩
  simp only [Parser.startWords,List.forall_mem_cons,List.not_mem_nil,false_implies,
    forall_const,and_true,Permitted,Allowed,Load,Range]
  omega

theorem available (hz : z₀.Fits) : AllowedEvents (payload z₀.v z₀.bytes) z₀.events := by
  have hl := z₀.start_bound
  have hu := hz.memory
  have hv := z₀.evals_le
  have ht := z₀.v_le
  have hw := z₀.whole_bound
  unfold Flow.Site.edge Flow.cap at hu
  have hed : z₀.edge ≤ 2^256 := by unfold Flow.Site.edge; omega
  have hhi : z₀.v + 32 ≤ 2^256 := by omega
  have hlow : boundary + z₀.beginN ≤ z₀.v := by change Flow.buf + _ ≤ _; omega
  have hr : ∀ c ∈ Flow.cells z₀.all, boundary ≤ c.1 ∧ c.1+c.2 ≤ 2^256 :=
    fun c hc => by
      obtain ⟨h₁,h₂⟩ := z₀.reserve.bounds c hc
      omega
  have he : ∀ e ∈ z₀.events, Permitted e := by
    rw [Flow.Site.events,List.forall_mem_append,List.forall_mem_append]
    refine ⟨⟨allowed_preamble _ (by omega) hhi ?_,
      allowed_path z₀.path (by omega) hlow hr⟩,by simp [Permitted]⟩
    rw [show z₀.positions.length = z₀.n by simp [Flow.Site.positions,Parser.instanceOffsets]]
    unfold Flow.Site.beginN at hlow
    omega
  exact fun e h => ⟨he e h,z₀.spared e h⟩

#assert_axioms allowed_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms allowed_preamble [propext, Classical.choice, Quot.sound] native []
#assert_axioms available [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
