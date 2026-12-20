import Midfall.Compiler.Coverage.SyntaxTraceRhs

/-! Transfer scalar validation and statically successful cursor checks. -/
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

variable {buf src dst : U256} {parent : Funs}


theorem skip_zero (he : Atom key boundary fs xs h e (.number buf) n) (hn : 1 ≤ n)
    (hu : buf ≠ 0) :
    Exec key boundary fs xs h (.cond (.builtin .iszero [e]) b) (Exact xs h) (n+3) := by
  have ha : Atom key boundary fs xs h (.builtin .iszero [e]) (.number 0) (n+2) :=
    he.unary hn (by simp [operate,Permissions.unary,b2w,show buf ≠ 0#256 from hu]) le_rfl
  intro d hd
  cases d with
  | zero => omega
  | succ d =>
    rw [stage_succ]
    simp only [stage,evalStmt]
    apply (ha d (by omega)).bind
    rintro _ _ ⟨rfl,rfl⟩
    exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem guard_run (hb : Book key fs parent) (hs : Locals m σ xs) (hh : Saved cell h)
    (he : Parser.guardStep σ n e b = some res) :
    Exec key boundary fs xs h (.cond (.builtin .iszero [e]) b) (Finish cell m res.vars)
      (4*n+161) := by
  obtain ⟨value,hv,hg⟩ := Option.bind_eq_some_iff.mp he
  unfold Parser.guardAt at hg
  split at hg
  · split at hg <;> [skip; contradiction]
    rename_i hr
    cases hg
    cases YulSemantics.SyntaxEq.stmtsBeq_eq _ _ hr
    obtain ⟨v,hv,_⟩ := transfer (key := key) (fs := fs) (h := h) hs.agree hv trivial
    apply Exec.weaken (hb.fail.cond Parser.scalarErr
      (Free.one (d := 4*n+128) rfl hv.free (by omega) (by omega)) (by omega)) _ (by omega)
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨hs,hh⟩
  · split at hg <;> [skip; contradiction]
    rename_i hn
    cases hg
    apply Exec.weaken (skip_zero (number hs.agree hv) (by omega) hn) _ (by omega)
    rintro _ _ ⟨rfl,rfl⟩
    exact ⟨hs,hh⟩
  · contradiction

#assert_axioms skip_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
