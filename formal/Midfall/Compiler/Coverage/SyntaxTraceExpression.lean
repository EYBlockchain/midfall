import Midfall.Compiler.Coverage.SyntaxTraceArithmetic

/-! Transfer the transcript expression interpreter with a depth allowance of four per level. -/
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


variable {values : List Parser.Val}

theorem args_nil (h : Parser.args (Parser.eval σ n) es = some []) : es = [] := by
  cases es with
  | nil => rfl
  | cons =>
    rw [Parser.args] at h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h

theorem args_cons (h : Parser.args (Parser.eval σ n) es = some (value::values)) :
    ∃ e tail, es = e::tail ∧ Parser.eval σ n e = some value ∧
      Parser.args (Parser.eval σ n) tail = some values := by
  cases es with
  | nil => cases h
  | cons e es =>
    rw [Parser.args] at h
    obtain ⟨ws,hw,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact ⟨e,es,rfl,hv,hw⟩

theorem transfer (hs : Agrees σ xs) (he : Parser.eval σ n e = some value) (hv : Allowed value) :
    ∃ v, Atom key boundary fs xs h e v (4*n+2) ∧ Match value v := by
  induction n generalizing e value with
  | zero => cases he
  | succ n ih =>
    cases e with
    | lit l =>
      cases he
      exact ⟨_,Atom.lit l (by omega),rfl⟩
    | var x =>
      obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp he
      obtain ⟨v,hv,hm⟩ := hs x a ha
      exact ⟨v,Atom.var hv (by omega),hm⟩
    | call => cases he
    | builtin op es =>
      rw [Parser.eval] at he
      obtain ⟨ws,hw,hop⟩ := Option.bind_eq_some_iff.mp he
      unfold Parser.operation at hop
      split at hop
      · obtain ⟨z,hz,hop⟩ := Option.bind_eq_some_iff.mp hop
        cases literal hz
        obtain ⟨e,t,rfl,ha,ht⟩ := args_cons hw
        cases args_nil ht
        obtain ⟨u,harg,hu⟩ := ih ha trivial
        change u = .number z at hu
        subst u
        split at hop
        · rename_i ho
          subst op
          cases hop
          exact ⟨_,Atom.load harg (by omega) hv (by omega),trivial⟩
        split at hop
        · rename_i ho
          subst op
          cases hop
          exact ⟨.unknown,Atom.unary harg (by omega) rfl (by omega),trivial⟩
        contradiction
      · obtain ⟨e,t,rfl,ha,ht⟩ := args_cons hw
        obtain ⟨a,l,rfl,hb,hl⟩ := args_cons ht
        cases args_nil hl
        obtain ⟨h₁,h₂⟩ := pair_allows hop hv
        obtain ⟨u,he,hu⟩ := ih ha h₁
        obtain ⟨w,ha,hw⟩ := ih hb h₂
        obtain ⟨v,hv,hh⟩ := pair_op (key := key) (h := h) hop hu hw
        exact ⟨v,he.binary ha (by omega) hv (by omega),hh⟩
      · contradiction

#assert_axioms args_nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms args_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms transfer [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Trace
