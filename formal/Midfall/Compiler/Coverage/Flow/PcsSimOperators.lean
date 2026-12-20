import Midfall.Compiler.Coverage.Flow.PcsSimRead

/-! One-, two- and three-argument expression rules for both evaluators. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

open Vm.Execution (arguments)
open Permissions (operate done)
variable {op : YulSemantics.EVM.Op}

theorem next_pos (hd : d < 32) : 1 ≤ layer (d+1) := by unfold layer; omega

theorem Read.unary (hd : d < 32) (he : Read ctx (d+1) s e v)
    (hr : Opening.unary ctx s.heap op v.value = some w.value)
    (ha : ∀ ⦃amb xs h⦄, Holds amb s xs h → ∀ a, v.Agrees a →
      ∃ b, w.Agrees b ∧ operate amb.key boundary h op [a] = done [b] h) :
    Read ctx d s (yop op [e]) w := by
  constructor
  · intro n hn
    have := layer_pos hd
    cases n with
    | zero => omega
    | succ n =>
      simp only [yop,Opening.expression,arguments,Option.bind_eq_bind,Option.bind_some,
        he.at hd hn,pure,Opening.operation]
      exact hr
  · intro amb xs h hs
    obtain ⟨a,hv,hat⟩ := he.access hs
    obtain ⟨b,hw,hop⟩ := ha hs a hv
    exact ⟨b,hw,hat.unary (next_pos hd) hop (by have := layer_next hd; omega)⟩

theorem Read.binary (hd : d < 32) (he : Read ctx (d+1) s e v) (hf : Read ctx (d+1) s f w)
    (hr : Opening.binary ctx op v.value w.value = some r₀.value)
    (ha : ∀ key h a b, v.Agrees a → w.Agrees b →
      ∃ c, r₀.Agrees c ∧ operate key boundary h op [a,b] = done [c] h) :
    Read ctx d s (yop op [e,f]) r₀ := by
  constructor
  · intro n hn
    have := layer_pos hd
    cases n with
    | zero => omega
    | succ n =>
      simp only [yop,Opening.expression,arguments,Option.bind_eq_bind,Option.bind_some,
        he.at hd hn,hf.at hd hn,pure,Opening.operation]
      exact hr
  · intro amb xs h hs
    obtain ⟨a,hv,hat⟩ := he.access hs
    obtain ⟨b,hw,hbt⟩ := hf.access hs
    obtain ⟨c,hc,hop⟩ := ha amb.key h a b hv hw
    exact ⟨c,hc,hat.binary hbt (next_pos hd) hop (by have := layer_next hd; omega)⟩

theorem Read.ternary {t : Vm.Term} (hd : d < 32) (he : Read ctx (d+1) s e v)
    (hf : Read ctx (d+1) s f w) (hg : Read ctx (d+1) s g R)
    (hr : Vm.Execution.ternary op v.value w.value R.value = some (.field t))
    (ha : op = .mulmod ∨ op = .addmod) :
    Read ctx d s (yop op [e,f,g]) (.field t) := by
  constructor
  · intro n hn
    have := layer_pos hd
    cases n with
    | zero => omega
    | succ n =>
      simp only [yop,Opening.expression,arguments,Option.bind_eq_bind,Option.bind_some,
        he.at hd hn,hf.at hd hn,hg.at hd hn,pure,Opening.operation]
      exact hr
  · intro amb xs h hs
    obtain ⟨a,_,hat⟩ := he.access hs
    obtain ⟨b,_,hbt⟩ := hf.access hs
    obtain ⟨c,_,hct⟩ := hg.access hs
    exact ⟨.unknown,trivial,hat.ternary hbt hct (next_pos hd) (by rcases ha with rfl|rfl <;> rfl)
      (layer_next hd).le⟩

#assert_axioms Read.binary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.ternary [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
