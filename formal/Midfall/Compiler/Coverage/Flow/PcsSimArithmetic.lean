import Midfall.Compiler.Coverage.Flow.PcsSimLoad

/-! Canonical field operations share the exact term algebra of the symbolic opening checker. -/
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

open Vm.Execution (plus times)
variable {a₀ b₀ : Vm.Term}

def Scalar (ctx : Context) (d : Nat) (s : State) (e : E) (a₀ : Vm.Term) : Prop :=
  ∃ v, Read ctx d s e v ∧ v.value.canonical = some a₀

theorem Read.scalar (he : Read ctx d s e (.field a₀)) : Scalar ctx d s e a₀ :=
  ⟨_,he,rfl⟩

theorem Read.zero (hd : d < 32) : Scalar ctx d s (ylit 0) (.lit 0) :=
  ⟨_,Read.number hd _,by kernel_rfl⟩

theorem Read.one (hd : d < 32) : Scalar ctx d s (ylit 1) (.lit 1) :=
  ⟨_,Read.number hd _,by kernel_rfl⟩

theorem reduce {val : Vm.Execution.Value} (h : val.canonical = some a₀) :
    val.reduce = a₀ := by
  cases val with
  | lit n => rw [Vm.Execution.Value.canonical] at h; split at h <;> cases h; rfl
  | field => cases h; rfl
  | minus => cases h

theorem Read.mul (hd : d < 32) (he : Scalar ctx (d+1) s e a₀) (hf : Scalar ctx (d+1) s f b₀)
    (hr : Read ctx (d+1) s g R) :
    Read ctx d s (yop .mulmod [e,f,g]) (.field (times a₀ b₀)) := by
  obtain ⟨v,he,hv⟩ := he
  obtain ⟨w,hf,hw⟩ := hf
  exact Read.ternary hd he hf hr (by rw [← reduce hv,← reduce hw]; rfl) (.inl rfl)

theorem Read.sum (hd : d < 32) (he : Scalar ctx (d+1) s e a₀) (hf : Scalar ctx (d+1) s f b₀)
    (hr : Read ctx (d+1) s g R) :
    Read ctx d s (yop .addmod [e,f,g]) (.field (plus a₀ b₀)) := by
  obtain ⟨v,he,hv⟩ := he
  obtain ⟨w,hf,hw⟩ := hf
  exact Read.ternary hd he hf hr (by rw [← reduce hv,← reduce hw]; rfl) (.inr rfl)

theorem Read.neg (hd : d < 32) (hr : Read ctx (d+1) s e R)
    (he : Read ctx (d+1) s f (.field a₀)) :
    Read ctx d s (yop .sub [e,f]) (.free (.minus a₀)) := by
  apply Read.binary hd hr he
  · rfl
  · intro key h a b _ _
    cases a <;> cases b <;> exact ⟨_,trivial,rfl⟩

theorem Read.sub (hd : d+2 < 32) (he : Scalar ctx (d+1) s e a₀)
    (hf : Read ctx (d+2) s f (.field b₀)) (hr : get "r" s.vars = some R) :
    Read ctx d s (subFrom e f) (.field (plus a₀ (.neg b₀))) := by
  obtain ⟨v,he,hv⟩ := he
  exact Read.ternary (by omega) he
    (Read.neg (by omega) (Read.local' (by omega) hr) hf)
    (Read.local' (by omega) hr) (by rw [← reduce hv]; rfl) (.inr rfl)

theorem Read.mask (hd : d < 32) (he : Scalar ctx (d+1) s e a₀)
    (hf : Read ctx (d+1) s f (.known (2^128-1)))
    (hm : ctx.masks.lookup a₀ = some b₀) :
    Read ctx d s (yop .and [e,f]) (.field b₀) := by
  obtain ⟨v,he,hv⟩ := he
  apply Read.binary hd he hf
  · rw [Opening.binary,ite_eq_left (by exact ⟨rfl,rfl⟩),hv]
    simp only [Option.bind_eq_bind,Option.bind_some,hm]
    rfl
  · intro key h a b _ _
    cases a <;> cases b <;> exact ⟨_,trivial,rfl⟩

#assert_axioms Read.mask [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.sub [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
