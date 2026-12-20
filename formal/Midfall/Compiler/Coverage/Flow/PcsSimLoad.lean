import Midfall.Compiler.Coverage.Flow.PcsSimOperators

/-! Concrete arithmetic, direct loads, pointer-table indirection and proof-word reads. -/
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

open Permissions (operate done Range Load)
variable {val : Vm.Execution.Value} {t₀ : Vm.Term}

def Safe (p n : Nat) : Prop := boundary ≤ p ∧ p+n < 2^256

theorem Safe.small (h : Safe p n) : p < 2^256 := lt_of_le_of_lt (Nat.le_add_right ..) h.2
theorem Safe.nat (h : Safe p n) : (tag p).toNat = p := tag_nat h.small
theorem Safe.range (h : Safe p n) : Range boundary p n := .inr (.inr ⟨h.1,h.2.le⟩)
theorem Safe.load (h : Safe p 32) : Load boundary p := .inr h.range

theorem Read.add (hd : d < 32) (he : Read ctx (d+1) s e (.known p))
    (hf : Read ctx (d+1) s f (.known q)) :
    Read ctx d s (yop .add [e,f]) (.known (p+q)) := by
  apply Read.binary hd he hf
  · change some (Vm.Execution.Value.lit (tag p + tag q)) = _
    rw [tag_add]; rfl
  · intro key h a b ha hb
    change a = .number (tag p) at ha
    change b = .number (tag q) at hb
    subst a b
    exact ⟨_,(congrArg Permissions.Value.number (tag_add p q)),rfl⟩

theorem Read.load (hd : d < 32) (he : Read ctx (d+1) s e (.known p)) (hp : Safe p 32)
    (hv : Opening.load s.heap p = some val) :
    Read ctx d s (yop .mload [e]) (.free val) := by
  apply Read.unary hd he
  · change Opening.load s.heap (tag p).toNat = _
    rw [hp.nat]; exact hv
  · intro amb xs h _ a ha
    change a = .number (tag p) at ha
    subst a
    refine ⟨Permissions.read amb.key h p,trivial,?_⟩
    simp only [operate,Permissions.opLoad,hp.nat,hp.load,ite_true]

theorem Read.address (hd : d < 32) (he : Read ctx (d+1) s e (.known p)) (hp : Safe p 32)
    (hv : Opening.load s.heap p = some (.lit (tag q))) (ht : (p,q) ∈ s.table) :
    Read ctx d s (yop .mload [e]) (.known q) := by
  apply Read.unary hd he
  · change Opening.load s.heap (tag p).toNat = _
    rw [hp.nat]; exact hv
  · intro amb xs h hs a ha
    change a = .number (tag p) at ha
    subst a
    refine ⟨_,hs.read ht,?_⟩
    simp only [operate,Permissions.opLoad,hp.nat,hp.load,ite_true]

theorem Read.data (hd : d < 32) (he : Read ctx (d+1) s e v)
    (hv : v.value = .lit (tag p)) (hp : p < 2^256) (hc : ctx.calldata.lookup p = some t₀) :
    Read ctx d s (yop .calldataload [e]) (.field t₀) := by
  apply Read.unary hd he
  · rw [hv]
    change (ctx.calldata.lookup (tag p).toNat).map Vm.Execution.Value.field = _
    rw [tag_nat hp,hc]; rfl
  · exact fun _ _ _ _ _ _ => ⟨.unknown,trivial,rfl⟩

theorem Read.position (hd : d < 32) (he : Read ctx (d+1) s e (.literal p))
    (hf : Read ctx (d+1) s f (.known q)) :
    Read ctx d s (yop .add [e,f]) (.literal (p+q)) := by
  apply Read.binary hd he hf
  · change some (Vm.Execution.Value.lit (tag p + tag q)) = _
    rw [tag_add]; rfl
  · intro key h a b _ _
    cases a <;> cases b <;> exact ⟨_,trivial,rfl⟩

#assert_axioms Read.address [propext, Classical.choice, Quot.sound] native []
#assert_axioms Read.position [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
