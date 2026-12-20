import Midfall.Compiler.Coverage.Flow.PcsSimBlocks

/-! Literal and local reads and the common expression budget. -/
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

def layer (d : Nat) := 256 - 4*d

structure Read (ctx : Context) (d : Nat) (s : State) (e : E) (v : Reading) : Prop where
  replay : ∀ n, layer d ≤ n → Opening.expression ctx s.machine n e = some v.value
  access : ∀ ⦃amb xs h⦄, Holds amb s xs h → ∃ w, v.Agrees w ∧
    Access.Atom amb.key boundary amb.fs xs h e w (layer d)

theorem layer_pos (hd : d < 32) : 1 ≤ layer d := by unfold layer; omega

theorem layer_next (hd : d < 32) : layer (d+1) + 4 = layer d := by unfold layer; omega

theorem layer_one (hd : d < 32) (hn : layer d ≤ n+1) : layer (d+1) ≤ n :=
  by unfold layer at *; omega

theorem Read.local' (hd : d < 32) (hx : get x s.vars = some v) :
    Read ctx d s (yvar x) v := by
  constructor
  · intro n hn
    have hp := layer_pos hd
    cases n with
    | zero => omega
    | succ =>
      change Vm.Execution.get x (erase s.vars) = _
      rw [get_erase,hx]; rfl
  · intro amb xs h hs
    obtain ⟨w,hw,hv⟩ := hs.vars.get amb.modulus hx
    exact ⟨w,hv,.var hw (layer_pos hd)⟩

theorem Read.number (hd : d < 32) (n : Nat) :
    Read ctx d s (ylit n) (.known n) := by
  constructor
  · intro w hw
    have hp := layer_pos hd
    cases w with
    | zero => omega
    | succ => rfl
  · exact fun _ _ _ _ => ⟨_,rfl,.num n (layer_pos hd)⟩

theorem Read.free (he : Read ctx d s e v) :
    Read ctx d s e (.free v.value) := by
  refine ⟨he.replay,?_⟩
  intro amb xs h hs
  obtain ⟨w,_,hw⟩ := he.access hs
  exact ⟨w,trivial,hw⟩

theorem Read.lit (hd : d < 32) (n : Nat) :
    Read ctx d s (ylit n) (.literal n) := (Read.number hd n).free

theorem Read.exact (he : Read ctx d s e (.known n)) (hs : Holds amb s xs h) :
    Access.Atom amb.key boundary amb.fs xs h e (.number (tag n)) (layer d) := by
  obtain ⟨w,hw,ht⟩ := he.access hs
  exact (show w = .number (tag n) from hw) ▸ ht

theorem Read.at (he : Read ctx (d+1) s e v) (hd : d < 32) (hn : layer d ≤ n+1) :
    Opening.expression ctx s.machine n e = some v.value := by
  exact he.replay _ (by unfold layer at *; omega)

theorem tag_nat (hp : p < 2^256) : (tag p).toNat = p := by
  rw [tag,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hp]

theorem tag_add (p q : Nat) : tag p + tag q = tag (p+q) := by
  simp [tag,BitVec.ofNat_add]

#assert_axioms Read.local' [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
