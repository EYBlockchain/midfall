import Midfall.Compiler.Coverage.Vm.OptExpression
import Midfall.Compiler.Coverage.Vm.Differences
import Midfall.Compiler.Coverage.Vm.RuntimeWrites

/-! Resolve the immutable coefficient pool directly from its ordered verifier-key words, including repeated uses of one coefficient. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned.Script

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR)
open YulSemantics.EVM (U256 Op evm)
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus
  unary binary ternary read arguments plus times effect update popScope restore)
open Direct (num word Build Layout Tree Write)
open Direct.Structured (Bindings Output)
open Formal (form scalar)
open Optimized (Stack run step one evaluate testWord localValue bindOne assignOne discard invoke
  initial outputs find scopeFind)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Optimized.Emit (letOne assign load put add mul neg eachWord modulusAt)
open Interpret (nat_word)
variable {j' h : Nat} {X Y : Vm.Term}
open Optimized.Emit (Stats Generated identityName)
variable {compact : Bool} {st : Stats} {g : Generated} {es : List Expr}
  {fs : Block} {fn : String} {ps rs : List String}
open Optimized.Emit (zeroWords powerHelper sumHelper argumentDecl)
open CompactDirect (convolution)
variable {rows : Direct.Gates} {r₀ : Direct.Identity FrR}
variable {as bs ds : List Coeff} {m : Nat}
variable {cp xp yp row col : Nat} {out : Value}
open Direct.Structured (start modified Supported)
open Optimized (context consts Allowed)
variable {l : Vm.Plan} {u₀ : FrR} {bucket bucket' : Option Nat}

open Direct (pool table)
open Interpret (Written)
open Vm.Execution (vkBase)

theorem consts_inv (h : (p,q) ∈ consts db) :
    ∃ i v, (pool db.gs)[i]? = some v ∧ p = db.layout.constPtr i ∧ q = frWord v := by
  obtain ⟨⟨w,i⟩,hi,he⟩ := List.mem_map.mp h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [List.mem_zipIdx_iff_getElem?,table,List.getElem?_map] at hi
  obtain ⟨⟨v,j⟩,hv,rfl⟩ := Option.map_eq_some_iff.mp hi
  rw [List.getElem?_zipIdx] at hv
  obtain ⟨_,hg,hj⟩ := Option.map_eq_some_iff.mp hv
  obtain rfl := (Prod.mk.inj hj).1
  exact ⟨_,_,hg,rfl,rfl⟩

theorem consts_mem (h : (pool db.gs)[n]? = some u₀) :
    (db.layout.constPtr n,frWord u₀) ∈ consts db := by
  apply List.mem_map.mpr
  refine ⟨(Direct.entry u₀ n,n),?_,rfl⟩
  rw [List.mem_zipIdx_iff_getElem?,table,List.getElem?_map]
  exact Option.map_eq_some_iff.mpr ⟨(u₀,n),by rw [List.getElem?_zipIdx,h]; simp,rfl⟩

theorem consts_exact (h : u₀ ∈ pool db.gs) :
    (consts db).lookup (db.layout.constPtr ((pool db.gs).idxOf u₀)) = some (frWord u₀) := by
  have hh := List.getElem?_idxOf (l := pool db.gs) h
  obtain ⟨q,hq,hw⟩ := Qvm.Selector.lookup_key (consts_mem (db := db) hh)
  obtain ⟨i,z,hi,he,rfl⟩ := consts_inv hw
  have hidx : (pool db.gs).idxOf u₀ = i := by unfold Layout.constPtr at he; omega
  rw [← hidx,hh] at hi
  obtain rfl := Option.some.inj hi
  exact hq

theorem consts_below (h : Writes.Image l B db) (hp : vkBase l + l.vk.len ≤ p) :
    (consts db).lookup p = none := by
  cases hh : (consts db).lookup p with
  | none => rfl
  | some q =>
    obtain ⟨i,v,hi,rfl,_⟩ := consts_inv (Vm.Execution.lookup_mem hh)
    obtain ⟨hn,_⟩ := List.getElem?_eq_some_iff.mp hi
    have := h.const_below hn
    omega

theorem away_prime (hp : db.layout.free p) :
    p ≠ db.layout.prime := by
  have hh := (Direct.prime_internal db.layout).apart hp
  unfold Direct.Apart at hh
  omega

theorem fixed_empty (hi : Writes.Image l B db) (hp : db.layout.free p)
    (hl : vkBase l + l.vk.len ≤ p) : (context db B).fixed.lookup p = none := by
  simp only [context,List.lookup_cons,beq_eq_false_iff_ne.mpr (away_prime hp)]
  exact consts_below hi hl

#assert_axioms consts_inv [propext, Classical.choice, Quot.sound] native []
#assert_axioms consts_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms consts_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms consts_below [propext, Classical.choice, Quot.sound] native []
#assert_axioms away_prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms fixed_empty [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
