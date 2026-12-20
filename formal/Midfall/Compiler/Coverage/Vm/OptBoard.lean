import Midfall.Compiler.Coverage.Vm.OptScore

/-! Memory geometry and the live quotient state. Writing a power or updating a bucket preserves every other location and the immutable prime. -/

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
  {j : Stmt} {body pre tail : Block} {code : Code} {r' : Vm.Term}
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
open Interpret (Written)
open Vm.Execution (vkBase)
open Direct (pool)
open Syntax.Access (OptimizerInput)
open Vm.Execution (Stream horner nativeRows)
variable {A A' : Option Nat → Coeff} {τ : Stream} {ts : List Vm.Term}

structure Geometry (l : Vm.Plan) (db : Build) (B : Bindings) (O : Output) (fs : Block) : Prop where
  image : Writes.Image l B db
  supported : Supported db B O
  bounds : OptimizerInput db fs

theorem Geometry.reads (h : Geometry l db B O fs) (hx : Internal db xs) :
    Reads db (context db B) xs := hx.reads h.image h.supported h.bounds.addresses

theorem Geometry.aligned (h : Geometry l db B O fs) : db.layout.state % 32 = 0 := by
  rw [h.image.state]
  exact h.image.mem.accumulator

theorem Geometry.selector (h : Geometry l db B O fs) : db.layout.selector % 32 = 0 := by
  rw [h.image.table]
  exact h.image.mem.table

theorem Geometry.bucket_aligned (h : Geometry l db B O fs) (i : Option Nat) :
    db.layout.bucket i % 32 = 0 := by
  cases i with
  | none => exact h.aligned
  | some i => rw [Layout.bucket]; have := h.selector; omega

theorem Geometry.power (h : Geometry l db B O fs) (i : Nat) :
    db.layout.power i % 32 = 0 := by
  rw [Layout.power]; have := h.aligned; omega

theorem Geometry.power_hi (h : Geometry l db B O fs) (hn : n ≤ db.layout.count) :
    db.layout.power n < 2^256 := by
  have ht := h.image.powers
  have := h.bounds.high
  unfold Layout.power at ht ⊢
  omega

theorem Geometry.column (h : Geometry l db B O fs) (hi : n < db.layout.columns.length) :
    db.layout.internal (db.layout.selector+32*n) ∧ db.layout.selector+32*n+32 ≤ 2^256 ∧
    db.layout.selector+32*n ≠ db.layout.prime := by
  have := h.image.selectors
  have := h.bounds.addresses.main.2
  rw [Layout.prime]
  exact ⟨.inl (by omega),by omega,by omega⟩

structure Board (db : Build) (xs : Cells) (n : Nat) (A : Option Nat → Coeff) : Prop where
  internal : Internal db xs
  buckets : ∀ i ∈ db.layout.buckets, Written xs (db.layout.bucket i) (A i)
  powers : ∀ i < n, Written xs (db.layout.power i) (batch^i)

theorem Board.power (h : Board db xs n A) (hv : db.layout.Valid db.gs)
    (hn : n < db.layout.count) (he : form X = batch ^ n) :
    Board db ((db.layout.power n,X) :: xs) (n+1) A := by
  refine ⟨h.internal.cons (Layout.power_internal hn) (by unfold Layout.power Layout.prime; omega),
    ?_,?_⟩
  · intro i hi
    have := hv.bucket_range hi
    exact (h.buckets i hi).frame (by unfold Layout.power; omega)
  · intro i hi
    by_cases hq : i = n
    · subst i
      exact Written.push he
    · exact (h.powers _ (by omega)).frame (by unfold Layout.power; omega)

theorem Board.add (h : Board db xs n A) (hv : db.layout.Valid db.gs)
    (hb : bucket ∈ db.layout.buckets) (he : form X = A bucket + batch^k * α) :
    Board db ((db.layout.bucket bucket,X) :: xs) n (fun i => A i + credit bucket α k i) := by
  have hr := hv.bucket_range hb
  refine ⟨h.internal.cons (Layout.bucket_internal hb) (by unfold Layout.prime; omega),?_,?_⟩
  · intro i hi
    by_cases hq : bucket = i
    · subst i
      rw [credit,ite_eq_left rfl]
      exact Written.push he
    · rw [credit,ite_eq_right hq,add_zero]
      have hh := hv.distinct hb hi hq
      unfold Direct.Apart at hh
      exact (h.buckets i hi).frame (by omega)
  · intro i hi
    exact (h.powers i hi).frame (by unfold Layout.power; omega)

#assert_axioms Geometry.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.bucket_aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.power_hi [propext, Classical.choice, Quot.sound] native []
#assert_axioms Geometry.column [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.add [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
