import Midfall.Compiler.Coverage.Vm.OptFixed

/-! The generated context supplies all runtime operands, coefficients and challenge reads. Only powers and buckets are updated before the final store. -/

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
open Interpret (Written)
open Vm.Execution (vkBase)
open Direct (pool)
open Syntax.Access (OptimizerInput)

def Internal (db : Build) (xs : Cells) :=
  ∀ t ∈ xs, db.layout.internal t.1 ∧ t.1 ≠ db.layout.prime

theorem Internal.nil : Internal db [] := by simp [Internal]

theorem Internal.cons (h : Internal db xs) (hp : db.layout.internal p)
    (hne : p ≠ db.layout.prime) : Internal db ((p,X) :: xs) :=
  List.forall_mem_cons.mpr ⟨⟨hp,hne⟩,h⟩

theorem Internal.allowed (h : Internal db xs) : Allowed db xs :=
  fun _ hp => Or.inl (h _ hp).1

theorem Internal.prime (h : Internal db xs) : xs.lookup db.layout.prime = none := by
  apply List.lookup_eq_none_iff.mpr
  intro t ht
  exact bne_iff_ne.mpr (Ne.symm (h _ ht).2)

theorem Internal.free (h : Internal db xs) (hp : db.layout.free p) :
    xs.lookup p = none := by
  apply List.lookup_eq_none_iff.mpr
  intro t ht
  have hh := (h _ ht).1.apart hp
  unfold Direct.Apart at hh
  exact bne_iff_ne.mpr (by omega)

theorem Internal.const (h : Internal db xs) (hi : Writes.Image l B db)
    (hx : u₀ ∈ pool db.gs) :
    At (context db B) xs (db.layout.constPtr ((pool db.gs).idxOf u₀)) (scalar u₀) := by
  have hp := hi.const_free (List.idxOf_lt_length_of_mem hx)
  refine ⟨_,?_,Interpret.Represents.scalarValue u₀⟩
  rw [Vm.Execution.read,h.free hp,ite_eq_left (Or.inl hp.1)]
  simp only [context,List.lookup_cons,beq_eq_false_iff_ne.mpr (away_prime hp),
    consts_exact hx]

theorem Internal.input (h : Internal db xs) (hi : Writes.Image l B db)
    (hp : p ∈ B.addresses) : At (context db B) xs p (form (Direct.Structured.load p)) := by
  have hf := hi.input_free hp
  have hl := hi.mem.input _ hp
  have hne : p ≠ db.yp := by
    rw [hi.challenge]
    have := hl.2.2.1
    unfold Writes.Separate at this
    omega
  refine ⟨.field _,?_,Interpret.Represents.field _⟩
  change read (context db B).fields (context db B).fixed xs p = _
  rw [Vm.Execution.read,h.free hf,ite_eq_left (Or.inl hf.1),fixed_empty hi hf hl.1]
  simp only [context,List.lookup_cons,beq_eq_false_iff_ne.mpr hne,Interpret.lookup_input hp]
  rfl

theorem Internal.challenge (h : Internal db xs) (hi : Writes.Image l B db) :
    At (context db B) xs db.yp (form start) := by
  have hf := hi.challenge_free
  have hl : vkBase l + l.vk.len ≤ db.yp := hi.challenge.symm ▸ hi.mem.first
  refine ⟨.field _,?_,Interpret.Represents.field _⟩
  change read (context db B).fields (context db B).fixed xs db.yp = _
  rw [Vm.Execution.read,h.free hf,ite_eq_left (Or.inl hf.1),fixed_empty hi hf hl]
  simp [context]

theorem Internal.reads (h : Internal db xs) (hi : Writes.Image l B db)
    (hs : Supported db B O) (ho : Writes.Printed db.layout db.gs) :
    Reads db (context db B) xs := by
  refine ⟨ho,?_,?_⟩
  · have hp : db.layout.prime % 32 = 0 := by
      rw [Layout.prime,hi.state]
      have := hi.mem.accumulator
      omega
    rw [Vm.Execution.read,h.prime,ite_eq_left (Or.inl hp)]
    simp [context]
  · intro p α hc
    cases hc with
    | slot hq =>
      obtain ⟨g,hg,hl⟩ := hq
      exact h.input hi (hs.2.2.2.2.1 g hg _ hl).1
    | fixed hx => exact h.const hi hx

#assert_axioms Internal.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.allowed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.prime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.const [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.input [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.challenge [propext, Classical.choice, Quot.sound] native []
#assert_axioms Internal.reads [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
