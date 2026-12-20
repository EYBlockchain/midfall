import Midfall.Compiler.Coverage.Vm.OptPatterns

/-! An accepted shared dot prefix computes exactly the scalar pieces that it consumes. Every compact action preserves the formal sum. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

open CompactDirect (ordered)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

open CompactDirect (Piece pieces collect candidates Pattern Catalog Action actions)
variable {us vs ws : List Piece} {cat : Catalog} {pat : Pattern}

def scale : Piece → Option (FrR × Formula)
  | .scalar z => scaled z
  | .matrix _ => none

theorem matched (hu : Clear b us) {xs : List (FrR × Formula)}
    (hm : us.map scale = xs.map some) :
    component b us = inner ((xs.map Prod.fst).map scalar)
      ((xs.map Prod.snd).map (value b)) := by
  induction xs generalizing us with
  | nil =>
    have he : us = [] := List.map_eq_nil_iff.mp hm
    rw [he]; rfl
  | cons w xs ih =>
    cases us with
    | nil => contradiction
    | cons o us =>
      have ⟨he,h'⟩ := List.cons.inj hm
      obtain ⟨ho,htail⟩ := clear_cons.mp hu
      cases o with
      | matrix => contradiction
      | scalar z =>
        have hw := scaled_ok (b := b) (z := z) ho he
        rw [component_cons,ih htail h']
        exact congrArg (· + inner ((xs.map Prod.fst).map scalar)
          ((xs.map Prod.snd).map (value b))) hw.value_eq.symm

def proper (b : Build) : Action → Prop
  | .scalar z => genuine b z
  | .matrix m => MatrixOk b m
  | .dot p => PatternOk b p

def charge : Action → Nat
  | .scalar z => nodes z + 1
  | .matrix _ | .dot _ => 2

noncomputable def target (b : Build) : Action → Coeff
  | .scalar z => value b z
  | .matrix m => matrixValue b m
  | .dot p => pairedValue b p

variable {as : List Action}

structure Route (b : Build) (us : List Piece) (as : List Action) : Prop where
  clean : ∀ a ∈ as, proper b a
  size : (as.map charge).sum ≤ footprint us
  eval : (as.map (target b)).sum = component b us

theorem Route.scalar (h : Route b us as) (hg : genuine b z) :
    Route b (.scalar z :: us) (.scalar z :: as) := by
  refine ⟨List.forall_mem_cons.mpr ⟨hg,h.clean⟩,?_,?_⟩
  · rw [List.map_cons,List.sum_cons,footprint_cons]
    exact Nat.add_le_add_left h.size _
  · rw [List.map_cons,List.sum_cons,h.eval,component_cons]
    rfl

theorem Route.matrix (h : Route b us as) (hg : MatrixOk b m) :
    Route b (.matrix m :: us) (.matrix m :: as) := by
  refine ⟨List.forall_mem_cons.mpr ⟨hg,h.clean⟩,?_,?_⟩
  · rw [List.map_cons,List.sum_cons,footprint_cons]
    exact Nat.add_le_add_left h.size _
  · rw [List.map_cons,List.sum_cons,h.eval,component_cons]
    rfl

theorem Route.dot (h : Route b (us.drop pat.terms.length) as)
    (hu : Clear b us) (hp : PatternOk b pat)
    (hm : CompactDirect.matchesPrefix us pat = true) :
    Route b us (.dot pat :: as) := by
  have hh := List.take_append_drop pat.terms.length us
  let pre := us.take pat.terms.length
  have he : pre.map scale = pat.terms.map some := eq_of_beq hm
  have hc : Clear b pre := (clear_append.mp (hh.symm ▸ hu : Clear b
    (pre ++ us.drop pat.terms.length))).1
  have hz : 2 ≤ footprint pre := by
    have hl := congrArg List.length he
    rw [List.length_map,List.length_map] at hl
    have hx := hp.lower
    cases hu' : pre with
    | nil => rw [hu',List.length_nil] at hl; omega
    | cons w _ =>
      rw [footprint_cons]
      cases w with
      | matrix => rw [cost]; omega
      | scalar z => rw [cost]; have := nodes_pos z; omega
  have hlen := congrArg footprint hh
  have heval := congrArg (component b) hh
  rw [footprint_append] at hlen
  rw [component_append] at heval
  refine ⟨List.forall_mem_cons.mpr ⟨hp,h.clean⟩,?_,?_⟩
  · rw [List.map_cons,List.sum_cons,← hlen]
    exact Nat.add_le_add hz h.size
  · rw [List.map_cons,List.sum_cons,← heval,h.eval,matched hc he]
    rfl

theorem Prepared.actions (h : Prepared b cat) (hu : Clear b us)
    (hr : actions cat n us = some as) : Route b us as := by
  induction n generalizing us as with
  | zero =>
    cases us with
    | nil =>
      obtain rfl := Option.some.inj hr
      exact ⟨by simp,le_rfl,rfl⟩
    | cons => contradiction
  | succ n ih =>
    cases us with
    | nil =>
      obtain rfl := Option.some.inj hr
      exact ⟨by simp,le_rfl,rfl⟩
    | cons o us =>
      cases o with
      | matrix M =>
        rw [actions] at hr
        obtain ⟨vs,hv,he⟩ := Option.bind_eq_some_iff.mp hr
        obtain rfl := Option.some.inj he
        exact (ih (clear_cons.mp hu).2 hv).matrix (clear_cons.mp hu).1
      | scalar z =>
        rw [actions] at hr
        split at hr
        · rename_i p hp
          obtain ⟨vs,hv,he⟩ := Option.bind_eq_some_iff.mp hr
          obtain rfl := Option.some.inj he
          have hd : Clear b ((Piece.scalar z :: us).drop p.terms.length) :=
            fun _ hw => hu _ (List.mem_of_mem_drop hw)
          exact (ih hd hv).dot hu (h.patterns p (List.mem_of_find?_eq_some hp))
            (List.find?_some hp)
        · obtain ⟨vs,hv,he⟩ := Option.bind_eq_some_iff.mp hr
          obtain rfl := Option.some.inj he
          exact (ih (clear_cons.mp hu).2 hv).scalar (clear_cons.mp hu).1

#assert_axioms matched [propext, Classical.choice, Quot.sound] native []
#assert_axioms Route.scalar [propext, Classical.choice, Quot.sound] native []
#assert_axioms Route.matrix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Route.dot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Prepared.actions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
