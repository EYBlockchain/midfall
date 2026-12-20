import Midfall.Compiler.Segment
import Midfall.Generator.Quotient.QuotientBlocks

/-! Resolve gate leaves using the actual generator environment. The default
allocation is never used for any slot of a checked row. Width checks rule out
truncation and the collision of token 255 with the literal-address domain. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

open Midfall.Generator.QuotientBlocks

abbrev Frame := DataQuotientExpressionEnv

def lookup (f : Frame) : Slot → Except Fault QuotientExpr
  | .advice i r => f.env.advice i r
  | .fixed i r => f.env.fixed i r
  | .instanceCol i r => f.env.instance_ i r
  | .challenge i => f.env.challenge i

def fits : QuotientMem → Bool
  | .literal a => decide (a < 2^32 ∧ a % 32 = 0)
  | .token t => decide (t < 255)
  | .tokenOffset t a => decide (t < 255 ∧ a < 2^32 ∧ a % 32 = 0)

def resolveMem (f : Frame) (s : Slot) : Option QuotientMem :=
  match lookup f s with
  | .ok (.mem p) => if fits p then some p else none
  | _ => none

def alloc (f : Frame) (s : Slot) : QuotientMem :=
  (resolveMem f s).getD (.literal 0)

def slots {F : Type} : Expr F → List Slot
  | .constant _ | .simpleSelector _ => []
  | .slot s => [s]
  | .negated a => slots a
  | .sum a b | .product a b => slots a ++ slots b

def resolved (f : Frame) (e : Expr FrR) : Bool :=
  (slots e).all fun s => (resolveMem f s).isSome

theorem resolved_sound {f : Frame} {e : Expr FrR} (ok : resolved f e = true) :
    ∀ s ∈ slots e, lookup f s = .ok (.mem (alloc f s)) ∧ fits (alloc f s) = true := by
  intro s hs
  have good := List.all_eq_true.mp ok s hs
  unfold alloc
  unfold resolveMem at good ⊢
  split at good
  · rename_i p h
    split at good
    · rename_i hp
      simp [h, hp]
    · contradiction
  · contradiction

def footprint (f : Frame) (e : Expr FrR) := leafKeys (toExpr (alloc f) e)

def checkRow (f : Frame) (e : Expr FrR) (bs : List Nat) (cs : List Word256) : Bool :=
  resolved f e && check (alloc f) (footprint f e) e bs cs

theorem row_correct {f : Frame} {e : Expr FrR} {bs : List Nat} {cs : List Word256}
    (ok : checkRow f e bs cs = true) (m : Memory) :
    let keys := footprint f e
    let expr := toExpr (alloc f) e
    let mem := memOfρ (raw m) keys
    let v := e.eval (readSlot (alloc f) m)
    (∀ s ∈ slots e, lookup f s = .ok (.mem (alloc f s)) ∧ fits (alloc f s) = true) ∧
    evalQuotientExpr expr mem = .ok (v.val, mem) ∧
    evalQuotientIdentity bs cs mem = .ok (v.val, mem) := by
  obtain ⟨hr, hc⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨resolved_sound hr, reference_correct _ _ _ _ fun _ h => h, (check_sound hc m).2⟩

#assert_axioms resolved_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms row_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
