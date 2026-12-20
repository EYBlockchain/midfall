import Midfall.Compiler.Regions
import Midfall.Compiler.QuotientFold

/-! Weighted Direct gate writes at real byte addresses, including their
effect on every other bucket and all previously prepared powers. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.CheckedGenerator.Fold
open Midfall.LoweringV3.LagrangeRows

abbrev Acc := Bucket → FrR

def addTo (l : Layout) (b : Bucket) (k : Nat) (rhs : Tree) : Write :=
  let loc := l.bucket b
  ⟨loc, .plus (.load loc) (.times (.load (l.power k)) rhs)⟩

def bump (acc : Acc) (b : Bucket) (y : FrR) (k : Nat) (v : FrR) : Acc :=
  fun d => acc d + y ^ k * term d (b, v)

structure StateOK (l : Layout) (gs : Gates) (read : Slot → FrR)
    (y : FrR) (acc : Acc) (s : EvmState) : Prop where
  inputs : Ready l gs (heap s) read
  buckets : ∀ b ∈ l.buckets, heap s (l.bucket b) = frWord (acc b)
  powers : ∀ k < l.count, heap s (l.power k) = frWord (y^k)
  prime : heap s l.prime = word r

variable {l : Layout} {gs : Gates} {s : EvmState} {y : FrR} {acc : Acc} {read : Slot → FrR}

theorem sum_word (x y z : FrR) :
    (Tree.plus (.lit (frWord x)) (.times (.lit (frWord y)) (.lit (frWord z)))).eval
      (fun _ => 0) = frWord (x + y * z) := by
  rw [frWord_add (p := r) (by decide), frWord_mul (p := r) (by decide)]
  rfl

theorem StateOK.add (h : StateOK l gs read y acc s) (ok : l.Valid gs)
    {b : Bucket} (hb : b ∈ l.buckets) {k : Nat} (hk : k < l.count)
    {rhs : Tree} {v : FrR} (eval : rhs.eval (heap s) = frWord v) :
    StateOK l gs read y (bump acc b y k v) ((addTo l b k rhs).apply s) := by
  have hw : l.internal (addTo l b k rhs).dst := Layout.bucket_internal hb
  have bound := ok.within hw
  have addr : (word (l.bucket b)).toNat = l.bucket b :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt bound)
  have power : (word (l.power k)).toNat = l.power k :=
    (BitVec.toNat_ofNat _ _).trans (Nat.mod_eq_of_lt (ok.within (Layout.power_internal hk)))
  refine ⟨h.inputs.write ok hw, ?_, ?_, ?_⟩
  · intro d hd
    by_cases eq : b = d
    · subst d
      have wrote := Write.stored (addTo l b k rhs) s bound
      simp only [addTo, Tree.eval, addr, power, h.buckets b hb, h.powers k hk, eval] at wrote
      simp only [bump, term, ↓reduceIte]
      exact wrote.trans (sum_word (acc b) (y ^ k) v)
    · rw [Write.frame _ _ bound _ (ok.distinct hb hd eq), h.buckets _ hd]
      simp [bump, term, eq]
  · intro i hi
    have sep : Apart (addTo l b k rhs).dst (l.power i) := by
      right
      have := ok.bucket_range hb
      simp only [addTo, Layout.power]
      omega
    rw [Write.frame _ _ bound _ sep, h.powers i hi]
  · have sep : Apart (addTo l b k rhs).dst l.prime := by
      right
      have := ok.bucket_range hb
      simp only [addTo, Layout.prime]
      omega
    rw [Write.frame _ _ bound _ sep, h.prime]

def gateWrites (l : Layout) (gs : Gates) (extra : Nat) : Gates → List Write
  | [] => []
  | g :: rest =>
    addTo l g.1 (rest.length + extra) (tree l gs g.2) :: gateWrites l gs extra rest

def gateResult (acc : Acc) (read : Slot → FrR) (y : FrR) (extra : Nat) (rows : Gates) : Acc :=
  fun b => acc b + y^extra * weighted b y (evalRows read rows)

theorem StateOK.gates (h : StateOK l gs read y acc s) (ok : l.Valid gs)
    (extra : Nat) (rows : Gates) (le : rows.length + extra ≤ l.count)
    (sub : ∀ g ∈ rows, g ∈ gs) :
    StateOK l gs read y (gateResult acc read y extra rows)
      (run (gateWrites l gs extra rows) s) := by
  induction rows generalizing s acc with
  | nil =>
    have e : gateResult acc read y extra [] = acc := by
      funext b; simp [gateResult, evalRows, weighted]
    rw [e]
    exact h
  | cons g rows ih =>
    rw [List.forall_mem_cons] at sub
    rw [List.length_cons] at le
    have hb := ok.2.2.2.2.2.2 g sub.1
    have ha := h.add ok hb (k := rows.length + extra) (by omega) (gate_eval ok.1 h.inputs sub.1)
    rw [gateWrites, run]
    have eq : gateResult acc read y extra (g :: rows) =
        gateResult (bump acc g.1 y (rows.length + extra) (g.2.eval read)) read y extra rows := by
      funext b
      simp only [gateResult, bump, evalRows, List.map_cons, weighted, List.length_map, pow_add]
      ring
    rw [eq]
    exact ih ha (by omega) sub.2

#assert_axioms StateOK.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms StateOK.gates [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
