import Midfall.Compiler.Accumulate

/-! Direct initialization is emitted as a finite sequence of stores.
The power chain starts at one and uses one multiplication per next word. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv VEnv ExecStmt ExecStmts)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

open Midfall.CheckedGenerator.Fold Midfall.LoweringV3.LagrangeRows

def clear (l : Layout) (b : Bucket) : Write := ⟨l.bucket b, .lit 0⟩

def setPrime (l : Layout) : Write := ⟨l.prime, .lit (word r)⟩

def powerStep (l : Layout) (yp : Nat) (n : Nat) : Write :=
  ⟨l.power n, match n with
    | 0 => .lit 1
    | k+1 => .times (.load (l.power k)) (.load yp)⟩

def chain (l : Layout) (yp : Nat) : Nat → List Write
  | 0 => []
  | n+1 => chain l yp n ++ [powerStep l yp n]

def initializeAt (l : Layout) (yp : Nat) : List Write :=
  (l.buckets.map (clear l) ++ [setPrime l]) ++ chain l yp l.count

variable {l : Layout} {gs : Gates} {s : EvmState} {y : FrR}
  {read : Slot → FrR} {yp : Nat}

theorem Ready.writes (h : Ready l gs (heap s) read) (ok : l.Valid gs)
    (ws : List Write) (hi : ∀ w ∈ ws, l.internal w.dst) :
    Ready l gs (heap (run ws s)) read := by
  induction ws generalizing s with
  | nil => exact h
  | cons w ws ih =>
    rw [List.forall_mem_cons] at hi
    exact ih (h.write ok hi.1) hi.2

theorem clear_all (ok : l.Valid gs) (s : EvmState) (bs : List Bucket)
    (sub : ∀ b ∈ bs, b ∈ l.buckets) {b : Bucket} (hb : b ∈ bs) :
    heap (run (bs.map (clear l)) s) (l.bucket b) = 0 := by
  induction bs generalizing s with
  | nil => contradiction
  | cons d ds ih =>
    rw [List.forall_mem_cons] at sub
    rw [List.map_cons, run]
    by_cases tail : b ∈ ds
    · exact ih _ sub.2 tail
    · have eq := (List.mem_cons.mp hb).resolve_right tail
      subst d
      have frame : ∀ w ∈ ds.map (clear l), w.dst < 2^256 ∧ Apart w.dst (l.bucket b) := by
        intro w hw
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp hw
        exact ⟨ok.within (Layout.bucket_internal (sub.2 e he)),
          ok.distinct (sub.2 e he) sub.1 (fun h => tail (h ▸ he))⟩
      rw [run_frame _ _ _ frame]
      exact Write.stored (clear l b) s (ok.within (Layout.bucket_internal sub.1))

theorem prime_internal (l : Layout) : l.internal l.prime := by
  right
  simp only [Layout.prime, Layout.power]
  omega

structure Preparing (l : Layout) (gs : Gates) (read : Slot → FrR)
    (yp : Nat) (y : FrR) (n : Nat) (s : EvmState) : Prop where
  inputs : Ready l gs (heap s) read
  buckets : ∀ b ∈ l.buckets, heap s (l.bucket b) = 0
  prime : heap s l.prime = word r
  challenge : heap s yp = frWord y
  powers : ∀ k < n, heap s (l.power k) = frWord (y^k)

theorem prepare_zero (ok : l.Valid gs) (hy : l.free yp)
    (mem : Ready l gs (heap s) read) (challenge : heap s yp = frWord y) :
    Preparing l gs read yp y 0 (run (l.buckets.map (clear l) ++ [setPrime l]) s) := by
  have ci : ∀ w ∈ l.buckets.map (clear l), l.internal w.dst := by
    intro w hw
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hw
    exact Layout.bucket_internal hb
  have pi : l.internal (setPrime l).dst := prime_internal l
  rw [run_append, run, run]
  refine ⟨(mem.writes ok _ ci).write ok pi, ?_, ?_, ?_, by simp⟩
  · intro b hb
    have sep : Apart (setPrime l).dst (l.bucket b) := by
      left
      have := ok.bucket_range hb
      simp only [setPrime, Layout.prime]
      omega
    rw [Write.frame _ _ (ok.within pi) _ sep]
    exact clear_all ok _ _ (fun _ h => h) hb
  · exact Write.stored (setPrime l) _ (ok.within pi)
  · rw [Write.frame _ _ (ok.within pi) _ (pi.apart hy),
      run_frame _ _ _ (fun w h => ⟨ok.within (ci w h), (ci w h).apart hy⟩), challenge]

theorem Preparing.next (ok : l.Valid gs) (hy : l.free yp) {n : Nat} (hn : n < l.count)
    (h : Preparing l gs read yp y n s) :
    Preparing l gs read yp y (n+1) ((powerStep l yp n).apply s) := by
  have hi : l.internal (powerStep l yp n).dst := Layout.power_internal hn
  have bd := ok.within hi
  refine ⟨h.inputs.write ok hi, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have sep : Apart (powerStep l yp n).dst (l.bucket b) := by
      left
      have := ok.bucket_range hb
      simp only [powerStep, Layout.power]
      omega
    rw [Write.frame _ _ bd _ sep, h.buckets _ hb]
  · have sep : Apart (powerStep l yp n).dst l.prime := by
      left; simp only [powerStep, Layout.power, Layout.prime]; omega
    rw [Write.frame _ _ bd _ sep, h.prime]
  · rw [Write.frame _ _ bd _ (hi.apart hy), h.challenge]
  · intro i hlt
    by_cases eq : i = n
    · subst i
      have stored := Write.stored _ s bd
      refine stored.trans ?_
      cases n with
      | zero => rw [pow_zero]; rfl
      | succ j =>
        have hum : (word (l.power j)).toNat = l.power j :=
          (BitVec.toNat_ofNat _ _).trans
            (Nat.mod_eq_of_lt (ok.within (Layout.power_internal (by omega))))
        simp only [powerStep, Tree.eval, word_free hy, hum, h.powers j (by omega), h.challenge]
        rw [pow_succ]
        exact (frWord_mul (p := r) (by decide) _ _).symm
    · have sep : Apart (powerStep l yp n).dst (l.power i) := by
        left; simp only [powerStep, Layout.power]; omega
      rw [Write.frame _ _ bd _ sep, h.powers i (by omega)]

theorem initialized (ok : l.Valid gs) (hy : l.free yp)
    (mem : Ready l gs (heap s) read) (challenge : heap s yp = frWord y) :
    StateOK l gs read y (fun _ => 0) (run (initializeAt l yp) s) := by
  have all : ∀ n ≤ l.count, Preparing l gs read yp y n
      (run ((l.buckets.map (clear l) ++ [setPrime l]) ++ chain l yp n) s) := by
    intro n
    induction n with
    | zero => intro _; simpa [chain] using prepare_zero ok hy mem challenge
    | succ n ih =>
      intro hn
      rw [chain, ← List.append_assoc, run_append _ [powerStep l yp n], run, run]
      exact (ih (by omega)).next ok hy (by omega)
  have h := all l.count le_rfl
  exact ⟨h.inputs, h.buckets, h.powers, h.prime⟩

#assert_axioms initialized [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
