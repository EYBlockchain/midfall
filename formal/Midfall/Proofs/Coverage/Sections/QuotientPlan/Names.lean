import Midfall.Proofs.Coverage.Sections.QuotientPlan.Lines

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Names: generated lines at moved addresses

## Purpose
The emitter of the inline and native gates gives the same lines with the same names when the
addresses are moved. Layer: coverage (SPEC §3, §11).

## Main definitions
* `NExpr.up`, `VExpr.up`, `Names.up`, `Seen.up`: the emitter's data, moved.
* `NFits`, `VFits`: the words of an expression or value can be moved.

## Main statements
* `eval_up`, `emit_up`: the value, and its names and lines.
* `fuseLimb7_up`: the replacement of chains of seven products by calls of a helper.
* `eval_fits`, `emit_fits`: the lines read the words of the expression only.

## Proof strategy
The emitter gives a new name to a value unless the same line is there already. Moving is injective,
so two moved lines are equal exactly when the lines are (`qstep_up_inj`), and the names are the
same. The replacement of chains looks at names and constants.

## Assumptions
For the two `…_fits` statements, that the expression's words can be moved.

## Not covered
Nothing.

## References
`Midfall/Ir/Blocks/Quotient/Emit.lean`, `Midfall/Gen/Plan/Quotient/Gate.lean` (`fuseLimb7`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.Gen.Quotient Midfall.Halo2

/-! ### Expressions, moved -/

/-- An expression of the emitter, moved. -/
def _root_.Midfall.Ir.Qvm.NExpr.up (d : Nat) : NExpr → NExpr
  | .col k i rot w => .col k i rot (w.up d)
  | .neg a => .neg (a.up d)
  | .sum a b => .sum (a.up d) (b.up d)
  | .prod a b => .prod (a.up d) (b.up d)
  | .scaled a c => .scaled (a.up d) c
  | .const c => .const c
  | .selector i => .selector i

/-- A value of the emitter, moved. -/
def _root_.Midfall.Ir.Qvm.VExpr.up (d : Nat) : VExpr → VExpr
  | .word x w => .word x (w.up d)
  | .neg a => .neg (a.up d)
  | .add a b => .add (a.up d) (b.up d)
  | .mul a b => .mul (a.up d) (b.up d)
  | .mul3 a b c => .mul3 (a.up d) (b.up d) (c.up d)
  | .pow5 a => .pow5 (a.up d)
  | .lit c => .lit c

/-- **The word's address can be moved**: it has a name, or both addresses are in range. -/
def WordFits (d : Nat) : EvalWord → Prop
  | .at a => InRange a ∧ InRange (a + d)
  | .sym _ _ => True

/-- The words of an expression can be moved. -/
def NFits (d : Nat) : NExpr → Prop
  | .col _ _ _ w => WordFits d w
  | .neg a | .scaled a _ => NFits d a
  | .sum a b | .prod a b => NFits d a ∧ NFits d b
  | .const _ | .selector _ => True

/-- The words of a value can be moved. -/
def VFits (d : Nat) : VExpr → Prop
  | .word _ w => WordFits d w
  | .neg a | .pow5 a => VFits d a
  | .add a b | .mul a b => VFits d a ∧ VFits d b
  | .mul3 a b c => VFits d a ∧ VFits d b ∧ VFits d c
  | .lit _ => True

section
variable {d : Nat}

/-- The plain translation of a moved expression is the moved value. -/
theorem visit_up (e : NExpr) : (e.up d).visit = e.visit.up d := by
  induction e with
  | const | selector | col => rfl
  | neg a ih | scaled a c ih => simp only [NExpr.up, NExpr.visit, VExpr.up, ih]
  | sum a b iha ihb | prod a b iha ihb => simp only [NExpr.up, NExpr.visit, VExpr.up, iha, ihb]

/-- The plain translation reads the words of the expression. -/
theorem visit_fits {e : NExpr} (h : NFits d e) : VFits d e.visit := by
  induction e with
  | const | selector => trivial
  | col => exact h
  | neg a ih => exact ih h
  | scaled a c ih => exact ⟨ih h, trivial⟩
  | sum a b iha ihb | prod a b iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- A term with its coefficient, without the helper: a product takes the coefficient in. -/
theorem scaledTerm_cases (e : NExpr) :
    (∃ a b, e = .prod a b ∧ ∀ c, e.scaledTerm false c =
      if c = 1 then .mul a.visit b.visit else .mul3 a.visit b.visit (.lit c)) ∨
    ((∀ a b, e ≠ .prod a b) ∧ ∀ c, e.scaledTerm false c =
      if c = 1 then e.visit else .mul e.visit (.lit c)) := by
  cases e with
  | prod a b => exact .inl ⟨a, b, rfl, fun _ => rfl⟩
  | _ => exact .inr ⟨fun _ _ h => (by cases h), fun _ => rfl⟩

/-- A term with its coefficient, moved. -/
theorem scaledTerm_up (e : NExpr) (c : Nat) :
    (e.up d).scaledTerm false c = (e.scaledTerm false c).up d := by
  have hv := visit_up (d := d) e
  cases e with
  | prod a b =>
    change (if c = 1 then VExpr.mul (a.up d).visit (b.up d).visit
      else .mul3 (a.up d).visit (b.up d).visit (.lit c)) =
      (if c = 1 then VExpr.mul a.visit b.visit else .mul3 a.visit b.visit (.lit c)).up d
    rw [visit_up, visit_up]; split <;> rfl
  | _ =>
    change (if c = 1 then NExpr.visit (NExpr.up d _)
        else .mul (NExpr.visit (NExpr.up d _)) (.lit c)) =
      (if c = 1 then NExpr.visit _ else .mul (NExpr.visit _) (.lit c)).up d
    rw [hv]; split <;> rfl

/-- A term with its coefficient reads the words of the term. -/
theorem scaledTerm_fits {e : NExpr} (h : NFits d e) (c : Nat) :
    VFits d (e.scaledTerm false c) := by
  have hv := visit_fits h
  rcases scaledTerm_cases e with ⟨a, b, rfl, he⟩ | ⟨-, he⟩ <;> rw [he] <;> split
  exacts [hv, ⟨hv.1, hv.2, trivial⟩, hv, ⟨hv, trivial⟩]

/-- The terms of a moved sum are the moved terms, with the same constant. -/
theorem terms_up (e : NExpr) (k : Nat) :
    (e.up d).terms k = ((e.terms k).1, (e.terms k).2.map fun t => (t.1, t.2.up d)) := by
  induction e generalizing k with
  | const | selector | col => rfl
  | neg a ih | scaled a c ih => exact ih _
  | sum a b iha ihb => simp only [NExpr.up, NExpr.terms, iha, ihb, List.map_append]
  | prod a b => rfl

/-- The terms of a sum read the words of the sum. -/
theorem terms_fits {e : NExpr} (h : NFits d e) (k : Nat) : ∀ t ∈ (e.terms k).2, NFits d t.2 := by
  induction e generalizing k with
  | const => exact fun _ h => absurd h (List.not_mem_nil)
  | selector | col | prod => intro t ht; rw [List.mem_singleton.1 ht]; exact h
  | neg a ih | scaled a c ih => exact ih h _
  | sum a b iha ihb =>
    intro t ht
    exact (List.mem_append.1 ht).elim (iha h.1 _ t) (ihb h.2 _ t)

/-- The sum of moved terms is the moved sum. -/
theorem foldl_up (ts : List (Nat × NExpr)) (v : VExpr) :
    (ts.map fun t => (t.1, t.2.up d)).foldl
        (fun acc t => .add acc (t.2.scaledTerm false t.1)) (v.up d) =
      (ts.foldl (fun acc t => .add acc (t.2.scaledTerm false t.1)) v).up d := by
  induction ts generalizing v with
  | nil => rfl
  | cons t ts ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, scaledTerm_up]
    exact ih (.add v (t.2.scaledTerm false t.1))

/-- The sum of terms reads the words of the terms. -/
theorem foldl_fits {ts : List (Nat × NExpr)} (h : ∀ t ∈ ts, NFits d t.2) {v : VExpr}
    (hv : VFits d v) :
    VFits d (ts.foldl (fun acc t => .add acc (t.2.scaledTerm false t.1)) v) := by
  induction ts generalizing v with
  | nil => exact hv
  | cons t ts ih =>
    exact ih (fun t ht => h t (List.mem_cons_of_mem _ ht))
      ⟨hv, scaledTerm_fits (h t (List.mem_cons_self ..)) _⟩

/-- **The value that the emitter prints** for a moved expression is the moved value. -/
theorem eval_up (e : NExpr) : (e.up d).eval false = (e.eval false).up d := by
  have hf : ((e.terms 1).2.map fun t => (t.1, t.2.up d)).filter (fun t => t.1 ≠ 0) =
      ((e.terms 1).2.filter fun t => t.1 ≠ 0).map fun t => (t.1, t.2.up d) := List.filter_map
  unfold NExpr.eval
  simp only [terms_up, hf, List.map_map, List.map_eq_nil_iff]
  rw [show ((Prod.fst : Nat × NExpr → Nat) ∘ fun t : Nat × NExpr => (t.1, t.2.up d)) = Prod.fst
    from rfl]
  split
  · exact visit_up e
  · generalize (e.terms 1).2.filter (fun t => t.1 ≠ 0) = ts
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [List.map_cons, sumV, scaledTerm_up]
      rw [← foldl_up]
      congr 1
      split <;> rfl

/-- The printed value reads the words of the expression. -/
theorem eval_fits {e : NExpr} (h : NFits d e) : VFits d (e.eval false) := by
  unfold NExpr.eval
  dsimp only
  split
  · exact visit_fits h
  · have H : ∀ t ∈ (e.terms 1).2.filter (fun t => t.1 ≠ 0), NFits d t.2 := fun t ht =>
      terms_fits h 1 t (List.mem_filter.1 ht).1
    revert H
    generalize (e.terms 1).2.filter (fun t => t.1 ≠ 0) = ts
    intro H
    cases ts with
    | nil => trivial
    | cons t ts =>
      have h1 := scaledTerm_fits (H t (List.mem_cons_self ..)) t.1
      refine foldl_fits (fun t ht => H t (List.mem_cons_of_mem _ ht)) ?_
      split
      exacts [h1, ⟨trivial, h1⟩]

/-! ### Names -/

/-- The lines so far, moved. -/
def _root_.Midfall.Ir.Qvm.Names.up (d : Nat) (n : Names) : Names :=
  { n with lines := n.lines.map (QStep.up d) }

/-- Two different steps are different after moving. -/
theorem qstep_up_inj : Function.Injective (QStep.up d) := by
  intro a b h
  cases a <;> cases b <;> simp_all [QStep.up]

/-- A step binds the same name after moving. -/
theorem dst_up (s : QStep) : (s.up d).dst = s.dst := by cases s <;> rfl

/-- **A value finds its line, moved.** `f` is the line, `f'` the line moved. -/
theorem bind_up (n : Names) {f f' : String → QStep} (h : ∀ x, f' x = (f x).up d)
    (x : Option String) : (n.up d).bind f' x = ((n.bind f x).1, (n.bind f x).2.up d) := by
  have hf : (n.up d).lines.find? (fun s => s = f' s.dst) =
      (n.lines.find? fun s => s = f s.dst).map (QStep.up d) := by
    rw [Names.up, List.find?_map]
    congr 1
    congr 1
    funext s
    simp only [Function.comp, dst_up, h, qstep_up_inj.eq_iff]
  unfold Names.bind
  rw [hf]
  cases n.lines.find? fun s => s = f s.dst with
  | some s => simp only [Option.map_some, dst_up]
  | none =>
    cases x with
    | some x =>
      simp only [Option.map_none, Names.up, List.map_append, List.map_cons, List.map_nil, h]
    | none =>
      simp only [Option.map_none, Names.fresh, Names.up, List.map_append, List.map_cons,
        List.map_nil, h]

/-- Binding one more value keeps every line movable. -/
theorem bind_fits {n : Names} (hn : ∀ s ∈ n.lines, StepFits d s) {f : String → QStep}
    (h : ∀ x, StepFits d (f x)) (x : Option String) :
    ∀ s ∈ (n.bind f x).2.lines, StepFits d s := by
  unfold Names.bind
  split
  · exact hn
  · split
    all_goals
      intro s hs
      rcases List.mem_append.1 hs with hs | hs
      · exact hn s hs
      · rw [List.mem_singleton.1 hs]; exact h _

/-- **The names and lines of a moved value**: the same names, the same lines, moved. The emitter
    reuses a line by equality of lines, which moving keeps. -/
theorem emit_up (v : VExpr) (n : Names) :
    (v.up d).emit (n.up d) = ((v.emit n).1, (v.emit n).2.up d) := by
  induction v generalizing n with
  | lit c => exact bind_up n (by intro _; rfl) none
  | word x w => cases w <;> exact bind_up n (by intro _; rfl) (some x)
  | neg a ih | pow5 a ih =>
    simp only [VExpr.up, VExpr.emit, ih]; exact bind_up _ (by intro _; rfl) none
  | add a b iha ihb | mul a b iha ihb =>
    simp only [VExpr.up, VExpr.emit, iha, ihb]; exact bind_up _ (by intro _; rfl) none
  | mul3 a b c iha ihb ihc =>
    simp only [VExpr.up, VExpr.emit, iha, ihb, ihc]; exact bind_up _ (by intro _; rfl) none

/-- The lines of a value read its words only. -/
theorem emit_fits {v : VExpr} (h : VFits d v) {n : Names} (hn : ∀ s ∈ n.lines, StepFits d s) :
    ∀ s ∈ (v.emit n).2.lines, StepFits d s := by
  induction v generalizing n with
  | lit c => exact bind_fits hn (by intro _; trivial) none
  | word x w =>
    refine bind_fits hn (fun _ => ?_) (some x)
    cases w with
    | «at» a => exact .inr ⟨rfl, h.1, h.2⟩
    | sym s a => exact .inl ⟨s, rfl⟩
  | neg a ih | pow5 a ih => exact bind_fits (ih h hn) (by intro _; trivial) none
  | add a b iha ihb | mul a b iha ihb =>
    exact bind_fits (ihb h.2 (iha h.1 hn)) (by intro _; trivial) none
  | mul3 a b c iha ihb ihc =>
    exact bind_fits (ihc h.2.2 (ihb h.2.1 (iha h.1 hn))) (by intro _; trivial) none

/-! ### Chains of limbs -/

/-- What was seen, moved. -/
def _root_.Midfall.Gen.Quotient.Seen.up (d : Nat) (s : Seen) : Seen :=
  { s with keep := s.keep.map (QStep.up d), rest := s.rest.map (QStep.up d) }

/-- A multiplication by a known constant is seen after moving: it has no address. -/
theorem mulBy_up (K : Known) (c : Nat) (s : QStep) : mulBy K c (s.up d) = mulBy K c s := by
  cases s <;> rfl

/-- The constants known after a line are the same after moving. -/
theorem known_up (K : Known) (s : QStep) : K.add (s.up d) = K.add s := by cases s <;> rfl

/-- The search for the next multiplication goes over the same lines, moved. -/
theorem nextMul_up (c n : Nat) (s : Seen) :
    nextMul c n (s.up d) = (nextMul c n s).map fun r => (r.1, r.2.1, r.2.2.up d) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    obtain ⟨k, K, r⟩ := s
    cases r with
    | nil => rfl
    | cons l r =>
      simp only [nextMul, Seen.up, List.map_cons, mulBy_up, known_up]
      cases mulBy K c l with
      | some x => rfl
      | none =>
        have := ih ⟨k ++ [l], K.add l, r⟩
        simpa only [Seen.up, List.map_append, List.map_cons, List.map_nil] using this

/-- The chain of seven multiplications is found at the same lines, moved. -/
theorem chain_up (cs : List Nat) (acc : Option String) (s : Seen) :
    chain cs acc (s.up d) = (chain cs acc s).map fun r => (r.1, r.2.1, r.2.2.1, r.2.2.2.up d) := by
  induction cs generalizing acc s with
  | nil => rfl
  | cons c cs ih =>
    simp only [chain, nextMul_up]
    cases nextMul c 5 s with
    | none => rfl
    | some r =>
      obtain ⟨m, a, k, K, r⟩ := r
      cases r with
      | nil => rfl
      | cons l r =>
        cases l with
        | add x a b =>
          simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some, Seen.up, List.map_cons,
            QStep.up]
          cases summand m a b with
          | none => rfl
          | some o =>
            simp only [Option.bind_some]
            by_cases hg : acc.all (· = o) = true
            · simp only [hg, guard_true, Option.pure_def, Option.bind_some]
              split
              · rfl
              · have := ih (some x) ⟨k, K, r⟩
                simp only [Seen.up] at this
                rw [this]
                cases chain cs (some x) ⟨k, K, r⟩ <;> rfl
            · simp only [hg]; rfl
        | _ => rfl

/-- One chain is replaced by one call, with the same lines around it, moved. -/
theorem fuseChain_up (w : Bool) (K : Known) (ls : List QStep) :
    fuseChain w K (ls.map (QStep.up d)) = (fuseChain w K ls).map (Seen.up d) := by
  have := chain_up (d := d) (limb7Coeffs w) none ⟨[], K, ls⟩
  simp only [Seen.up, List.map_nil] at this
  unfold fuseChain
  rw [this]
  cases chain (limb7Coeffs w) none ⟨[], K, ls⟩ with
  | none => rfl
  | some r =>
    obtain ⟨x, a0, as, s⟩ := r
    simp only [Option.map_some]
    split
    · next h => cases h; simp [Seen.up, QStep.up]
    · next h =>
      split
      · next h' => cases h'; exact absurd rfl (h _ _ _ _ _ _ _ _ _)
      · rfl

/-- **The replacement of chains by calls of the helper** gives the same lines, moved. -/
theorem fuseLimb7_up (n : Nat) (K : Known) (ls : List QStep) :
    fuseLimb7 n K (ls.map (QStep.up d)) = (fuseLimb7 n K ls).map (QStep.up d) := by
  induction n generalizing K ls with
  | zero => rfl
  | succ n ih =>
    cases ls with
    | nil => rfl
    | cons l ls =>
      have h1 := fun w => fuseChain_up (d := d) w K (l :: ls)
      simp only [List.map_cons] at h1
      simp only [List.map_cons, fuseLimb7, h1, known_up, ih]
      have : ((fuseChain false K (l :: ls)).map (Seen.up d)).orElse
          (fun _ => (fuseChain true K (l :: ls)).map (Seen.up d)) =
          ((fuseChain false K (l :: ls)).orElse fun _ => fuseChain true K (l :: ls)).map
            (Seen.up d) := by
        cases fuseChain false K (l :: ls) <;> rfl
      rw [this]
      cases (fuseChain false K (l :: ls)).orElse fun _ => fuseChain true K (l :: ls) with
      | none => rfl
      | some s => simp only [Option.map_some, Seen.up, ih, List.map_append]

end

end Midfall.Proofs.Coverage.QuotientPlan
