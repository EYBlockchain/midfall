import Midfall.Gen.Plan.Direct.Tree
import Midfall.Proofs.Algebra.Stages.Direct.Loose

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Tree: the lines of an expression compute its value

## Purpose
The third pass of the direct quotient's compiler (`Direct.gen`) makes lines from an expression. This
file proves that the lines leave the expression's value in the variable that the pass was asked to
write, and change nothing else that is read later. Layer: algebra (SPEC §10).

## Main definitions
* `HelperCall.Gives`: a call of a helper returns a given value and writes nothing.
* `holes`: the values of the calls in an expression.
* `LinesGive`: **lines that leave a value in variable `k`.**

## Main statements
* `calls_small`: an expression that is written in one line has at most one call.
* `px_val`: an expression in one line has its value.
* `gen_gives`: **the lines of an expression leave its value in variable `k`**, write no memory, and
  keep the variables below `k` and all others.

## Proof strategy
A variable does not always hold the canonical representative: `sub(r, x)` is `r` if `x` is 0. So the
proof uses the weaker relation `Loose` (`Loose.lean`). Each operation takes loose words to a loose
word, and `addmod` and `mulmod` give canonical ones.

`gen` is one recursion, so `gen_gives` is one induction. An expression in one line is `px_val` and
one statement (`small_gives`); the other cases compose the lines of the parts.

## Assumptions
None beyond the hypotheses of the theorems: the evaluations that the expression reads are in memory,
and each call returns its value.

## Not covered
The helpers themselves: `Stages/Direct/Helpers.lean`.

## References
`Midfall/Gen/Plan/Direct/Tree.lean`; PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra
open Midfall.Assumptions (r)

/-! ### Names -/

/-- Two variables with different numbers have different names. -/
theorem reg_inj {i j : Nat} (h : reg i = reg j) : i = j := by
  have h1 : ∀ i j : Nat, reg i = reg j → i ≠ 0 → j ≠ 0 := by
    rintro i j h hi rfl
    simp only [reg, hi, ite_false, ite_true] at h
    have h2 := congrArg stem h
    rw [stem_idx] at h2
    revert h2; decide
  by_cases hi : i = 0
  · by_cases hj : j = 0
    · omega
    · exact absurd hi (h1 j i h.symm hj)
  · have hj := h1 i j h hi
    simp only [reg, hi, hj, ite_false] at h
    exact idxName_inj h

/-- The name of a variable has the stem `e` or `t`. -/
theorem reg_ne {x : String} (h : stem x ≠ stem "e" ∧ stem x ≠ stem "t") (i : Nat) : reg i ≠ x := by
  rintro rfl
  by_cases hi : i = 0
  · subst hi; exact h.1 rfl
  · exact h.2 (by simp only [reg, hi, ite_false, stem_idx])

/-- No variable of the lines is called `r`. -/
theorem reg_ne_r (i : Nat) : reg i ≠ "r" := reg_ne (by decide) i

/-- No variable of the lines is called like the call in a line. -/
theorem reg_ne_hole (i : Nat) : reg i ≠ hole := reg_ne (by decide) i

/-! ### Calls -/

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle)

/-- **The call `h` returns the canonical representative of `a`**, from the store `σ`, and leaves the
    store as it is. -/
def HelperCall.Gives (σ : Store) (h : HelperCall) (a : Scal) : Prop :=
  ∃ sig, C.F.lookup h.fn = some sig ∧ ∀ V, ∃ Ve,
    blockRes (fnEnv sig ((h.args.map PExpr.toAExpr).map (AExpr.eval env V σ)))
      (semL C env ω (toACodeL h.inst)
        (fnEnv sig ((h.args.map PExpr.toAExpr).map (AExpr.eval env V σ))) σ) = .next Ve σ ∧
    (look Ve (sig.rets.headD "")).getD 0 = wd a

end

/-- **The values of the calls in an expression**, in the order of `callOf`. -/
def holes (ρ : Read → Scal) : DExpr Scal → List Scal
  | .neg a => holes ρ a
  | .add a b | .mul a b => holes ρ a ++ holes ρ b
  | .sum cs v => [(DExpr.sum cs v).den ρ]
  | .pairs cs x y => [(DExpr.pairs cs x y).den ρ]
  | _ => []

section
variable (D : Placed r)

/-- A call counts as four nodes. -/
theorem calls_size (g : Nat) (e : DExpr Scal) : 4 * (callOf D g e).length ≤ e.size.1 := by
  induction e with
  | neg a iha => simp only [callOf, DExpr.size]; omega
  | add a b iha ihb | mul a b iha ihb =>
      simp only [callOf, DExpr.size, List.length_append]; omega
  | _ => simp [callOf, DExpr.size]

/-- **An expression that is written in one line has at most one call**, because it has at most seven
    nodes. -/
theorem calls_small {g : Nat} {e : DExpr Scal} (h : e.small = true) :
    (callOf D g e).length ≤ 1 := by
  have := calls_size D g e
  simp only [DExpr.small, Bool.and_eq_true, decide_eq_true_eq] at h
  omega

/-! ### An expression in one line -/

variable {D} {env : ExecEnv} {σ : Store} {ρ : Read → Scal}

/-- **An expression in one line has its value**, if its evaluations are in memory, `r` is the
    modulus, and the variable that stands for the call has the call's value. -/
theorem px_val {W : Vars} (hr : look W "r" = some rW) : ∀ {e : DExpr Scal},
    (∀ s ∈ e.reads, σ (.mem "data" (D.dataAt s)) = wd (ρ s)) → (∀ a ∈ holes ρ e, Has W hole a) →
    Loose ((px D e).toAExpr.eval env W σ) (e.den ρ) := by
  intro e
  induction e with
  | const c =>
      intro _ _
      have : (constPX D c).toAExpr.eval env W σ = wd c := by unfold constPX; split <;> rfl
      rw [px, this]
      exact loose_wd c
  | one =>
      intro _ _
      have : (pd 1).toAExpr.eval env W σ = wd 1 := by rw [wd, ZMod.val_one]; rfl
      rw [px, this]
      exact loose_wd 1
  | read s =>
      intro h _
      have : (px D (.read s)).toAExpr.eval env W σ = wd (ρ s) := h s (by simp [DExpr.reads])
      rw [this]
      exact loose_wd _
  | neg a iha =>
      intro h h'
      simpa [px, PExpr.toAExpr, AExpr.eval, hr, DExpr.den] using (iha h h').neg
  | add a b iha ihb =>
      intro h h'
      have := (iha (fun s hs => h s (by simp [DExpr.reads, hs])) fun v hv =>
        h' v (by simp [holes, hv])).add (ihb (fun s hs => h s (by simp [DExpr.reads, hs]))
          fun v hv => h' v (by simp [holes, hv]))
      simp only [px, PExpr.toAExpr, AExpr.eval, hr, Option.getD_some, this]
      exact loose_wd _
  | mul a b iha ihb =>
      intro h h'
      have := (iha (fun s hs => h s (by simp [DExpr.reads, hs])) fun v hv =>
        h' v (by simp [holes, hv])).mul (ihb (fun s hs => h s (by simp [DExpr.reads, hs]))
          fun v hv => h' v (by simp [holes, hv]))
      simp only [px, PExpr.toAExpr, AExpr.eval, hr, Option.getD_some, this]
      exact loose_wd _
  | sum cs v => intro _ h; exact (h _ (by simp [holes])).eval
  | pairs cs x y => intro _ h; exact (h _ (by simp [holes])).eval

end

/-! ### Lines -/

section
variable (C : Ctx) (env : ExecEnv) (ω : Oracle) (σ : Store)

/-- The first `d` variables of the lines are declared. -/
def Bound (V : Vars) (d : Nat) : Prop := ∀ i < d, reg i ∈ V.map Prod.fst

/-- **Lines that leave the value `a` in variable `k`.**

    In words: let `d ≥ k` be the number of variables that are declared before, and `r` the modulus.
    Then the lines end normally; variable `k` has a word of `a`; the store is the same; and every
    name but those of the variables from `k` on has the value it had. The number of declared
    variables is as `Lines` counts it, and is more than `k`. -/
def LinesGive (ls : Lines) (k : Nat) (a : Scal) : Prop :=
  ∀ d V, k ≤ d → Bound V d → look V "r" = some rW →
    ∃ V', semL C env ω (toACodeL (ls d).1) V σ = .next V' σ ∧ Has V' (reg k) a ∧
      (∀ y, (∀ i, k ≤ i → y ≠ reg i) → look V' y = look V y) ∧
      k < (ls d).2 ∧ d ≤ (ls d).2 ∧ Bound V' (ls d).2

variable {C env ω σ}

/-- A variable just declared or assigned: what the environment is afterwards. -/
theorem set_reg {V : Vars} {k d : Nat} {w : U256} {a : Scal} (hk : k ≤ d) (hb : Bound V d)
    (hw : Loose w a) :
    let V' := if d ≤ k then (reg k, w) :: V else vset V (reg k) w
    Has V' (reg k) a ∧ (∀ y, (∀ i, k ≤ i → y ≠ reg i) → look V' y = look V y) ∧
      k < max d (k + 1) ∧ d ≤ max d (k + 1) ∧ Bound V' (max d (k + 1)) := by
  dsimp only
  split
  · refine ⟨⟨w, by simp [look_cons], hw⟩, fun y hy => ?_, by omega, by omega, fun i hi => ?_⟩
    · rw [look_cons, ite_eq_right (Ne.symm (hy k le_rfl))]
    · rcases Nat.lt_or_ge i d with h | h
      · exact List.mem_cons_of_mem _ (hb i h)
      · rw [show i = k by omega]; exact List.mem_cons_self
  · refine ⟨⟨w, look_vset_same _ _ _ (hb k (by omega)), hw⟩, fun y hy => ?_, by omega, by omega,
      fun i hi => ?_⟩
    · exact look_vset_ne _ _ _ _ (Ne.symm (hy k le_rfl))
    · rw [vset_names]; exact hb i (by omega)

/-- **One assignment.** If the expression has the value `a` once the variable that stands for the
    call has the call's value, then the line leaves `a` in variable `k`. -/
theorem lineOf_run {k : Nat} {e : PExpr} {s : String} {calls : List HelperCall} {as : List Scal}
    {a : Scal} (hc : List.Forall₂ (HelperCall.Gives C env ω σ) calls as) (h1 : calls.length ≤ 1)
    {d : Nat} {V : Vars} (hk : k ≤ d) (hb : Bound V d)
    (he : ∀ W, (∀ y, y ≠ hole → look W y = look V y) → (∀ b ∈ as, Has W hole b) →
      Loose (e.toAExpr.eval env W σ) a) :
    ∃ V', semL C env ω (toACodeL (lineOf k e s calls d).1) V σ = .next V' σ ∧ Has V' (reg k) a ∧
      (∀ y, (∀ i, k ≤ i → y ≠ reg i) → look V' y = look V y) ∧
      k < (lineOf k e s calls d).2 ∧ d ≤ (lineOf k e s calls d).2 ∧
      Bound V' (lineOf k e s calls d).2 := by
  -- Strategy: without a call the line is a `let` or an assignment; with one, the call's meaning
  -- gives the value of the variable that stands for it. Then `set_reg`.
  cases hc with
  | nil =>
      refine ⟨_, ?_, set_reg hk hb (he V (fun _ _ => rfl) (by simp))⟩
      by_cases h : d ≤ k <;>
        simp [lineOf, h, toACodeL, PCode.toACode, semL, ACode.sem]
  | @cons h b calls as hh hc =>
      obtain rfl : calls = [] := by
        cases calls with
        | nil => rfl
        | cons => simp at h1
      obtain ⟨sig, h2, h3⟩ := hh
      obtain ⟨Ve, h4, h5⟩ := h3 V
      cases hc
      have h6 := he ((hole, wd b) :: V) (fun y hy => by rw [look_cons, ite_eq_right (Ne.symm hy)])
        (by simpa using ⟨wd b, by simp [look_cons], loose_wd b⟩)
      refine ⟨_, ?_, set_reg hk hb h6⟩
      simp only [lineOf, toACodeL, PCode.toACode, semL, ACode.sem, h2, h4, h5]
      by_cases h : d ≤ k <;> simp [h]

/-- Lines after which one assignment follows. -/
theorem LinesGive.line {ls : Lines} {k : Nat} {u a : Scal} (hl : LinesGive C env ω σ ls k u)
    {e : PExpr} {s : String} {calls : List HelperCall} {as : List Scal}
    (hc : List.Forall₂ (HelperCall.Gives C env ω σ) calls as) (h1 : calls.length ≤ 1)
    (he : ∀ W, look W "r" = some rW → Has W (reg k) u → (∀ b ∈ as, Has W hole b) →
      Loose (e.toAExpr.eval env W σ) a) :
    LinesGive C env ω σ (ls.then (lineOf k e s calls)) k a := by
  intro d V hk hb hr
  obtain ⟨V₁, e₁, v₁, f₁, k₁, d₁, b₁⟩ := hl d V hk hb hr
  obtain ⟨V₂, e₂, v₂, f₂, k₂, d₂, b₂⟩ := lineOf_run (s := s) hc h1 k₁.le b₁ fun W hW hh =>
    he W ((hW _ (by decide)).trans ((f₁ _ fun i _ => (reg_ne_r i).symm).trans hr))
      (v₁.of_look (hW _ (reg_ne_hole k))) hh
  refine ⟨V₂, ?_, v₂, fun y hy => (f₂ y hy).trans (f₁ y hy), k₂, d₁.trans d₂, b₂⟩
  simp only [Lines.then, toACodeL_append]
  rw [semL_append_next _ e₁]
  exact e₂

/-- **Lines for two operands**, the first into variable `k`, the second into the next one, and one
    assignment. -/
theorem LinesGive.two {la lb : Lines} {k : Nat} {u v a : Scal} (ha : LinesGive C env ω σ la k u)
    (hb : LinesGive C env ω σ lb (k + 1) v) {e : PExpr} {s : String}
    (he : ∀ W, look W "r" = some rW → Has W (reg k) u → Has W (reg (k + 1)) v →
      Loose (e.toAExpr.eval env W σ) a) :
    LinesGive C env ω σ ((la.then lb).then (lineOf k e s)) k a := by
  intro d V hk hd hr
  obtain ⟨V₁, e₁, v₁, f₁, k₁, d₁, b₁⟩ := ha d V hk hd hr
  have hr₁ := (f₁ _ fun i _ => (reg_ne_r i).symm).trans hr
  obtain ⟨V₂, e₂, v₂, f₂, k₂, d₂, b₂⟩ := hb _ V₁ k₁ b₁ hr₁
  obtain ⟨V₃, e₃, v₃, f₃, k₃, d₃, b₃⟩ := lineOf_run (C := C) (ω := ω) (s := s) .nil (by simp)
    (show k ≤ _ by omega) b₂ fun W hW _ =>
      he W ((hW _ (by decide)).trans ((f₂ _ fun i _ => (reg_ne_r i).symm).trans hr₁))
        (v₁.of_look ((hW _ (reg_ne_hole k)).trans
          (f₂ _ fun i hi h => by have := reg_inj h; omega)))
        (v₂.of_look (hW _ (reg_ne_hole _)))
  refine ⟨V₃, ?_, v₃, fun y hy => (f₃ y hy).trans ((f₂ y fun i hi => hy i (by omega)).trans
    (f₁ y hy)), k₃, by exact (d₁.trans d₂).trans d₃, b₃⟩
  simp only [Lines.then, toACodeL_append]
  rw [semL_append_next _ (V' := V₂) (σ' := σ) (by rw [semL_append_next _ e₁]; exact e₂)]
  exact e₃

end

/-! ### The pass -/

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {σ : Store} {D : Placed r} {ρ : Read → Scal}
  {g : Nat}

/-- **What the lines of an expression need**: the evaluations that it reads are in memory, and its
    calls return the values of their sums. -/
structure Ready (C : Ctx) (env : ExecEnv) (ω : Oracle) (D : Placed r) (ρ : Read → Scal) (g : Nat)
    (σ : Store) (e : DExpr Scal) : Prop where
  /-- The evaluations. -/
  reads : ∀ s ∈ e.reads, σ (.mem "data" (D.dataAt s)) = wd (ρ s)
  /-- The calls. -/
  calls : List.Forall₂ (HelperCall.Gives C env ω σ) (callOf D g e) (holes ρ e)

/-- The number of calls is the number of their values. -/
theorem holes_length (e : DExpr Scal) : (callOf D g e).length = (holes ρ e).length := by
  induction e with
  | neg a iha => exact iha
  | add a b iha ihb | mul a b iha ihb => simp [callOf, holes, iha, ihb]
  | _ => rfl

/-- Two lists of related pairs, from one. -/
theorem forall₂_split {α β : Type} {R : α → β → Prop} : ∀ {l l' : List α} {m m' : List β},
    l.length = m.length → List.Forall₂ R (l ++ l') (m ++ m') →
      List.Forall₂ R l m ∧ List.Forall₂ R l' m'
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | [], _, _ :: _, _, h, _ => by simp at h
  | _ :: _, _, [], _, h, _ => by simp at h
  | a :: l, l', b :: m, m', h, h' => by
      rw [List.cons_append, List.cons_append] at h'
      cases h' with
      | cons h1 h2 =>
          obtain ⟨h3, h4⟩ := forall₂_split (by simpa using h) h2
          exact ⟨.cons h1 h3, h4⟩

/-- The two parts of a sum or a product. -/
theorem Ready.split {a b : DExpr Scal}
    (hr : ∀ s ∈ a.reads ++ b.reads, σ (.mem "data" (D.dataAt s)) = wd (ρ s))
    (hc : List.Forall₂ (HelperCall.Gives C env ω σ) (callOf D g a ++ callOf D g b)
      (holes ρ a ++ holes ρ b)) :
    Ready C env ω D ρ g σ a ∧ Ready C env ω D ρ g σ b := by
  obtain ⟨h1, h2⟩ := forall₂_split (holes_length a) hc
  exact ⟨⟨fun s hs => hr s (by simp [hs]), h1⟩, ⟨fun s hs => hr s (by simp [hs]), h2⟩⟩

/-- **An expression in one line.** -/
theorem small_gives {e : DExpr Scal} (h : Ready C env ω D ρ g σ e) (hs : e.small = true) (k : Nat)
    (s : String) : LinesGive C env ω σ (lineOf k (px D e) s (callOf D g e)) k (e.den ρ) := by
  intro d V hk hb hr
  exact lineOf_run h.calls (calls_small D hs) hk hb fun W hW hh =>
    px_val ((hW _ (by decide)).trans hr) h.reads hh

/-- The lines of a small expression are one line. -/
theorem gen_small {e : DExpr Scal} (hs : e.small = true) (k : Nat) :
    gen D g e k = lineOf k (px D e) s!"{reg k} = {sym D g e}" (callOf D g e) := by
  rw [gen.eq_def, ite_eq_left hs]

/-- The operator of a line, on words and on scalars. -/
def opF : Op3 → Scal → Scal → Scal
  | .addmod => (· + ·)
  | .mulmod => (· * ·)

/-- An operation on loose words. -/
theorem loose_op (o : Op3) {W : Vars} (hr : look W "r" = some rW) {x y : PExpr} {a b : Scal}
    (hx : Loose (x.toAExpr.eval env W σ) a) (hy : Loose (y.toAExpr.eval env W σ) b) :
    Loose ((PExpr.op3 o x y (pv "r")).toAExpr.eval env W σ) (opF o a b) := by
  simp only [PExpr.toAExpr, AExpr.eval, hr, Option.getD_some]
  cases o
  · rw [hx.add hy]; exact loose_wd _
  · rw [hx.mul hy]; exact loose_wd _

/-- **A sum or a product of two expressions**, one of which at least is not small. -/
theorem binary_gives (o : Op3) (sgn : String) {a b : DExpr Scal} {la lb : Nat → Lines}
    (ra : Ready C env ω D ρ g σ a) (rb : Ready C env ω D ρ g σ b)
    (ha : ∀ k, LinesGive C env ω σ (la k) k (a.den ρ))
    (hb : b.small = false → ∀ k, LinesGive C env ω σ (lb k) k (b.den ρ)) (k : Nat) :
    LinesGive C env ω σ (binary D g o sgn a b la lb k) k (opF o (a.den ρ) (b.den ρ)) := by
  unfold binary
  dsimp only
  split
  · next hs =>
      exact (ha k).line rb.calls (calls_small D hs) fun W hr hu hh =>
        loose_op o hr hu.eval (px_val hr rb.reads hh)
  · next hs =>
      have hs : b.small = false := by simpa using hs
      split
      · next hs' =>
          exact (hb hs k).line ra.calls (calls_small D hs') fun W hr hu hh =>
            loose_op o hr (px_val hr ra.reads hh) hu.eval
      · exact (ha k).two (hb hs (k + 1)) fun W hr hu hv => loose_op o hr hu.eval hv.eval

/-- **The lines of an expression leave its value in variable `k`.**

    In words: let the evaluations that the expression `e` reads be in memory with the values `ρ`,
    and let each call in it return the value of its sum. Then the lines of `gen` end normally, and
    variable `k` has a word of the value of `e`: at most `r`, and in the right class. The lines
    write no memory and change no variable but those from number `k` on.

    What it does not say: that the word is the canonical representative. A negation can give `r`.

    Used by `identity_adds`. -/
theorem gen_gives (e : DExpr Scal) (h : Ready C env ω D ρ g σ e) (k : Nat) :
    LinesGive C env ω σ (gen D g e k) k (e.den ρ) := by
  -- Strategy: induction. `gen` looks two levels deep at a sum with a negation, so the statement for
  -- `-b` is proved together with the one for `b`.
  suffices H : ∀ e : DExpr Scal, (Ready C env ω D ρ g σ e →
      ∀ k, LinesGive C env ω σ (gen D g e k) k (e.den ρ)) ∧
      (∀ b, e = .neg b → Ready C env ω D ρ g σ b →
        ∀ k, LinesGive C env ω σ (gen D g b k) k (b.den ρ)) from (H e).1 h k
  clear h k e
  intro e
  induction e with
  | const _ | one | read _ | sum _ _ | pairs _ _ _ =>
      refine ⟨fun h k => ?_, fun _ h => by cases h⟩
      rw [gen_small (by simp [DExpr.small, DExpr.size])]
      exact small_gives h (by simp [DExpr.small, DExpr.size]) k _
  | neg a iha =>
      refine ⟨fun h k => ?_, fun b hb => by cases hb; exact iha.1⟩
      rw [gen]
      split
      · next hs => exact small_gives h hs k _
      · refine (iha.1 ⟨h.reads, h.calls⟩ k).line .nil (by simp) fun W hr hu _ => ?_
        simpa [PExpr.toAExpr, AExpr.eval, hr, DExpr.den] using (hu.eval (env := env) (σ := σ)).neg
  | mul a b iha ihb =>
      refine ⟨fun h k => ?_, fun _ h => by cases h⟩
      obtain ⟨ra, rb⟩ := Ready.split h.reads h.calls
      rw [gen]
      split
      · next hs => exact small_gives h hs k _
      · exact binary_gives .mulmod "*" ra rb (iha.1 ra) (fun _ => ihb.1 rb) k
  | add a b iha ihb =>
      refine ⟨fun h k => ?_, fun _ h => by cases h⟩
      obtain ⟨ra, rb⟩ := Ready.split h.reads h.calls
      by_cases hs : (DExpr.add a b).small = true
      · rw [gen_small hs]; exact small_gives h hs k _
      · cases b with
        | neg b =>
            rw [gen, ite_eq_right hs]
            split
            · next hs' =>
                exact binary_gives .addmod "+" ra rb (iha.1 ra)
                  (fun h => by rw [hs'] at h; cases h) k
            · have := (iha.1 ra k).two (ihb.2 b rfl ⟨rb.reads, rb.calls⟩ (k + 1))
                (s := s!"{reg k} = {reg k} - {reg (k + 1)}") fun W hr hu hv =>
                  loose_op .addmod hr hu.eval (y := .op2 .sub (pv "r") (pv (reg (k + 1))))
                    (by simpa [PExpr.toAExpr, AExpr.eval, hr] using
                      (hv.eval (env := env) (σ := σ)).neg)
              exact this
        | _ =>
            rw [gen, ite_eq_right hs]
            exact binary_gives .addmod "+" ra rb (iha.1 ra) (fun _ => ihb.1 rb) k
            all_goals simp

end

end Midfall.Proofs.Algebra.Stages.Direct
