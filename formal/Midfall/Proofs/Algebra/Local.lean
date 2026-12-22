import Midfall.Ir.PCode
import Midfall.Ir.Names
import Midfall.Proofs.Algebra.Field.Word

/-!
# Midfall.Proofs.Algebra.Local: rules for the meaning of straight-line field code

## Purpose
A block of the algebra part is a list of `let` and assignments whose variables hold words of field
elements, with families of names (`dx_0`, `dx_1`, …) whose number depends on the circuit. This file
gives the rules by which such a block's meaning is computed for every number: how a block's own
variables sit in front of the outer ones, which names a piece of code can change, the value of an
expression in the field, and the three shapes the generator prints (a family of `let`s, an
accumulator, a walk back). Nothing here is about one block. Layer: algebra (SPEC §3, §11).

## Main definitions
* `stem y`: the name `y` without its final digits: `stem "dx_12" = "dx_"`.
* `Grows N A₀ A`: the block's own variables went from `A₀` to `A` and only names in `N` changed.
* `In S y`: the stem of `y` is in the list `S` (the usual `N`).
* `Holds W y a`: in the variables `W`, the name `y` holds the word of the field element `a`.
* `Ev env W σ e a`: the expression `e` evaluates to the word of `a`.
* `Runs …`: a list of statements ends normally, with the block's own variables changed and nothing
  else.

## Main statements
* `stem_idx`: an indexed name has the stem of its base. Two names with different stems differ, and
  for closed bases this is decided by evaluation.
* `Ev.mul`, `Ev.add`, `Ev.sub`, `Ev.var`: the value of the printed field operations.
* `Runs.let`, `Runs.let0`, `Runs.assign`, `Runs.append`: one statement, and sequencing.
* `runs_up`, `runs_down`: **an unrolled block, forwards and backwards, by an invariant.**
* `runs_lets`: **a family `let b_i := e_i`**, each value possibly using the earlier ones.
* `runs_acc`: **an accumulator** `x := e_k(x)`, `k ∈ l`: its value is the fold.

## Proof strategy
Statements about a block's own variables are facts about the function `look A`; a `let` and an
assignment both update that function at one name. The rules for unrolled blocks are inductions on
the number of iterations.

## Assumptions
None.

## References
SPEC §5.6, §8, §11; `Midfall.Proofs.Algebra.Rules` (`semL_append_next`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-! ### Names by their stem -/

/-- `y` without its final decimal digits, as characters in reverse order. -/
def stem (y : String) : List Char := y.toList.reverse.dropWhile Char.isDigit

/-- **An indexed name has the stem of its base**, whatever the index. -/
theorem stem_idx (b : String) (i : Nat) : stem (idxName b i) = stem b := by
  have h : ∀ (l m : List Char), (∀ c ∈ l, c.isDigit) →
      (l ++ m).dropWhile Char.isDigit = m.dropWhile Char.isDigit := by
    intro l m hl
    induction l with
    | nil => rfl
    | cons c l ih =>
        rw [List.cons_append, List.dropWhile_cons, ite_eq_left (hl c (by simp)),
          ih fun d hd => hl d (by simp [hd])]
  rw [stem, idxName, String.toList_append, toList_toString, List.reverse_append]
  exact h _ _ fun c hc => Nat.isDigit_of_mem_toDigits (by decide) (by decide)
    (List.mem_reverse.mp hc)

/-- The stem of `y` is that of one of the names `S`. -/
def In (S : List String) (y : String) : Prop := ∃ b ∈ S, stem y = stem b

/-- Decided by evaluation: this is what makes facts about closed names free. -/
instance (S : List String) (y : String) : Decidable (In S y) := by unfold In; infer_instance

/-- An indexed name is in `S` exactly when its base is: this turns a question about every index into
    a closed one, decided by evaluation. -/
theorem in_idx (S : List String) (b : String) (i : Nat) : In S (idxName b i) ↔ In S b := by
  simp only [In, stem_idx]

/-- An indexed name is not in `S` when its base is not. -/
theorem not_in_idx {S : List String} {b : String} (i : Nat) (h : ¬ In S b := by decide) :
    ¬ In S (idxName b i) := fun hc => h ((in_idx S b i).mp hc)

/-- More stems. -/
theorem In.mono {S T : List String} {y : String} (h : In S y) (i : S ⊆ T := by decide) : In T y :=
  h.elim fun b hb => ⟨b, i hb.1, hb.2⟩

/-! ### A block's own variables -/

/-- **Only names in `N` changed** when the block's own variables went from `A₀` to `A`. -/
def Grows (N : String → Prop) (A₀ A : Vars) : Prop := ∀ y, ¬ N y → look A y = look A₀ y

/-- Lookup in the block's own variables, then in the outer ones. -/
theorem look_append (A V : Vars) (y : String) : look (A ++ V) y = (look A y).or (look V y) := by
  induction A with
  | nil => simp [look]
  | cons p A ih =>
      rw [List.cons_append, look_cons, look_cons, ih]
      by_cases h : p.1 = y <;> simp [h]

/-- An unchanged name reads the same through the outer variables. -/
theorem Grows.look {N : String → Prop} {A₀ A : Vars} (h : Grows N A₀ A) (V : Vars) {y : String}
    (hy : ¬ N y) : look (A ++ V) y = look (A₀ ++ V) y := by
  rw [look_append, look_append, h y hy]

/-- Nothing changed. -/
theorem Grows.refl (N : String → Prop) (A : Vars) : Grows N A A := fun _ _ => rfl

/-- Fewer names changed than said. -/
theorem Grows.mono {N N' : String → Prop} {A₀ A : Vars} (h : Grows N A₀ A)
    (i : ∀ y, N y → N' y) : Grows N' A₀ A := fun y hy => h y fun hn => hy (i y hn)

/-- Two steps, the names changed by each being in `N`. -/
theorem Grows.trans {N N₁ N₂ : String → Prop} {A₀ A₁ A₂ : Vars} (h₁ : Grows N₁ A₀ A₁)
    (h₂ : Grows N₂ A₁ A₂) (i₁ : ∀ y, N₁ y → N y) (i₂ : ∀ y, N₂ y → N y) : Grows N A₀ A₂ :=
  fun y hy => (h₂ y fun h => hy (i₂ y h)).trans (h₁ y fun h => hy (i₁ y h))

/-- An assignment to one of the block's own variables does not touch the outer ones. -/
theorem vset_own {A : Vars} {x : String} (V : Vars) (v : U256) (h : look A x ≠ none) :
    vset (A ++ V) x v = vset A x v ++ V := by
  induction A with
  | nil => exact absurd rfl h
  | cons p A ih =>
      obtain ⟨y, w⟩ := p
      by_cases hy : y = x
      · simp [vset, hy]
      · rw [look_cons, ite_eq_right hy] at h
        simp [vset, hy, ih h]

/-- An assignment to an outer variable passes the block's own ones. -/
theorem vset_outer {A : Vars} {x : String} (V : Vars) (v : U256) (h : look A x = none) :
    vset (A ++ V) x v = A ++ vset V x v := by
  induction A with
  | nil => rfl
  | cons p A ih =>
      obtain ⟨y, w⟩ := p
      rw [look_cons] at h
      by_cases hy : y = x
      · simp [hy] at h
      · rw [ite_eq_right hy] at h
        simp [vset, hy, ih h]

/-- Leaving a block drops its own variables. -/
theorem restoreV_own (V A V' : Vars) (h : V'.length = V.length) : restoreV V (A ++ V') = V' := by
  simp [restoreV, h]

/-! ### Values in the field -/

/-- `y` holds the word of `a`. -/
def Holds (W : Vars) (y : String) (a : Scal) : Prop := look W y = some (wd a)

/-- A value among the block's own variables is seen through the outer ones. -/
theorem Holds.own {A : Vars} {y : String} {a : Scal} (h : Holds A y a) (V : Vars) :
    Holds (A ++ V) y a := by rw [Holds] at h ⊢; rw [look_append, h]; rfl

/-- A variable just declared. -/
theorem Holds.new (A : Vars) (y : String) (a : Scal) : Holds ((y, wd a) :: A) y a := by
  simp [Holds, look_cons]

/-- A variable just assigned. -/
theorem Holds.set {A : Vars} {y : String} {a : Scal} (h : Holds A y a) (b : Scal) :
    Holds (vset A y (wd b)) y b := look_vset_same A y _ (mem_of_look h)

/-- An unchanged name keeps its value. -/
theorem Holds.keep {N : String → Prop} {A₀ A : Vars} {y : String} {a : Scal} (h : Holds A₀ y a)
    (hg : Grows N A₀ A) (hy : ¬ N y) : Holds A y a := (hg y hy).trans h

/-- The expression `e` evaluates to the word of `a`, for the variables `W` and the store `σ`. -/
def Ev (env : ExecEnv) (W : Vars) (σ : Store) (e : PExpr) (a : Scal) : Prop :=
  e.toAExpr.eval env W σ = wd a

section Ev
variable {env : ExecEnv} {W : Vars} {σ : Store} {e f : PExpr} {a b : Scal}

/-- A variable. -/
theorem Ev.var {y : String} (h : Holds W y a) : Ev env W σ (pv y) a := by
  rw [Holds] at h; simp only [Ev, PExpr.toAExpr, AExpr.eval, h, Option.getD_some]

/-- The literal 1. -/
theorem Ev.one : Ev env W σ (pd 1) 1 := by
  rw [Ev, wd, ZMod.val_one]; rfl

/-- The literal 0. -/
theorem Ev.zero : Ev env W σ (pd 0) 0 := by
  rw [Ev, wd, ZMod.val_zero]; rfl

/-- `mulmod(e, f, r)`. -/
theorem Ev.mul (hr : look W "r" = some rW) (h : Ev env W σ e a) (h' : Ev env W σ f b) :
    Ev env W σ (pmulmod e f (pv "r")) (a * b) := by
  simp only [Ev, PExpr.toAExpr, AExpr.eval, hr, Option.getD_some] at *
  rw [h, h', wd_mul]

/-- `addmod(e, f, r)`. -/
theorem Ev.add (hr : look W "r" = some rW) (h : Ev env W σ e a) (h' : Ev env W σ f b) :
    Ev env W σ (.op3 .addmod e f (pv "r")) (a + b) := by
  simp only [Ev, PExpr.toAExpr, AExpr.eval, hr, Option.getD_some] at *
  rw [h, h', wd_add]

/-- `addmod(e, sub(r, f), r)`. -/
theorem Ev.sub (hr : look W "r" = some rW) (h : Ev env W σ e a) (h' : Ev env W σ f b) :
    Ev env W σ (.op3 .addmod e (.op2 .sub (pv "r") f) (pv "r")) (a - b) := by
  simp only [Ev, PExpr.toAExpr, AExpr.eval, hr, Option.getD_some] at *
  rw [h, h', wd_sub]

end Ev

/-! ### Running a list of statements -/

section Runs
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {V : Vars} {σ : Store}

/-- **The statements `cs` end normally**, changing only the block's own variables, from `A₀` to
    `A`; the outer variables `V` and the store `σ` are unchanged. -/
def Runs (C : Ctx) (env : ExecEnv) (ω : Oracle) (V : Vars) (σ : Store) (cs : List PCode)
    (A₀ A : Vars) : Prop :=
  semL C env ω (toACodeL cs) (A₀ ++ V) σ = .next (A ++ V) σ

/-- Sequencing. -/
theorem Runs.append {cs ds : List PCode} {A₀ A₁ A₂ : Vars} (h : Runs C env ω V σ cs A₀ A₁)
    (h' : Runs C env ω V σ ds A₁ A₂) : Runs C env ω V σ (cs ++ ds) A₀ A₂ := by
  rw [Runs, toACodeL_append, semL_append_next _ h]; exact h'

/-- `let x := e`, for any word. -/
theorem Runs.letW {A : Vars} {x : String} {e : PExpr} {w : U256}
    (h : e.toAExpr.eval env (A ++ V) σ = w) :
    Runs C env ω V σ [.letE x e] A ((x, w) :: A) := by
  simp only [Runs, toACodeL, PCode.toACode, semL, ACode.sem, List.cons_append, h]

/-- `let x := e`, for the word of a field element. -/
theorem Runs.let {A : Vars} {x : String} {e : PExpr} {a : Scal} (h : Ev env (A ++ V) σ e a) :
    Runs C env ω V σ [.letE x e] A ((x, wd a) :: A) := .letW h

/-- `let x`, without a value: the word 0. -/
theorem Runs.let0 (A : Vars) (x : String) : Runs C env ω V σ [.let0 x] A ((x, 0) :: A) := rfl

/-- `x := e`, for one of the block's own variables. -/
theorem Runs.assign {A : Vars} {x : String} {e : PExpr} {a c : Scal} (hx : Holds A x c)
    (h : Ev env (A ++ V) σ e a) : Runs C env ω V σ [.assign x e] A (vset A x (wd a)) := by
  simp only [Runs, toACodeL, PCode.toACode, semL, ACode.sem]
  rw [show e.toAExpr.eval env (A ++ V) σ = wd a from h, vset_own V _ (by rw [hx]; simp)]

/-- A `let` changes its name only. -/
theorem grows_let (A : Vars) (x : String) (v : U256) : Grows (· = x) A ((x, v) :: A) :=
  fun y hy => by rw [look_cons, ite_eq_right (Ne.symm hy)]

/-- An assignment changes its name only. -/
theorem grows_assign (A : Vars) (x : String) (v : U256) : Grows (· = x) A (vset A x v) :=
  fun y hy => look_vset_ne A x y v (Ne.symm hy)

/-- **An unrolled block, forwards.** If group `k < m` takes variables with `I k` to variables with
    `I (k + 1)`, then the `m` groups take `I 0` to `I m`. -/
theorem runs_up (g : Nat → List PCode) (I : Nat → Vars → Prop) : ∀ (m : Nat),
    (∀ k < m, ∀ A, I k A → ∃ A', Runs C env ω V σ (g k) A A' ∧ I (k + 1) A') → ∀ A₀, I 0 A₀ →
      ∃ A, Runs C env ω V σ ((List.range m).flatMap g) A₀ A ∧ I m A
  | 0, _, A₀, h => ⟨A₀, rfl, h⟩
  | m + 1, hs, A₀, h => by
      obtain ⟨A₁, h₁, i₁⟩ := runs_up g I m (fun k hk => hs k (by omega)) A₀ h
      obtain ⟨A₂, h₂, i₂⟩ := hs m (by omega) A₁ i₁
      refine ⟨A₂, ?_, i₂⟩
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      exact h₁.append h₂

/-- **An unrolled block, backwards**: groups `m - 1, …, 0`, from `I m` to `I 0`. -/
theorem runs_down (g : Nat → List PCode) (I : Nat → Vars → Prop) : ∀ (m : Nat),
    (∀ k < m, ∀ A, I (k + 1) A → ∃ A', Runs C env ω V σ (g k) A A' ∧ I k A') → ∀ A₀, I m A₀ →
      ∃ A, Runs C env ω V σ ((List.range m).reverse.flatMap g) A₀ A ∧ I 0 A
  | 0, _, A₀, h => ⟨A₀, rfl, h⟩
  | m + 1, hs, A₀, h => by
      obtain ⟨A₁, h₁, i₁⟩ := hs m (by omega) A₀ h
      obtain ⟨A₂, h₂, i₂⟩ := runs_down g I m (fun k hk => hs k (by omega)) A₁ i₁
      refine ⟨A₂, ?_, i₂⟩
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.flatMap_append,
        List.flatMap_singleton]
      exact h₁.append h₂

/-- **A family of `let`s**, `let b_{j+s} := e_j` for `j < m`: afterwards every `b_i`, `i < m + s`,
    holds its value `a i`, and nothing else changed. `s` is where the family starts; the names below
    `s` are bound already. The value of `e_j` may use the `b_i` before it. -/
theorem runs_lets (b : String) (s : Nat) (e : Nat → PExpr) (a : Nat → Scal) (A₀ : Vars) (m : Nat)
    (h₀ : ∀ i < s, Holds A₀ (idxName b i) (a i))
    (h : ∀ j < m, ∀ A, Grows (In [b]) A₀ A → (∀ i < j + s, Holds (A ++ V) (idxName b i) (a i)) →
      Ev env (A ++ V) σ (e j) (a (j + s))) :
    ∃ A, Runs C env ω V σ ((List.range m).map fun j => .letE (idxName b (j + s)) (e j)) A₀ A ∧
      (∀ i < m + s, Holds A (idxName b i) (a i)) ∧ Grows (In [b]) A₀ A := by
  have hb : ∀ i, In [b] (idxName b i) := fun i => (in_idx _ _ _).mpr ⟨b, by simp, rfl⟩
  have := runs_up (C := C) (env := env) (ω := ω) (V := V) (σ := σ)
    (fun j => [.letE (idxName b (j + s)) (e j)])
    (fun j A => (∀ i < j + s, Holds A (idxName b i) (a i)) ∧ Grows (In [b]) A₀ A) m
    (fun j hj A hA => ⟨_, Runs.let (h j hj A hA.2 fun i hi => (hA.1 i hi).own V),
      fun i hi => by
        by_cases hij : i = j + s
        · subst hij; exact .new ..
        · exact (hA.1 i (by omega)).keep (grows_let _ _ _) fun he => hij (idxName_inj he),
      hA.2.trans (grows_let _ _ _) (fun _ hy => hy) (fun y hy => hy ▸ hb _)⟩)
    A₀ ⟨by simpa using h₀, .refl _ _⟩
  rw [List.map_eq_flatMap]; exact this

/-- **An accumulator**: the assignments `x := e_k`, `k ∈ l`, where `e_k` has the value `g c k` when
    `x` holds `c`. Afterwards `x` holds the fold of `g` over `l`, and nothing else changed. -/
theorem runs_acc (x : String) (e : Nat → PExpr) (g : Scal → Nat → Scal) (A₀ : Vars) :
    ∀ (l : List Nat) (c : Scal) (A : Vars), Grows (· = x) A₀ A → Holds A x c →
    (∀ k ∈ l, ∀ A c, Grows (· = x) A₀ A → Holds (A ++ V) x c → Ev env (A ++ V) σ (e k) (g c k)) →
    ∃ A', Runs C env ω V σ (l.map fun k => .assign x (e k)) A A' ∧ Holds A' x (l.foldl g c) ∧
      Grows (· = x) A₀ A'
  | [], c, A, hg, hx, _ => ⟨A, rfl, hx, hg⟩
  | k :: l, c, A, hg, hx, h => by
      have h₁ := Runs.assign (C := C) (ω := ω) hx (h k (by simp) A c hg (hx.own V))
      obtain ⟨A', h₂, h₃, h₄⟩ := runs_acc x e g A₀ l (g c k) (vset A x (wd (g c k)))
        (hg.trans (grows_assign _ _ _) (fun _ h => h) fun _ h => h) (hx.set _)
        (fun k' hk' => h k' (by simp [hk']))
      exact ⟨A', h₁.append h₂, h₃, h₄⟩

/-- One statement that may reject, then a list: the shape of an inversion inside a block. -/
theorem semL_reject_or {p : Prop} [Decidable p] {x : ACode} (cs : List ACode) {V V' : Vars}
    {σ σ' : Store} (h : x.sem C env ω V σ = if p then .reject else .next V' σ') :
    semL C env ω (x :: cs) V σ = if p then .reject else semL C env ω cs V' σ' := by
  by_cases hp : p <;> simp only [semL, h, hp, ite_true, ite_false]

end Runs

end Midfall.Proofs.Algebra
