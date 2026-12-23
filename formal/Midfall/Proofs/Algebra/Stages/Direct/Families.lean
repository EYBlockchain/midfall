import Midfall.Proofs.Algebra.Stages.Direct.Sums
import Midfall.Proofs.Algebra.Stages.Quotient.Weighted

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Families: the calls of the other identities' functions

## Purpose
After the gates the section calls one function for each argument that the circuit has: the
permutation argument, the lookups, the trash arguments. All their identities go to the main sum.
This file proves that the calls add them, if each function's body adds its own. Layer: algebra
(SPEC §10).

## Main definitions
* `Folded l`: the modulus and the powers of `y` are in memory, and the sums are those after `l`.

## Main statements
* `batched_main`, `batched_sel`: identities of the main sum, in a batched sum.
* `family_sem`: a call of one function. `families_sem`: **all calls.**

## Proof strategy
The statement on a body (`FoldsPiece`) speaks of the main sum by Horner's rule: `x` becomes
`x·y + v`. This is what a batched sum does with one more identity. A bucket keeps its word, and its
batched sum is multiplied by `y` for each new identity, which the smaller power of `y` in `Sums`
takes back.

## Assumptions
The functions are in the table, and their bodies add the identities (`FamilyFn`).

## Not covered
The bodies themselves: `families_fold` (`Stages/Quotient/Weighted.lean`).

## References
`Midfall/Gen/Plan/Direct/Functions.lean` (`familyPF`); `Stages/QuotientSum.lean`; PLAN §3, decision
107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen.Direct Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Stages
open Midfall.Assumptions (r)
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient (batched)

/-- **Identities of the main sum, in the batched main sum**: Horner's rule. -/
theorem batched_main (y : Scal) (vs : List Scal) (l : List (Target × Scal)) :
    batched y .main (l ++ vs.map (Target.main, ·)) =
      vs.foldl (fun x v => x * y + v) (batched y .main l) := by
  induction vs generalizing l with
  | nil => simp
  | cons v vs ih =>
      rw [List.map_cons, List.append_cons, ih, batched_snoc]
      simp

/-- **Identities of the main sum, in the batched sum of a bucket**: only a power of `y`. -/
theorem batched_sel (y : Scal) (s : Nat) (vs : List Scal) (l : List (Target × Scal)) :
    batched y (.sel s) (l ++ vs.map (Target.main, ·)) = batched y (.sel s) l * y ^ vs.length := by
  induction vs generalizing l with
  | nil => simp
  | cons v vs ih =>
      rw [List.map_cons, List.append_cons, ih, batched_snoc]
      simp only [reduceCtorEq, ite_false, add_zero, List.length_cons]
      ring

/-- **The store after the identities `l`**: the modulus, the powers of `y`, and the sums. -/
structure Folded (D : Placed r) (y : Scal) (l : List (Target × Scal)) (σ : Store) : Prop where
  /-- The modulus. -/
  modulus : σ (.mem .msm 1) = rW
  /-- The powers. -/
  pow : ∀ k < D.P.m, σ (.mem .spow k) = wd (y ^ k)
  /-- The sums. -/
  sums : Sums D y l σ

section
variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {D : Placed r} {In : Store → Prop} {y : Scal}

/-- **A call of the function of one argument.** -/
theorem family_sem {f : PFn} {l : List (Target × Scal)} {vs : List Scal}
    (hf : FamilyFn C env ω D.P.m y In f l.length vs)
    (hn : C.F.lookup f.name = some f.sig.2) (hm : l.length + vs.length ≤ D.P.m) {V : Vars}
    (hr : look V "q_r" = some rW) {σ : Store} (hi : In σ) (h : Folded D y l σ) :
    ∃ σ', (callPC f).toACode.sem C env ω V σ = .next V σ' ∧
      Folded D y (l ++ vs.map (Target.main, ·)) σ' ∧ ∀ k, ¬ famW k → σ' k = σ k := by
  obtain ⟨cs, hb, hp⟩ := hf.body
  obtain ⟨_, σ', e, ⟨hV', h1, h2, h3⟩, h4⟩ := hp (batched y Target.main l) [("r", rW)] σ
    (by simp [look_cons]) trivial hi ⟨h.sums .main (fun s hs => by cases hs), h.pow, h.modulus⟩
  rw [hV'] at e
  refine ⟨σ', call_run hn hf.params hf.rets hr ⟨[("r", rW)], ?_⟩, ⟨h3, h2, ?_⟩, h4⟩
  · rw [hb, leave_sem _ (by simp [look_cons]), e]
  · intro t ht
    rw [List.length_append, List.length_map]
    cases t with
    | main => rw [batched_main]; exact h1
    | sel s =>
        rw [h4 _ (by simp [famW, numerW, accSlot]), h.sums _ ht, batched_sel, mul_assoc, ← pow_add]
        congr 3; omega

/-- **The calls of the arguments' functions add all their identities** to the main sum. -/
theorem families_sem (hs : Stable famW In) {V : Vars} (hr : look V "q_r" = some rW) :
    ∀ (fs : List (PFn × List Scal)) (l : List (Target × Scal)),
      Numbered (fun f n => FamilyFn C env ω D.P.m y In f.1 n f.2) (fun f => f.2.length)
        l.length fs → (∀ f ∈ fs, C.F.lookup f.1.name = some f.1.sig.2) →
      l.length + (fs.map fun f => f.2.length).sum ≤ D.P.m → ∀ σ, In σ → Folded D y l σ →
      ∃ σ', semL C env ω (toACodeL ((fs.map (·.1)).map callPC)) V σ = .next V σ' ∧
        Folded D y (l ++ (fs.flatMap (·.2)).map (Target.main, ·)) σ' ∧
        ∀ k, ¬ famW k → σ' k = σ k
  | [], l, _, _, _, σ, _, h => ⟨σ, by simp [toACodeL, semL], by simpa using h, fun _ _ => rfl⟩
  | f :: fs, l, hn, hF, hm, σ, hi, h => by
      simp only [List.map_cons, List.sum_cons] at hm
      obtain ⟨σ₁, e₁, h₁, f₁⟩ := family_sem hn.1 (hF f (List.mem_cons_self ..))
        (by omega) hr hi h
      obtain ⟨σ₂, e₂, h₂, f₂⟩ := families_sem hs hr fs (l ++ f.2.map (Target.main, ·))
        (by rw [List.length_append, List.length_map]; exact hn.2)
        (fun g hg => hF g (List.mem_cons_of_mem _ hg))
        (by rw [List.length_append, List.length_map]; omega) σ₁ (hs σ σ₁ f₁ hi) h₁
      refine ⟨σ₂, ?_, ?_, fun k hk => (f₂ k hk).trans (f₁ k hk)⟩
      · simp only [List.map_cons, toACodeL]
        rw [semL_cons_next _ e₁, e₂]
      · rw [List.flatMap_cons, List.map_append, ← List.append_assoc]; exact h₂

end

end Midfall.Proofs.Algebra.Stages.Direct
