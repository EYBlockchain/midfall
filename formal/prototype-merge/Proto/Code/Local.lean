import Proto.Code.Code

/-!
# Proto.Code.Local: the meaning reads the oracle only at the code's own sites

## Purpose
The locality lemma the merged soundness theorem needs to sequence code with calls: when the site
pass gives a piece of code the sites `[lo, hi)`, its meaning at two oracles that agree on
`[lo, hi)` is the same. Sequencing then merges the oracle chosen for the first part with the one
chosen for the rest (`Proto.Code.Stmt`, `soundL_cons`; `Proto.Code.Loop`).

## Main definitions
* `AgreeOn lo hi ω ω'`: the two oracles agree at the sites `[lo, hi)`.

## Main statements
* `sites_local` / `sitesL_local`: the site pass's interval is increasing, and the meaning depends
  on the oracle only inside it.
* `loop_local`: the same for the iterations of a loop.

## Proof strategy
Structural recursion on the nested inductive `ACode`, as the meaning is defined; the loop by
induction on the number of iterations. No check is involved: the site pass visits all code, so
the lemma needs no invariant.

## Assumptions
None.

## References
Round 2's `CSpec.onlySites` (the same property, there a field proved per block); SPEC §3.3
step 2 (merging choices of failing sites).
-/
set_option autoImplicit false

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- The two oracles agree at every site of `[lo, hi)`. -/
def AgreeOn (lo hi : Nat) (ω ω' : Oracle) : Prop := ∀ s, lo ≤ s → s < hi → ω s = ω' s

/-- Agreement on an interval gives agreement on a sub-interval. -/
theorem AgreeOn.sub {lo hi lo' hi' : Nat} {ω ω' : Oracle} (h : AgreeOn lo hi ω ω') (h1 : lo ≤ lo')
    (h2 : hi' ≤ hi) : AgreeOn lo' hi' ω ω' := fun s a b => h s (by omega) (by omega)

/-- **The loop's iterations.** If the site pass of each body and post block is increasing and
    their meanings agree on their intervals, the same holds for the iterations. -/
theorem loop_local {ω ω' : Oracle} (fb fp : Nat → Nat → Option Nat)
    (bR bR' pR pR' : Nat → Vars → Store → Res)
    (hb : ∀ i n m, fb i n = some m → n ≤ m ∧ (AgreeOn n m ω ω' → ∀ V σ, bR i V σ = bR' i V σ))
    (hp : ∀ i n m, fp i n = some m → n ≤ m ∧ (AgreeOn n m ω ω' → ∀ V σ, pR i V σ = pR' i V σ)) :
    ∀ k i n m, loopSites fb fp k i n = some m → n ≤ m ∧ (AgreeOn n m ω ω' → ∀ V σ,
      forIter (iterStep bR pR) k i V σ = forIter (iterStep bR' pR') k i V σ) := by
  -- Strategy: induction on the number of iterations; one iteration is the body then the post
  -- block, each on its own sub-interval.
  intro k
  induction k with
  | zero => intro i n m h; cases h; exact ⟨Nat.le_refl _, fun _ _ _ => rfl⟩
  | succ k ih =>
      intro i n m h
      simp only [loopSites] at h
      split at h
      · cases h
      rename_i m1 h1
      split at h
      · cases h
      rename_i m2 h2
      obtain ⟨l1, e1⟩ := hb i n m1 h1
      obtain ⟨l2, e2⟩ := hp i m1 m2 h2
      obtain ⟨l3, e3⟩ := ih (i + 1) m2 m h
      refine ⟨by omega, fun hag V σ => ?_⟩
      simp only [forIter, iterStep]
      rw [e1 (hag.sub (Nat.le_refl _) (by omega))]
      cases bR' i V σ with
      | next Vb σb =>
          simp only
          rw [e2 (hag.sub l1 (by omega))]
          cases pR' i Vb σb with
          | next Vp σp => exact e3 (hag.sub (by omega) (Nat.le_refl _)) _ _
          | _ => rfl
      | _ => rfl

mutual
/-- **Locality of one statement.** If the site pass takes `x` from counter `lo` to `hi`, then
    `lo ≤ hi`, and the meaning of `x` at two oracles agreeing on `[lo, hi)` is the same, for every
    context, call environment, variables and store.
    * No hypothesis on the check: the site pass visits dead code too.
    * Used in: sequencing and loops of the soundness theorem, and `Proto.Code.Mono`. -/
theorem sites_local (C : Ctx) : (x : ACode) → ∀ lo hi, x.sites lo = some hi →
    lo ≤ hi ∧ ∀ ω ω', AgreeOn lo hi ω ω' → ∀ env V σ, x.sem C env ω V σ = x.sem C env ω' V σ
  | .callRevert s io, lo, hi, h => by
      simp only [ACode.sites] at h
      split at h
      · cases h; rename_i hs; subst hs
        refine ⟨by omega, fun ω ω' hag env V σ => ?_⟩
        simp only [ACode.sem, hag s (Nat.le_refl _) (by omega)]
      · cases h
  | .callFlag s x io, lo, hi, h => by
      simp only [ACode.sites] at h
      split at h
      · cases h; rename_i hs; subst hs
        refine ⟨by omega, fun ω ω' hag env V σ => ?_⟩
        simp only [ACode.sem, hag s (Nat.le_refl _) (by omega)]
      · cases h
  | .block b, lo, hi, h => by
      obtain ⟨hl, he⟩ := sitesL_local C b lo hi h
      exact ⟨hl, fun ω ω' hag env V σ => by simp only [ACode.sem, he ω ω' hag env V σ]⟩
  | .ifNZ c b, lo, hi, h => by
      obtain ⟨hl, he⟩ := sitesL_local C b lo hi h
      exact ⟨hl, fun ω ω' hag env V σ => by simp only [ACode.sem, he ω ω' hag env V σ]⟩
  | .forN k init c post body, lo, hi, h => by
      simp only [ACode.sites] at h
      split at h
      · cases h
      rename_i m hm
      obtain ⟨l1, e1⟩ := sitesL_local C init lo m hm
      refine ⟨?_, fun ω ω' hag env V σ => ?_⟩
      · exact Nat.le_trans l1 (loop_local (ω := fun _ => fun _ _ => none) (ω' := fun _ => fun _ _ => none) _ _
          (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject)
          (fun i n m' h' => ⟨(sitesL_local C (body i) n m' h').1, fun _ _ _ => rfl⟩)
          (fun i n m' h' => ⟨(sitesL_local C (post i) n m' h').1, fun _ _ _ => rfl⟩) k 0 m hi h).1
      · have hL := loop_local (ω := ω) (ω' := ω') _ _
          (fun i W τ => blockRes W (semL C env ω (body i) W τ))
          (fun i W τ => blockRes W (semL C env ω' (body i) W τ))
          (fun i W τ => blockRes W (semL C env ω (post i) W τ))
          (fun i W τ => blockRes W (semL C env ω' (post i) W τ))
          (fun i n m' h' => ⟨(sitesL_local C (body i) n m' h').1, fun hag' W τ => by
            simp only [(sitesL_local C (body i) n m' h').2 ω ω' hag' env W τ]⟩)
          (fun i n m' h' => ⟨(sitesL_local C (post i) n m' h').1, fun hag' W τ => by
            simp only [(sitesL_local C (post i) n m' h').2 ω ω' hag' env W τ]⟩) k 0 m hi h
        simp only [ACode.sem]
        rw [e1 ω ω' (hag.sub (Nat.le_refl _) hL.1) env V σ]
        split
        · rw [hL.2 (hag.sub l1 (Nat.le_refl _))]
        · rfl
  | .call decl rets f args inst, lo, hi, h => by
      obtain ⟨hl, he⟩ := sitesL_local C inst lo hi h
      exact ⟨hl, fun ω ω' hag env V σ => by simp only [ACode.sem, he ω ω' hag env]⟩
  | .letE .., lo, hi, h | .assign .., lo, hi, h | .store .., lo, hi, h | .copyCd .., lo, hi, h
  | .copyM .., lo, hi, h | .revert0, lo, hi, h | .leave, lo, hi, h | .opaque _, lo, hi, h
  | .ret .., lo, hi, h => by
      simp only [ACode.sites, Option.some.injEq] at h
      exact ⟨h ▸ Nat.le_refl _, fun _ _ _ _ _ _ => rfl⟩
/-- **Locality of a list.** -/
theorem sitesL_local (C : Ctx) : (cs : List ACode) → ∀ lo hi, sitesL cs lo = some hi →
    lo ≤ hi ∧ ∀ ω ω', AgreeOn lo hi ω ω' → ∀ env V σ, semL C env ω cs V σ = semL C env ω' cs V σ
  | [], lo, hi, h => by
      simp only [sitesL, Option.some.injEq] at h
      exact ⟨h ▸ Nat.le_refl _, fun _ _ _ _ _ _ => rfl⟩
  | c :: cs, lo, hi, h => by
      simp only [sitesL] at h
      split at h
      · cases h
      rename_i m hm
      obtain ⟨l1, e1⟩ := sites_local C c lo m hm
      obtain ⟨l2, e2⟩ := sitesL_local C cs m hi h
      refine ⟨by omega, fun ω ω' hag env V σ => ?_⟩
      simp only [semL]
      rw [e1 ω ω' (hag.sub (Nat.le_refl _) l2) env V σ]
      split
      · exact e2 ω ω' (hag.sub l1 (Nat.le_refl _)) env _ _
      · rfl
end

/-- The site pass of a loop's iterations is increasing. -/
theorem loopSites_mono (C : Ctx) (body post : Nat → List ACode) (k i n m : Nat)
    (h : loopSites (fun i n => sitesL (body i) n) (fun i n => sitesL (post i) n) k i n = some m) :
    n ≤ m :=
  (loop_local (ω := fun _ => fun _ _ => none) (ω' := fun _ => fun _ _ => none) _ _
    (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject) (fun _ _ _ => .reject)
    (fun i n m' h' => ⟨(sitesL_local C (body i) n m' h').1, fun _ _ _ => rfl⟩)
    (fun i n m' h' => ⟨(sitesL_local C (post i) n m' h').1, fun _ _ _ => rfl⟩) k i n m h).1

/-- The site pass of a statement is increasing. -/
theorem sites_mono (C : Ctx) (x : ACode) {lo hi : Nat} (h : x.sites lo = some hi) : lo ≤ hi :=
  (sites_local C x lo hi h).1

/-- `Keep` on the later interval gives agreement on the earlier one. -/
theorem Keep.agree {lo mid hi : Nat} {ω1 ω2 : Oracle} (h : Keep mid hi ω1 ω2) :
    AgreeOn lo mid ω2 ω1 := fun s _ hs => h s (Or.inl hs)

end Proto.AC
