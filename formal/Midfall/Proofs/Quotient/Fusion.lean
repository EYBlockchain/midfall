import Midfall.Proofs.Quotient.Names

/-!
# Midfall.Proofs.Quotient.Fusion: the fusion of seven-limb chains keeps the result

## Purpose
In a gate computed as Yul, a chain of seven limbs becomes one call of a helper, and the names of its
products and partial sums disappear (`fuseLimb7`, `Midfall/Gen/Plan/Quotient/Gate.lean`). Rust does
not test whether a later line still reads one of them (`docs/contract-improvements.md`, F20); the
Lean generator does (`unbound`). This file proves that the test is enough. Layer: algebra (SPEC §3),
for the generator (§7.4).

## Main definitions
* `Solves`: the values `E` satisfy every line of a list, read as equations.
* `Knows`: the constants noted on the way are the values of their names.

## Main statements
* `solves_unique`: lines that read only names bound before have at most one solution.
* `fuseLimb7_solves`: **values that satisfy the lines satisfy the fused lines.**

## Proof strategy
Lines that never bind a name twice are equations, and the values after them are a solution. The
fused lines are lines of the same list and calls whose equation follows from those of the chain, so
the same values solve them. When every name read is bound before (`unbound` is none), the solution
is what running the lines gives. No argument about which names were removed is needed.

## Assumptions
None beyond the hypotheses of the theorems.

## References
SPEC §7.4; PLAN §3; `docs/contract-improvements.md` F20.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen.Quotient

variable {m : Nat → U256} {E : String → U256} {D : String → Prop}

/-- **The values `E` satisfy every line**: each name has the value its line computes from `E`. And
    every name bound satisfies `D`. -/
def Solves (m : Nat → U256) (E : String → U256) (D : String → Prop) (ls : List QStep) : Prop :=
  ∀ s ∈ ls, E s.dst = s.den m E ∧ D s.dst

/-- **Lines that read only names bound before compute the solution**: if `E` satisfies the lines
    and no name is read that is not bound (`h`), the name `res` has the value `E res` after them,
    from any values `E0` that agree with `E` on the names `bound` before. -/
theorem solves_unique {res : String} : ∀ (ls : List QStep) (bound : List String)
    (E0 : String → U256), Solves m E D ls → (∀ x ∈ bound, E0 x = E x) →
    unbound res bound ls = none → stepsDen m ls E0 res = E res := by
  intro ls
  induction ls with
  | nil =>
      intro bound E0 _ hb h
      simp only [unbound, ite_eq_left_iff, reduceCtorEq, imp_false, not_not] at h
      exact hb res h
  | cons s ls ih =>
      intro bound E0 hs hb h
      simp only [unbound] at h
      split at h
      · cases h
      · next hr =>
          have hr : ∀ x ∈ s.reads, x ∈ bound := by simpa using hr
          refine ih (s.dst :: bound) _ (fun t ht => hs t (List.mem_cons_of_mem _ ht)) ?_ h
          intro x hx
          split
          · next e =>
              rw [stepDen_congr m s fun x hx => hb x (hr x hx), ← (hs s (by simp)).1, e]
          · next e => exact hb x ((List.mem_cons.mp hx).resolve_left (Ne.symm e))

/-! ### The chain -/

/-- `addmod` is commutative. -/
theorem addR_comm (a b : U256) : addR a b = addR b a := by
  simp only [addR, Op3.eval, Nat.add_comm]

/-- `mulmod` is commutative. -/
theorem mulR_comm (a b : U256) : mulR a b = mulR b a := by
  simp only [mulR, Op3.eval, Nat.mul_comm]

/-- **The constants noted are the values of their names.** -/
def Knows (E : String → U256) (K : Known) : Prop :=
  ∀ a c, K.lookup a = some c → E a = BitVec.ofNat 256 c

/-- What holds of the lines passed over, the constants and the lines left. -/
structure Good (m : Nat → U256) (E : String → U256) (D : String → Prop) (s : Seen) : Prop where
  /-- The lines that stay. -/
  keep : Solves m E D s.keep
  /-- The constants. -/
  known : Knows E s.known
  /-- The lines left. -/
  rest : Solves m E D s.rest

/-- One more line is noted. -/
theorem Knows.add {K : Known} (h : Knows E K) {s : QStep} (hs : E s.dst = s.den m E) :
    Knows E (K.add s) := by
  cases s with
  | const x c f =>
      intro a c' ha
      simp only [Known.add, List.lookup_cons] at ha
      split at ha
      · next e => rw [beq_iff_eq] at e; subst e; cases ha; exact hs
      · exact h a c' ha
  | _ => exact h

/-- **A product by the constant `c`** is one. -/
theorem mulBy_spec {K : Known} (h : Knows E K) {c : Nat} {s : QStep} {x : String} {a : QArg}
    (hs : E s.dst = s.den m E) (hm : mulBy K c s = some (x, a)) :
    s.dst = x ∧ E x = mulR (BitVec.ofNat 256 c) (a.den E) := by
  unfold mulBy at hm
  split at hm
  · split at hm
    · next hk => cases hm; exact ⟨rfl, by rw [← h _ _ hk]; exact hs⟩
    · split at hm
      · next hk => cases hm; exact ⟨rfl, by rw [← h _ _ hk, mulR_comm]; exact hs⟩
      · cases hm
  · split at hm
    · next hk => cases hm; exact ⟨rfl, by rw [← h _ _ hk, mulR_comm]; exact hs⟩
    · cases hm
  · cases hm

/-- The next product by `c` is one, and the lines before it are kept. -/
theorem nextMul_spec {c : Nat} {x : String} {a : QArg} {s' : Seen} : ∀ {n : Nat} {s : Seen},
    Good m E D s → nextMul c n s = some (x, a, s') →
      Good m E D s' ∧ E x = mulR (BitVec.ofNat 256 c) (a.den E) := by
  intro n
  induction n with
  | zero => intro s _ h; cases h
  | succ n ih =>
      intro s g h
      unfold nextMul at h
      split at h
      · cases h
      · next l ls hr =>
          have hl := g.rest l (by simp [hr])
          have hls : Solves m E D ls := fun t ht => g.rest t (by simp [hr, ht])
          split at h
          · next y b hm =>
              cases h
              exact ⟨⟨g.keep, g.known, hls⟩, (mulBy_spec g.known hl.1 hm).2⟩
          · refine ih ⟨fun t ht => ?_, g.known.add hl.1, hls⟩ h
            rcases List.mem_append.mp ht with ht | ht
            · exact g.keep t ht
            · rw [List.mem_singleton.mp ht]; exact hl

/-- **The chain is the running sum**: the last name has the value of the first summand plus the
    products by the coefficients. When a running sum `acc` was given, it is that first summand. -/
theorem chain_spec : ∀ {cs : List Nat} {acc : Option String} {s s' : Seen} {x a0 : String}
    {as : List QArg}, Good m E D s → chain cs acc s = some (x, a0, as, s') →
      Good m E D s' ∧ D x ∧ (∀ y, acc = some y → y = a0) ∧
      E x = (cs.zip as).foldl
        (fun z t => addR z (mulR (BitVec.ofNat 256 t.1) (t.2.den E))) (E a0) := by
  intro cs
  induction cs with
  | nil => intro _ _ _ _ _ _ _ h; cases h
  | cons c cs ih =>
      intro acc s s' x a0 as g h
      simp only [chain, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨⟨m', a, s1⟩, h1, h⟩ := h
      obtain ⟨g1, hm⟩ := nextMul_spec g h1
      dsimp only at h
      split at h
      · next y l r ls hr =>
          obtain ⟨other, ho, h⟩ := Option.bind_eq_some_iff.mp h
          obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
          have hy := g1.rest (.add y l r) (by simp [hr])
          have g2 : Good m E D { s1 with rest := ls } :=
            ⟨g1.keep, g1.known, fun t ht => g1.rest t (by simp [hr, ht])⟩
          have hsum : E y = addR (E other) (mulR (BitVec.ofNat 256 c) (a.den E)) := by
            have hy := hy.1
            simp only [QStep.dst, QStep.den] at hy
            rw [← hm, hy]
            unfold summand at ho
            split at ho
            · next e => cases ho; rw [e, addR_comm]
            · split at ho
              · next e => cases ho; rw [e]
              · cases ho
          have hacc : ∀ z, acc = some z → z = other := by
            rintro z rfl
            simpa [guard, Option.all] using hg
          split at h
          · next he =>
              cases h
              rw [List.isEmpty_iff.mp he]
              exact ⟨g2, hy.2, hacc, by simpa using hsum⟩
          · obtain ⟨⟨last, o', as', s2⟩, h2, h⟩ := Option.bind_eq_some_iff.mp h
            cases h
            obtain ⟨g3, hd, ha, hv⟩ := ih g2 h2
            exact ⟨g3, hd, hacc, by rw [hv, ← ha y rfl, hsum]; rfl⟩
      · cases h

/-- One chain fused: the lines kept, with the call, are still satisfied. -/
theorem fuseChain_spec {wide : Bool} {K : Known} {ls : List QStep} {s : Seen} (hK : Knows E K)
    (hs : Solves m E D ls) (h : fuseChain wide K ls = some s) : Good m E D s := by
  unfold fuseChain at h
  split at h
  · next x a0 a1 a2 a3 a4 a5 a6 s1 hc =>
      cases h
      obtain ⟨g, hd, -, hv⟩ := chain_spec (m := m) (E := E) (D := D)
        ⟨by simp [Solves], hK, hs⟩ hc
      refine ⟨fun t ht => ?_, g.known, g.rest⟩
      rcases List.mem_append.mp ht with ht | ht
      · exact g.keep t ht
      · rw [List.mem_singleton.mp ht]; exact ⟨hv, hd⟩
  · cases h

/-- **Values that satisfy the lines satisfy the fused lines.**

    In words: let `E` give every name bound by `ls` the value its line computes. Then every line of
    `fuseLimb7 n K ls` is satisfied by `E` too, the calls of the helpers included; and the names it
    binds are among those of `ls`, as far as a property `D` can tell.

    Hypotheses: `hK`: the constants known before are right; there are none at the start.

    What it does not say: that every name the fused lines read is still bound; that is the test
    `unbound`, and it can fail (F20).

    Used by `lines_correct`. -/
theorem fuseLimb7_solves : ∀ (n : Nat) {K : Known} {ls : List QStep}, Knows E K →
    Solves m E D ls → Solves m E D (fuseLimb7 n K ls) := by
  intro n
  induction n with
  | zero => intro K ls _ h; exact h
  | succ n ih =>
      intro K ls hK h
      cases ls with
      | nil => exact h
      | cons l ls =>
          simp only [fuseLimb7]
          split
          · next s hs =>
              have g : Good m E D s := by
                cases h1 : fuseChain false K (l :: ls) with
                | some s1 =>
                    rw [h1] at hs; cases hs
                    exact fuseChain_spec hK h h1
                | none =>
                    rw [h1] at hs
                    exact fuseChain_spec (wide := true) hK h hs
              intro t ht
              rcases List.mem_append.mp ht with ht | ht
              · exact g.keep t ht
              · exact ih g.known g.rest t ht
          · have hl := h l (by simp)
            intro t ht
            rcases List.mem_cons.mp ht with rfl | ht
            · exact hl
            · exact ih (hK.add hl.1) (fun t ht => h t (List.mem_cons_of_mem _ ht)) t ht

end Midfall.Proofs.Quotient
