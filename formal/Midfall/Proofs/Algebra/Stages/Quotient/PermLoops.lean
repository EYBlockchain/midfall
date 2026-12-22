import Midfall.Proofs.Algebra.Stages.Quotient.PermSizes

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.PermLoops: the boundary and the links

## Purpose
The first three kinds of identities of the permutation argument, as the contract computes them: the
first product starts at 1, the last one ends at 0 or 1 (`permBoundaryPC`), and each product but the
first starts where the one before it ends (`permContPC`). Layer: algebra (SPEC §10).

## Main definitions
* `linkPC`: the lines of one link, before the lines that add it to the accumulator.

## Main statements
* `look_permHead`, `PermV.looks`: the variables that the body reads by name.
* `named_words`: the words of the store that the body reads by name.
* `permBoundary_eq`, `permLinks_eq`: the identities by the numbers of the products.
* `permBoundary_adds`: **the first two identities.** `permLinks_adds`: **the links between the
  products.**

## Proof strategy
Every identity is one assignment to `q_perm_eval` and the lines that fold it into the main
accumulator (`familyFold_adds`, for both ways to fold). The assignment is computed by `simp` with
the values of the variables, of the tables (`PermTabs`) and of the inputs, and with the rules that
turn the machine's modular operations on canonical words into field operations.

A loop is treated by `Adds.loop`. The caller proves one iteration; the rule gives the sum of all of
them. The value of the counter is a word that the caller does not learn, because no statement
depends on it: the counter only appears in addresses and in the tests of loops, which the meaning
does not evaluate.

## Assumptions
None.

## Not covered
That the printed test stops the loop after the annotated number of iterations, and that the printed
addresses are those of the slots: the coverage layer.

## References
`Midfall/Ir/Blocks/Quotient/Permutation.lean`; Rust: `lowering/quotient.rs:1459-1492`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan ThetaSlot)
open Midfall.Gen.Quotient hiding frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

/-! ### The variables of the body -/

section Head
variable (P : NativePlan) (pp : PermPlan) (V0 : Vars)

/-- **The variables of the head that later lines read by value**: `δ` and `δ` to the size of a set;
    `r` and `y` are those of the block around it. The other variables of the head are addresses and
    sizes. Used by `permBoundary_adds` and `PermV.looks`. -/
theorem look_permHead :
    look (permHead P pp ++ V0) "r" = look V0 "r" ∧ look (permHead P pp ++ V0) "y" = look V0 "y" ∧
      look (permHead P pp ++ V0) "delta" = some (BitVec.ofNat 256 pp.delta) ∧
      look (permHead P pp ++ V0) "q_perm_delta_chunk" = some (BitVec.ofNat 256 pp.deltaChunk) := by
  simp [permHead, look_cons]

end Head

/-- The literal 1 is the word of the field's 1. Used by `permBoundary_adds` and `permSet_adds`. -/
theorem one_wd : (1#256 : U256) = wd 1 := by rw [wd, ZMod.val_one]

section Body
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {vk : VerifyingKey (Fr r) G}
  {F : Folding} {pp : PermPlan} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block, in the store. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- What the emitters are given: the addresses, and the way to fold. -/
local notation "natP" => famPlan p F

/-- **The words that the body reads by name**: in a store with the inputs they are the Lagrange
    values and the challenges. Used by all proofs on the body's lines. -/
theorem named_words {σ : Store} (h : inputs σ) (V : Vars) :
    ((natP).named "L_0_MPTR" (natP).l0).toAExpr.eval env V σ = wd lg.l0 ∧
    ((natP).named "L_LAST_MPTR" (natP).lLast).toAExpr.eval env V σ = wd lg.lLast ∧
    ((natP).named "L_BLIND_MPTR" (natP).lBlind).toAExpr.eval env V σ = wd lg.lBlind ∧
    ((natP).named "BETA_MPTR" (natP).beta).toAExpr.eval env V σ = wd rd.beta ∧
    ((natP).named "GAMMA_MPTR" (natP).gamma).toAExpr.eval env V σ = wd rd.gamma ∧
    ((natP).named "X_MPTR" (natP).x).toAExpr.eval env V σ = wd rd.x :=
  ⟨h.l0, h.lLast, h.lBlind, h.beta, h.gamma, h.x⟩

/-- **The first two identities by the numbers of the products**: for product 0 and for product `m -
    1`. `hm`: there is a product. Used by `permBoundary_adds`. -/
theorem permBoundary_eq {F : Type} [CommRing F] (A : PermArg F) {m : Nat} (h : A.zs.length = m)
    (hm : m ≠ 0) : permBoundary A = [A.l0 * (1 - (A.zs.getD 0 (0, 0, none)).1),
      A.lLast * ((A.zs.getD (m - 1) (0, 0, none)).1 * (A.zs.getD (m - 1) (0, 0, none)).1 -
        (A.zs.getD (m - 1) (0, 0, none)).1)] := by
  subst h
  unfold permBoundary
  cases e : A.zs with
  | nil => simp [e] at hm
  | cons z zs =>
    have : (z :: zs).getLastD z = (z :: zs).getD ((z :: zs).length - 1) (0, 0, none) := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD]
      simp
    dsimp only
    rw [this]
    rfl

/-- **The first two identities of the permutation argument**, for both ways to fold.

    In words: from the variables of the head, and a store with the inputs and the five tables, the
    lines end normally and add `l_0·(1 - z_0(x))` and `l_last·(z_{m-1}(x)² - z_{m-1}(x))` to the
    main sum, in this order, as identities `first` and `first + 1`. They declare two variables
    (`PermV`) and change no other slot than the main accumulator.

    `hz`: the sizes of the plan are those of the argument. `hn`: there is room for the two
    identities. Used by `permBody_folds`.

    Strategy: two assignments (`s₁`, `s₂`), each followed by `familyFold_adds`. -/
theorem permBoundary_adds (hz : PermSizes pp permA) (hm : pp.m ≠ 0) (hn : Fits F (pp.first + 2))
    {V0 : Vars} (hr : look V0 "r" = some rW) (hy : FoldScope F rd.y V0) :
    Folds F rd.y numerW (fun σ => inputs σ ∧ PermTabs pp permA σ) (fun _ => True) pp.first
      (permBoundary permA) (· = permHead natP pp ++ V0) (PermV natP pp V0)
      (semL C env ω (toACodeL (permBoundaryPC natP pp))) := by
  intro x V σ hV hi ha
  obtain ⟨hi, ht⟩ := hi
  obtain ⟨r1, y1, -, -⟩ := look_permHead natP pp V0
  rw [← hV] at r1 y1
  rw [hr] at r1
  let z0 := ((permA).zs.getD 0 (0, 0, none)).1
  let e := ((permA).zs.getD (pp.m - 1) (0, 0, none)).1
  have hb : permBoundary permA = [lg.l0 * (1 - z0), lg.lLast * (e * e - e)] :=
    permBoundary_eq _ hz.m hm
  have h0 : σ (.mem "stack" pp.kCur) = wd z0 := ht.cur 0 (by omega)
  have h1 : σ (.mem "stack" (pp.kCur + (pp.m - 1))) = wd e := ht.cur _ (by omega)
  obtain ⟨σ₁, e₁, a₁, f₁⟩ := familyFold_adds C env ω (natP).toMainMap (s := ⟨pp.first, none⟩)
    (V := ("q_perm_eval", wd (lg.l0 * (1 - z0))) :: V) (v := "q_perm_eval") (y := rd.y)
    (n := pp.first) (e := lg.l0 * (1 - z0))
    (by simpa [look_cons] using r1) (hy.of_look (by simpa [look_cons] using y1))
    (by simp [look_cons]) (.refl ..) (hn.le (by omega)) ha
  obtain ⟨σ₂, e₂, a₂, f₂⟩ := familyFold_adds C env ω (natP).toMainMap (s := ⟨pp.first + 1, none⟩)
    (V := ("q_perm_zn", wd e) :: ("q_perm_eval", wd (lg.lLast * (e * e - e))) :: V)
    (v := "q_perm_eval") (y := rd.y) (n := pp.first + 1) (e := lg.lLast * (e * e - e))
    (by simpa [look_cons] using r1) (hy.of_look (by simpa [look_cons] using y1))
    (by simp [look_cons]) (.refl ..) hn a₁
  have hi₁ : inputs σ₁ := quotIn_stable' p _ (W := numerW) (by simp [numerW]) σ σ₁ f₁ hi
  have h1' := (f₁ (.mem "stack" (pp.kCur + (pp.m - 1))) (by simp)).trans h1
  have s₁ : semL C env ω (toACodeL [.letE "q_perm_eval" (pd 0),
      .assign "q_perm_eval" (pmulmod ((natP).named "L_0_MPTR" (natP).l0)
        (.op3 .addmod (pd 1) (.op2 .sub (pv "r") (.load (pv "q_perm_z_cur") "stack" pp.kCur))
          (pv "r")) (pv "r"))]) V σ = .next (("q_perm_eval", wd (lg.l0 * (1 - z0))) :: V) σ := by
    simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
      r1, named_words hi, h0, one_wd, wd_sub, wd_mul]
  refine ⟨("q_perm_zn", wd e) :: ("q_perm_eval", wd (lg.lLast * (e * e - e))) :: V, σ₂, ?_,
    ⟨wd (lg.lLast * (e * e - e)), wd e, by rw [hV]⟩, trivial, by rw [hb]; exact a₂,
    fun k hk => (f₂ k hk).trans (f₁ k hk)⟩
  have s₂ : semL C env ω (toACodeL [.letE "q_perm_zn" (.load (padd (pv "q_perm_z_cur")
      (pm (32 * (pp.m - 1)))) "stack" (pp.kCur + (pp.m - 1))),
      .assign "q_perm_eval" (pmulmod ((natP).named "L_LAST_MPTR" (natP).lLast)
        (.op3 .addmod (pmulmod (pv "q_perm_zn") (pv "q_perm_zn") (pv "r"))
          (.op2 .sub (pv "r") (pv "q_perm_zn")) (pv "r")) (pv "r"))])
      (("q_perm_eval", wd (lg.l0 * (1 - z0))) :: V) σ₁ =
      .next (("q_perm_zn", wd e) :: ("q_perm_eval", wd (lg.lLast * (e * e - e))) :: V) σ₁ := by
    simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
      r1, named_words hi₁, h1', wd_sub, wd_mul]
  simp only [permBoundaryPC, foldPC, toACodeL_append, semL_append, s₁, e₁, s₂, e₂]

/-- **The variables that the lines after the boundary read by value.** Used by `permLinks_adds` and
    in `PermSets.lean`. -/
theorem PermV.looks {P : NativePlan} {pp : PermPlan} {V0 V : Vars} (hV : PermV P pp V0 V) :
    look V "r" = look V0 "r" ∧ look V "y" = look V0 "y" ∧
      look V "delta" = some (BitVec.ofNat 256 pp.delta) ∧
      look V "q_perm_delta_chunk" = some (BitVec.ofNat 256 pp.deltaChunk) := by
  obtain ⟨v, z, rfl⟩ := hV
  obtain ⟨h1, h2, h3, h4⟩ := look_permHead P pp V0
  simp [look_cons, h1, h2, h3, h4]

/-- An assignment to `q_perm_eval` keeps the form of the variables. Used by `permLinks_adds` and
    `permSet_adds`. -/
theorem PermV.set_eval {P : NativePlan} {pp : PermPlan} {V0 V : Vars} (hV : PermV P pp V0 V)
    (w : U256) : PermV P pp V0 (vset V "q_perm_eval" w) := by
  obtain ⟨v, z, rfl⟩ := hV
  exact ⟨w, z, by simp [vset]⟩

/-- The number of the variables does not depend on their values: 11 of the head and 2 more. Used for
    `Adds.loop`. -/
theorem PermV.length {P : NativePlan} {pp : PermPlan} {V0 V : Vars} (hV : PermV P pp V0 V) :
    V.length = 13 + V0.length := by
  obtain ⟨v, z, rfl⟩ := hV
  simp [permHead]
  omega

/-- `q_perm_eval` after an assignment to it. Used by `permLinks_adds` and `permSet_adds`. -/
theorem PermV.look_eval {P : NativePlan} {pp : PermPlan} {V0 V : Vars} (hV : PermV P pp V0 V)
    (w : U256) : look (vset V "q_perm_eval" w) "q_perm_eval" = some w := by
  obtain ⟨v, z, rfl⟩ := hV
  simp [vset, look_cons]

/-- **The links by the numbers of the products**: link `t` is for the products `t + 1` and `t`;
    there are `m - 1`. Used by `permLinks_adds`. -/
theorem permLinks_eq {F : Type} [CommRing F] (A : PermArg F) {m : Nat} (h : A.zs.length = m) :
    permLinks A = (List.range (m - 1)).map fun t => A.l0 * ((A.zs.getD (t + 1) (0, 0, none)).1 -
      (A.zs.getD t (0, 0, none)).2.2.getD 0) := by
  subst h
  refine List.ext_getElem (by simp [permLinks]) fun t h1 h2 => ?_
  have h3 : t + 1 < A.zs.length := by simp at h2; omega
  simp [permLinks, h3, show t < A.zs.length by omega]

/-- The lines of one link: identity 3 for set `t + 1` in `q_perm_eval`; part of `permContPC`. -/
def linkPC (P : NativePlan) (pp : PermPlan) (t : Nat) : List PCode :=
  [.letE "q_perm_cur" (.load (tabAt "q_perm_z_cur" (pv "q_perm_i")) "stack" (pp.kCur + (t + 1))),
   .letE "q_perm_prev" (.load (tabAt "q_perm_z_last" (.op2 .sub (pv "q_perm_i") (pd 1))) "stack"
     (pp.kLast + t)),
   .assign "q_perm_eval" (pmulmod (P.named "L_0_MPTR" P.l0)
     (.op3 .addmod (pv "q_perm_cur") (.op2 .sub (pv "r") (pv "q_perm_prev")) (pv "r")) (pv "r"))]

/-- **The links between the products**, for both ways to fold.

    In words: from the variables after the boundary, and a store with the inputs and the five
    tables, the lines end normally and add `l_0·(z_{t+1}(x) - z_t(ω^last x))` for `t` from 0 to
    `m - 2`, in this order, as identities `first + 2 + t`. Only the main accumulator changes. For
    one product no line is printed and no identity is added. Used by `permBody_folds`.

    Strategy: `Adds.loop`; the invariant is that only the main accumulator has changed, so the
    tables and the inputs are still there. -/
theorem permLinks_adds (hz : PermSizes pp permA) (hn : Fits F (pp.first + 2 + (pp.m - 1)))
    {V0 : Vars} (hr : look V0 "r" = some rW) (hy : FoldScope F rd.y V0) :
    Folds F rd.y numerW (fun σ => inputs σ ∧ PermTabs pp permA σ) (fun _ => True) (pp.first + 2)
      (permLinks permA) (PermV natP pp V0) (PermV natP pp V0)
      (semL C env ω (toACodeL (permContPC natP pp))) := by
  intro x V σ hV hi ha
  obtain ⟨hi, ht⟩ := hi
  rw [permLinks_eq _ hz.m]
  unfold permContPC
  split
  next h =>
    rw [show pp.m - 1 = 0 by omega]
    exact ⟨V, σ, rfl, hV, trivial, ha, fun _ _ => rfl⟩
  next h =>
    let v : Nat → Fr r := fun t => lg.l0 * (((permA).zs.getD (t + 1) (0, 0, none)).1 -
      ((permA).zs.getD t (0, 0, none)).2.2.getD 0)
    obtain ⟨V', σ', e, h1, -, h3, h4⟩ := Adds.loop (step := fun x v : Fr r => x * rd.y + v)
      (rep := SumAt F rd.y) C env ω (W := numerW)
      (N := pp.m - 1) (n₀ := pp.first + 2) (i := "q_perm_i") (e := pd 1)
      (c := .op2 .lt (pv "q_perm_i") (pd pp.m)) (lay := .line)
      (body := fun t => linkPC natP pp t ++
        foldPC natP ⟨pp.first + 1, some ("q_perm_i", t + 1)⟩ "q_perm_eval")
      (Inv := fun _ σ' => ∀ k, ¬ numerW k → σ' k = σ k) (v := v)
      (I := PermV natP pp V0) (fun V hV => hV.length)
      (fun t ht' w x V σ₁ hV hf ha => by
        have hi₁ : inputs σ₁ := quotIn_stable' p _ (W := numerW) (by simp [numerW]) σ σ₁ hf hi
        have c1 : σ₁ (.mem "stack" (pp.kCur + (t + 1))) = _ :=
          (hf _ (by simp [numerW])).trans (ht.cur (t + 1) (by omega))
        have c2 : σ₁ (.mem "stack" (pp.kLast + t)) = _ :=
          (hf _ (by simp [numerW])).trans (ht.last t ht')
        have hV' := hV.set_eval (wd (v t))
        obtain ⟨r1, y1, -, -⟩ := hV'.looks
        obtain ⟨r2, -, -, -⟩ := hV.looks
        rw [hr] at r1 r2
        obtain ⟨σ₂, e₂, a₂, f₂⟩ := familyFold_adds C env ω (natP).toMainMap
          (s := ⟨pp.first + 1, some ("q_perm_i", t + 1)⟩) (n := pp.first + 2 + t)
          (V := ("q_perm_prev", wd (((permA).zs.getD t (0, 0, none)).2.2.getD 0)) ::
            ("q_perm_cur", wd ((permA).zs.getD (t + 1) (0, 0, none)).1) :: ("q_perm_i", w) ::
            vset V "q_perm_eval" (wd (v t))) (v := "q_perm_eval") (y := rd.y) (e := v t)
          (by simpa [look_cons] using r1) (hy.of_look (by simpa [look_cons] using y1))
          (by simp [look_cons, hV.look_eval])
          (.of_eq (show pp.first + 1 + (t + 1) = _ by omega)) (hn.le (by omega)) ha
        refine ⟨[("q_perm_prev", wd (((permA).zs.getD t (0, 0, none)).2.2.getD 0)),
          ("q_perm_cur", wd ((permA).zs.getD (t + 1) (0, 0, none)).1)],
          vset V "q_perm_eval" (wd (v t)), σ₂, ?_, hV',
          fun k hk => (f₂ k hk).trans (hf k hk), a₂, f₂⟩
        have s₁ : semL C env ω (toACodeL (linkPC natP pp t)) (("q_perm_i", w) :: V) σ₁ =
            .next (("q_perm_prev", wd (((permA).zs.getD t (0, 0, none)).2.2.getD 0)) ::
              ("q_perm_cur", wd ((permA).zs.getD (t + 1) (0, 0, none)).1) :: ("q_perm_i", w) ::
              vset V "q_perm_eval" (wd (v t))) σ₁ := by
          simp [linkPC, toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval,
            look_cons, vset, r2, named_words hi₁, c1, c2, wd_sub, wd_mul, v]
        rw [toACodeL_append, semL_append, s₁]
        exact e₂)
      hV (fun _ _ => rfl) ha
    refine ⟨V', σ', ?_, h1, trivial, ?_, h4⟩
    · rw [toACodeL, toACodeL, semL_single]; exact e
    · rwa [List.length_map, List.length_range]

end Body

end Midfall.Proofs.Algebra.Stages
