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
* `addsLoop`: **the rule for a loop whose iterations each add identities**; also used by
  `PermSets.lean`.
* `permBoundary_eq`, `permLinks_eq`: the identities by the numbers of the products.
* `permBoundary_adds`: **the first two identities.** `permLinks_adds`: **the links between the
  products.**

## Proof strategy
Every identity is one assignment to `q_perm_eval` and the lines that fold it into the main
accumulator (`mainFold_adds`). The assignment is computed by `simp` with the values of the
variables, of the tables (`PermTabs`) and of the inputs, and with the rules that turn the machine's
modular operations on canonical words into field operations.

A loop is treated by `addsLoop`. The caller proves one iteration; the rule gives the sum of all of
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
open Midfall.Gen (Plan QuotientBlock ThetaSlot)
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
  {Q : QuotientBlock} {D : QSteps} {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block, in the store. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- The addresses for the native bodies. -/
local notation "natP" => Midfall.Gen.Quotient.QuotientMap.toNativePlan (Plan.quotientMap p)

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

/-- **The first two identities of the permutation argument.**

    In words: from the variables of the head, and a store with the inputs and the five tables, the
    lines end normally and add `l_0·(1 - z_0(x))` and `l_last·(z_{m-1}(x)² - z_{m-1}(x))` to the
    main accumulator, in this order. They declare two variables (`PermV`) and change no other slot.
    Used by `permBody_adds`.

    Strategy: two assignments (`s₁`, `s₂`), each followed by `mainFold_adds`. -/
theorem permBoundary_adds (S : QSetting C p vk Q D) (hm : D.perm.m ≠ 0)
    {V0 : Vars} (hr : look V0 "r" = some rW) (hy : look V0 "y" = some (wd rd.y)) :
    AddsBetween Q.cfg numerW (fun σ => inputs σ ∧ PermTabs D.perm permA σ) (fun _ => True) rd.y
      (onMain (permBoundary permA)) (· = permHead natP D.perm ++ V0) (PermV natP D.perm V0)
      (semL C env ω (toACodeL (permBoundaryPC natP D.perm))) := by
  intro acc V σ hV hi ha
  obtain ⟨hi, ht⟩ := hi
  have hz := permSizes (rd := rd) (lg := lg) S.toQPlanned
  obtain ⟨r1, y1, -, -⟩ := look_permHead natP D.perm V0
  rw [← hV] at r1 y1
  rw [hr] at r1
  rw [hy] at y1
  let z0 := ((permA).zs.getD 0 (0, 0, none)).1
  let e := ((permA).zs.getD (D.perm.m - 1) (0, 0, none)).1
  have hb : permBoundary permA = [lg.l0 * (1 - z0), lg.lLast * (e * e - e)] :=
    permBoundary_eq _ hz.m hm
  have h0 : σ (.mem "stack" D.perm.kCur) = wd z0 := ht.cur 0 (by omega)
  have h1 : σ (.mem "stack" (D.perm.kCur + (D.perm.m - 1))) = wd e := ht.cur _ (by omega)
  obtain ⟨σ₁, e₁, a₁, f₁⟩ := mainFold_adds C env ω (natP).toMainMap (e := pv "q_perm_eval")
    (V := ("q_perm_eval", wd (lg.l0 * (1 - z0))) :: V) (y := rd.y) (v := lg.l0 * (1 - z0))
    (by simpa [look_cons] using r1) (by simpa [look_cons] using y1) ha
    fun w => by simp [PExpr.toAExpr, AExpr.eval, look_cons]
  obtain ⟨σ₂, e₂, a₂, f₂⟩ := mainFold_adds C env ω (natP).toMainMap (e := pv "q_perm_eval")
    (V := ("q_perm_zn", wd e) :: ("q_perm_eval", wd (lg.lLast * (e * e - e))) :: V) (y := rd.y)
    (v := lg.lLast * (e * e - e))
    (by simpa [look_cons] using r1) (by simpa [look_cons] using y1) a₁
    fun w => by simp [PExpr.toAExpr, AExpr.eval, look_cons]
  have hi₁ : inputs σ₁ := quotIn_stable' p _ (W := numerW) (by simp [numerW]) σ σ₁ f₁ hi
  have h1' := (f₁ (.mem "stack" (D.perm.kCur + (D.perm.m - 1))) (by simp)).trans h1
  have s₁ : semL C env ω (toACodeL [.letE "q_perm_eval" (pd 0),
      .assign "q_perm_eval" (pmulmod ((natP).named "L_0_MPTR" (natP).l0)
        (.op3 .addmod (pd 1) (.op2 .sub (pv "r") (.load (pv "q_perm_z_cur") "stack" D.perm.kCur))
          (pv "r")) (pv "r"))]) V σ = .next (("q_perm_eval", wd (lg.l0 * (1 - z0))) :: V) σ := by
    simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
      r1, named_words hi, h0, one_wd, wd_sub, wd_mul]
  refine ⟨("q_perm_zn", wd e) :: ("q_perm_eval", wd (lg.lLast * (e * e - e))) :: V, σ₂, ?_,
    ⟨wd (lg.lLast * (e * e - e)), wd e, by rw [hV]⟩, trivial, by rw [hb]; exact a₂,
    fun k hk => (f₂ k hk).trans (f₁ k hk)⟩
  have s₂ : semL C env ω (toACodeL [.letE "q_perm_zn" (.load (padd (pv "q_perm_z_cur")
      (pm (32 * (D.perm.m - 1)))) "stack" (D.perm.kCur + (D.perm.m - 1))),
      .assign "q_perm_eval" (pmulmod ((natP).named "L_LAST_MPTR" (natP).lLast)
        (.op3 .addmod (pmulmod (pv "q_perm_zn") (pv "q_perm_zn") (pv "r"))
          (.op2 .sub (pv "r") (pv "q_perm_zn")) (pv "r")) (pv "r"))])
      (("q_perm_eval", wd (lg.l0 * (1 - z0))) :: V) σ₁ =
      .next (("q_perm_zn", wd e) :: ("q_perm_eval", wd (lg.lLast * (e * e - e))) :: V) σ₁ := by
    simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
      r1, named_words hi₁, h1', wd_sub, wd_mul]
  simp only [permBoundaryPC, foldPC, toACodeL_append, semL_append, s₁, e₁, s₂, e₂]

/-- Items for the main accumulator, made one by one or at once. Used by `permLinks_adds` and
    `permSets_adds`. -/
theorem onMain_flatMap (l : List Nat) (v : Nat → Fr r) :
    (l.flatMap fun t => onMain [v t]) = onMain (l.map v) := by
  rw [onMain, List.map_map, List.map_eq_flatMap]
  rfl

/-- **A loop whose iterations add identities.**

    In words: let iteration `t` of a counting loop, from variables with `I`, a store with `Inv t`
    and any accumulators, end normally, with variables that again satisfy `I` (below what it
    declared, `X`, and the counter), a store with `Inv (t + 1)`, the accumulators after `ts t`, and
    only slots of `W` changed (`step`). Then the loop of `n` iterations, from `I` and `Inv 0`, ends
    normally with `I` and `Inv n`, and adds `ts 0`, `ts 1`, …, `ts (n - 1)`, in this order.

    `hlen`: all variables with `I` have the same length; leaving a scope is counted in variables.
    `w`: the counter has some value, about which the rule says nothing. `e` and `c` are the first
    value of the counter and the test; the meaning runs the annotated number of iterations.

    Strategy: `forIter_inv` with the conditions and the accumulators so far. Used by
    `permLinks_adds` and `permSets_adds`. -/
theorem addsLoop (C : Ctx) (env : ExecEnv) (ω : Oracle) {cfg : QCfg} {W : Slot → Prop} {y : Fr r}
    {n : Nat} {i : String} {e c : PExpr} {body : Nat → List PCode} {lay : ForLayout}
    {Inv : Nat → Store → Prop} {ts : Nat → List (Item r)} {I : Vars → Prop} {len : Nat}
    (hlen : ∀ V, I V → V.length = len)
    (step : ∀ t < n, ∀ w (acc : Accs r) V σ, I V → Inv t σ → AccRep cfg y acc σ →
      ∃ X V' σ', semL C env ω (toACodeL (body t)) ((i, w) :: V) σ = .next (X ++ (i, w) :: V') σ' ∧
        I V' ∧ Inv (t + 1) σ' ∧ AccRep cfg y (acc.foldAll y (ts t)) σ' ∧ ∀ k, ¬ W k → σ' k = σ k)
    {acc : Accs r} {V : Vars} {σ : Store} (hV : I V) (hσ : Inv 0 σ) (ha : AccRep cfg y acc σ) :
    ∃ V' σ', (PCode.forN n [.letE i e] c (fun _ => [.assign i (padd (pv i) (pd 1))]) body
        lay).toACode.sem C env ω V σ = .next V' σ' ∧ I V' ∧ Inv n σ' ∧
      AccRep cfg y (acc.foldAll y ((List.range n).flatMap ts)) σ' ∧ ∀ k, ¬ W k → σ' k = σ k := by
  obtain ⟨V', σ', h1, ⟨w, V1, h2, h3⟩, h4, h5, h6⟩ := forIter_inv (iterStep
      (fun t W τ => blockRes W (semL C env ω (toACodeL (body t)) W τ))
      (fun _ W τ => blockRes W (semL C env ω (toACodeL [.assign i (padd (pv i) (pd 1))]) W τ)))
    (fun t V' σ' => (∃ w V1, V' = (i, w) :: V1 ∧ I V1) ∧ Inv t σ' ∧
      AccRep cfg y (acc.foldAll y ((List.range t).flatMap ts)) σ' ∧ ∀ k, ¬ W k → σ' k = σ k) n 0
    (fun t _ ht V' σ' h => by
      obtain ⟨⟨w, V1, rfl, h1⟩, h2, h3, h4⟩ := h
      obtain ⟨X, V2, σ2, e1, g1, g2, g3, g4⟩ := step t (by omega) w _ V1 σ' h1 h2 h3
      refine ⟨(i, w + 1) :: V2, σ2, ?_, ⟨_, _, rfl, g1⟩, g2, ?_, fun k hk =>
        (g4 k hk).trans (h4 k hk)⟩
      · have hl : V2.length = V1.length := by rw [hlen _ g1, hlen _ h1]
        simp [iterStep, e1, restoreV, hl]
        simp [toACodeL, PCode.toACode, semL, ACode.sem, PExpr.toAExpr, AExpr.eval, look_cons, vset,
          restoreV, Op2.eval]
      · rw [List.range_succ, List.flatMap_append, foldAll_append]
        simpa using g3)
    ((i, e.toAExpr.eval env V σ) :: V) σ ⟨⟨_, _, rfl, hV⟩, hσ, by simpa [Accs.foldAll] using ha,
      fun _ _ => rfl⟩
  rw [Nat.zero_add] at h4 h5
  subst h2
  refine ⟨V1, σ', ?_, h3, h4, h5, h6⟩
  have hi : semL C env ω (toACodeL [.letE i e]) V σ =
    .next ((i, e.toAExpr.eval env V σ) :: V) σ := rfl
  have hl : V1.length = V.length := by rw [hlen _ h3, hlen _ hV]
  rw [PCode.toACode, ACode.sem, hi]
  dsimp only
  rw [h1]
  simp [restoreV, hl]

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
    `addsLoop`. -/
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

/-- **The links between the products.**

    In words: from the variables after the boundary, and a store with the inputs and the five
    tables, the lines end normally and add `l_0·(z_{t+1}(x) - z_t(ω^last x))` for `t` from 0 to
    `m - 2`, in this order. Only the main accumulator changes. For one product no line is printed
    and no identity is added. Used by `permBody_adds`.

    Strategy: `addsLoop`; the invariant is that only the main accumulator has changed, so the tables
    and the inputs are still there. -/
theorem permLinks_adds (S : QSetting C p vk Q D)
    {V0 : Vars} (hr : look V0 "r" = some rW) (hy : look V0 "y" = some (wd rd.y)) :
    AddsBetween Q.cfg numerW (fun σ => inputs σ ∧ PermTabs D.perm permA σ) (fun _ => True) rd.y
      (onMain (permLinks permA)) (PermV natP D.perm V0) (PermV natP D.perm V0)
      (semL C env ω (toACodeL (permContPC natP D.perm))) := by
  intro acc V σ hV hi ha
  obtain ⟨hi, ht⟩ := hi
  have hz := permSizes (rd := rd) (lg := lg) S.toQPlanned
  rw [permLinks_eq _ hz.m]
  unfold permContPC
  split
  next h =>
    rw [show D.perm.m - 1 = 0 by omega]
    exact ⟨V, σ, rfl, hV, trivial, by simpa [Accs.foldAll, onMain] using ha, fun _ _ => rfl⟩
  next h =>
    let v : Nat → Fr r := fun t => lg.l0 * (((permA).zs.getD (t + 1) (0, 0, none)).1 -
      ((permA).zs.getD t (0, 0, none)).2.2.getD 0)
    obtain ⟨V', σ', e, h1, -, h3, h4⟩ := addsLoop C env ω (cfg := Q.cfg) (W := numerW) (y := rd.y)
      (n := D.perm.m - 1) (i := "q_perm_i") (e := pd 1)
      (c := .op2 .lt (pv "q_perm_i") (pd D.perm.m)) (lay := .line)
      (body := fun t => linkPC natP D.perm t ++ foldPC natP "q_perm_eval")
      (Inv := fun _ σ' => ∀ k, ¬ numerW k → σ' k = σ k) (ts := fun t => onMain [v t])
      (I := PermV natP D.perm V0) (fun V hV => hV.length)
      (fun t ht' w acc V σ₁ hV hf ha => by
        have hi₁ : inputs σ₁ := quotIn_stable' p _ (W := numerW) (by simp [numerW]) σ σ₁ hf hi
        have c1 : σ₁ (.mem "stack" (D.perm.kCur + (t + 1))) = _ :=
          (hf _ (by simp [numerW])).trans (ht.cur (t + 1) (by omega))
        have c2 : σ₁ (.mem "stack" (D.perm.kLast + t)) = _ :=
          (hf _ (by simp [numerW])).trans (ht.last t ht')
        have hV' := hV.set_eval (wd (v t))
        obtain ⟨r1, y1, -, -⟩ := hV'.looks
        obtain ⟨r2, -, -, -⟩ := hV.looks
        rw [hr] at r1 r2
        rw [hy] at y1
        obtain ⟨σ₂, e₂, a₂, f₂⟩ := mainFold_adds C env ω (natP).toMainMap (e := pv "q_perm_eval")
          (V := ("q_perm_prev", wd (((permA).zs.getD t (0, 0, none)).2.2.getD 0)) ::
            ("q_perm_cur", wd ((permA).zs.getD (t + 1) (0, 0, none)).1) :: ("q_perm_i", w) ::
            vset V "q_perm_eval" (wd (v t))) (y := rd.y) (v := v t)
          (by simpa [look_cons] using r1) (by simpa [look_cons] using y1) ha
          fun w => by simp [PExpr.toAExpr, AExpr.eval, look_cons, hV.look_eval]
        refine ⟨[("q_perm_prev", wd (((permA).zs.getD t (0, 0, none)).2.2.getD 0)),
          ("q_perm_cur", wd ((permA).zs.getD (t + 1) (0, 0, none)).1)],
          vset V "q_perm_eval" (wd (v t)), σ₂, ?_, hV',
          fun k hk => (f₂ k hk).trans (hf k hk), a₂, f₂⟩
        have s₁ : semL C env ω (toACodeL (linkPC natP D.perm t)) (("q_perm_i", w) :: V) σ₁ =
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
    · rwa [onMain_flatMap] at h3

end Body

end Midfall.Proofs.Algebra.Stages
