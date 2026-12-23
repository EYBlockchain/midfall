import Midfall.Proofs.Algebra.Stages.Quotient.Lookup
import Midfall.Proofs.Algebra.Stages.Quotient.LookupPlan
import Midfall.Proofs.Algebra.Stages.Quotient.PermRef
import Midfall.Proofs.Algebra.Stages.Quotient.PermSets
import Midfall.Proofs.Algebra.Stages.Quotient.PermTables
import Midfall.Proofs.Algebra.Stages.Quotient.Trash

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.Families: the bodies of the permutation and the lookups

## Purpose
The three families of identities, permutation, lookups and trash arguments, have one body each. This
file puts the parts of the first two together; the third is `trashBody_folds` (`Trash.lean`). Each
theorem is for both ways to add up the identities, and for a plan whose identities have any first
number: the interpreter's block uses the plan as the planner made it, the direct quotient counts the
identities before the family. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `permBody_folds`: **the permutation's body adds the permutation's identities.**
* `lookupBody_folds`: **the lookups' body adds the lookups' identities.**
* `counts_eq`: **the three families have as many identities as the planner counted.**

## Proof strategy
The parts in a row (`Adds.append`), with what each of them writes: the tables of the permutation
stay below the word that the loop over the sets writes. For the lookups one list pairs the planned
lookups with those of the key (`lkRels`), and `Adds.flatMap` runs over it.

## Assumptions
None.

## Not covered
The two uses: `Block.lean` (the interpreter's block) and `Weighted.lean` (the direct quotient).

## References
`Midfall/Ir/Blocks/Quotient/{Permutation,Lookup}.lean`; PLAN §3, decision 107; ADR 0009.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Ir Midfall.Ir.Qvm
open Midfall.Gen (Plan)
open Midfall.Gen.Quotient hiding gateIds frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Algebra.Qvm Midfall.Proofs.Quotient

section Families
variable {G : Type} {C : Ctx} {env : ExecEnv} {ω : Oracle} {p : Plan} {F : Folding}
  {vk : VerifyingKey (Fr r) G} {pp : PermPlan} {ls : List LookupPlan} {ts : List QTrash}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The inputs of the block. -/
local notation "inputs" => QuotIn p (rd, lg)

/-- What the emitters are given: the addresses, and the way to fold. -/
local notation "natP" => famPlan p F

/-- The definition of `q_pow5` that belongs to the way to fold. -/
local notation "q5" => F.pow5PF p.quotientMap.toMainMap

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- **The permutation's body adds the permutation's identities**, for both ways to fold.

    In words: from variables in which `r` is the modulus and the fold finds the challenge, and a
    store with the block's inputs and any main sum, the body ends normally with the same variables,
    and has added the identities `permIds`, as numbers `a`, `a + 1`, …. It changes only the main
    accumulator and the scratch memory. `hn`: there is room for the identities.

    Used by `permBody_adds` (`Block.lean`) and in `Weighted.lean`. -/
theorem permBody_folds (S : QCommon p vk pp ls ts) {a : Nat}
    (hn : Fits F (a + (permIds vals vk.cs vk.csDegree frDelta).length)) :
    FoldsPiece F rd.y inputs a (permIds vals vk.cs vk.csDegree frDelta)
      (semL C env ω (toACodeL (permBodyPC natP { pp with first := a }))) := by
  -- Strategy: without a set there is no line and no identity. Otherwise five parts in a row: the
  -- variables, the tables, the boundary, the links, the sets.
  obtain ⟨qq, hqq⟩ : ∃ q : PermPlan, q = { pp with first := a } := ⟨_, rfl⟩
  have hz : PermSizes qq permA := by
    have h := permSizes (rd := rd) (lg := lg) S
    subst hqq
    exact ⟨h.n, h.sigmas, h.m, h.chunk, h.pos, h.sets, h.delta, h.last⟩
  have hf : qq.first = a := by rw [hqq]
  rw [permVals_eq S] at hn ⊢
  rw [← hqq]
  by_cases hm : qq.m = 0
  · have h0 : (permA).zs = [] := List.length_eq_zero_iff.mp (hz.m.trans hm)
    have h1 : permVals permA = [] := by simp [permVals, permBoundary, permLinks, h0]
    have h2 : permBodyPC natP qq = [] := by simp [permBodyPC, hm]
    rw [h1, h2]
    exact .nil C env ω
  -- the numbers of the parts
  have l1 : (permBoundary permA).length = 2 := by rw [permBoundary_eq _ hz.m hm]; rfl
  have l2 : (permLinks permA).length = qq.m - 1 := by rw [permLinks_eq _ hz.m]; simp
  have l3 : ((permA).zs.zipIdx.map fun z => (permA).setVal z.1 z.2).length = qq.m := by
    simp [hz.m]
  have hlen : (permVals permA).length = 2 + (qq.m - 1) + qq.m := by
    rw [permVals, List.length_append, List.length_append, l1, l2, l3]
  rw [hlen] at hn
  have hb : toACodeL (permBodyPC natP qq) = [.block (toACodeL (permHeadPC natP qq) ++
      (toACodeL (permTablesPC natP qq) ++ (toACodeL (permBoundaryPC natP qq) ++
        (toACodeL (permContPC natP qq) ++ toACodeL (permSetsPC natP qq)))))] := by
    simp [permBodyPC, hm, toACodeL, PCode.toACode, Midfall.Ir.toACodeL_append, List.append_assoc]
  rw [hb]
  refine Adds.block (Out := fun _ => True)
    (W := fun k => stackPW (qq.kDelta + 1) k ∨ numerW k) C env ω
    (fun k h => h.elim famW_stack .inl) fun V0 hr hy => ?_
  -- what each part writes is not what the later ones read
  have hd : ∀ {W : Slot → Prop}, (∀ i, ¬ W (.mem .data i)) → Stable W inputs :=
    fun h => quotIn_stable' p _ h
  have hN : Stable numerW (fun σ => inputs σ ∧ PermTabs qq permA σ) := fun σ σ' e t =>
    ⟨hd (fun i h => by simp [numerW] at h) σ σ' e t.1,
      permTabs_of_eq (fun i _ => e _ (by simp [numerW])) t.2⟩
  have a4 := permSets_adds (C := C) (env := env) (ω := ω) (F := F) (rd := rd) (lg := lg) hz
    (hn.le (by omega)) hr hy
  have a3 := (permLinks_adds (C := C) (env := env) (ω := ω) (F := F) (rd := rd) (lg := lg) hz
    (hn.le (by omega)) hr hy).append
      (Folds.at a4 (n := qq.first + 2 + (permLinks permA).length) (.of_eq (by omega))) hN
      fun _ h _ => h
  have a2 := (permBoundary_adds (C := C) (env := env) (ω := ω) (F := F) (rd := rd) (lg := lg) hz hm
    (hn.le (by omega)) hr hy).append
      (Folds.at a3 (n := qq.first + (permBoundary permA).length) (.of_eq (by omega))) hN
      fun _ h _ => h
  have a1 : Folds F rd.y (stackPW qq.kDelta) inputs (PermTabs qq permA) qq.first []
      (· = permHead natP qq ++ V0) (· = permHead natP qq ++ V0)
      (semL C env ω (toACodeL (permTablesPC natP qq))) := by
    have h := permTables_sem (C := C) (env := env) (ω := ω) (rd := rd) (lg := lg) (V0 := V0) S F a
    subst hqq
    exact h.mono (fun _ h => h) (fun _ h => h) (fun _ h => h) fun _ t =>
      ⟨t.vals, t.sigmas, t.cur, t.next, t.last⟩
  have a0 := (a1.append a2 (hd fun i h => by obtain ⟨j, -, h⟩ := h; simp at h)
    fun _ h h' => ⟨h, h'⟩).mono (W' := fun k => stackPW (qq.kDelta + 1) k ∨ numerW k)
      (Out' := fun _ => True) (I' := (· = permHead natP qq ++ V0)) (O' := fun V => ∃ A, V = A ++ V0)
      (by
        rintro k (⟨i, hi, rfl⟩ | h | h | h | rfl)
        · exact .inl ⟨i, by omega, rfl⟩
        · exact .inr h
        · exact .inr h
        · exact .inr h
        · exact .inl ⟨qq.kDelta, by omega, rfl⟩) (fun _ h => h)
      (by
        rintro V ⟨v, z, rfl⟩
        exact ⟨("q_perm_zn", z) :: ("q_perm_eval", v) :: permHead natP qq, rfl⟩) fun _ h => h
  intro x V σ hV hin ha
  subst hV
  obtain ⟨V', σ', e, ⟨h1, h2, h3⟩, h4⟩ := a0 x _ σ rfl hin (hf ▸ ha)
  refine ⟨V', σ', ?_, ⟨h1, h2, ?_⟩, h4⟩
  · rw [semL_seqM, seqM, permHead_sem]
    simpa only [← semL_seqM] using e
  · rw [hf] at h3
    simpa only [permVals, List.append_assoc, List.nil_append] using h3

/-- **The lookups' body adds the lookups' identities**, for both ways to fold.

    In words: let `ls'` be the planned lookups `ls`, with the numbers of their identities from `a`
    on. From variables in which `r` is the modulus and the fold finds the challenge, and a store
    with the block's inputs and any main sum, the body for `ls'` ends normally with the same
    variables, and has added the identities `lookupIds`, as numbers `a`, `a + 1`, …. It changes only
    the main accumulator and the scratch memory.

    Hypotheses: `hls`: `ls'` are the planned lookups but for the numbers; `hnum`: the numbers: a
    lookup has two identities and one for each chunk with a helper; `hn`: there is room; `hh`: the
    helpers that the lines call are declared.

    Used by `lookups_adds` (`Block.lean`) and in `Weighted.lean`. -/
theorem lookupBody_folds (S : QCommon p vk pp ls ts) {a : Nat} {ls' : List LookupPlan}
    (hls : List.Forall₂ (fun l' l => l' = { l with first := l'.first }) ls' ls)
    (hnum : Numbered (fun l => NumAt F l.first) (fun l => 2 + (l.chunks.zip l.hs).length) a ls')
    (hn : Fits F (a + (lookupIds vals vk.cs vk.csDegree).length))
    (hh : HelpersIn C q5 (lookupBodyPC natP ls')) :
    FoldsPiece F rd.y inputs a (lookupIds vals vk.cs vk.csDegree)
      (semL C env ω (toACodeL (lookupBodyPC natP ls'))) := by
  -- Strategy: one list `zs` pairs the lookups of the code with those of the key; `Adds.flatMap`
  -- runs over it. The number of identities of a lookup is compared in the store at hand.
  obtain ⟨zs₀, h1, h2, h3⟩ := lkRels (rd := rd) (lg := lg) S
  by_cases hl : ls' = []
  · subst hl
    cases hls
    have h0 : zs₀ = [] := by simpa using h1
    rw [lookupIds, ← h2, h0]
    exact .nil C env ω
  -- the same pairs, with the lookups of the code
  have hl1 : ls'.length = zs₀.length := by rw [hls.length_eq, ← h1, List.length_map]
  let zs := ls'.zip (zs₀.map (·.2))
  have z1 : zs.map (·.1) = ls' := List.map_fst_zip (by simp; omega)
  have z2 : zs.map (·.2) = zs₀.map (·.2) := List.map_snd_zip (by simp; omega)
  have z3 : ∀ z ∈ zs, ∀ σ, inputs σ → LkRel p vk.cs z.1 z.2.2 z.2.1 σ := by
    intro z hz σ hσ
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
    have i1 : i < ls'.length := by simp [zs] at hi; omega
    have i2 : i < zs₀.length := hl1 ▸ i1
    have i3 : i < ls.length := hls.length_eq ▸ i1
    have R := h3 zs₀[i] (List.getElem_mem i2) σ hσ
    have e1 : zs₀[i].1 = ls[i] := by simp [← h1]
    have e2 : ls'[i] = { ls[i] with first := ls'[i].first } :=
      (List.forall₂_iff_get.1 hls).2 i i1 i3
    have e3 : zs[i] = (ls'[i], zs₀[i].2) := by simp [zs]
    rw [e1] at R
    rw [e3, e2]
    exact ⟨R.m, R.hs, R.z, R.zNext, R.chunks, R.size, R.nonempty, R.table, R.selector⟩
  have ht : lookupIds vals vk.cs vk.csDegree = zs.flatMap fun z => lookupVals vals z.2.1 z.2.2 := by
    rw [lookupIds, ← h2, ← z2, List.flatMap_map]
  have he : ls'.isEmpty = false := by simpa using hl
  rw [lookupBodyPC, he] at hh ⊢
  simp only [Bool.false_eq_true, ite_false] at hh ⊢
  obtain ⟨M, hM⟩ : ∃ M, M = maxParallel ls' := ⟨_, rfl⟩
  rw [← hM] at hh ⊢
  replace hh := (HelpersIn.block hh).right
  have hb : toACodeL [.block (lookupHeadPC natP M ++ ls'.map (lookupPC natP M))] =
      [.block (toACodeL (lookupHeadPC natP M) ++
        zs.flatMap fun z => toACodeL [lookupPC natP M z.1])] := by
    have hc : ∀ l : List LookupPlan, toACodeL (l.map (lookupPC natP M)) =
        l.flatMap fun q => toACodeL [lookupPC natP M q] := by
      intro l
      induction l with
      | nil => rfl
      | cons a l ih => rw [List.flatMap_cons, ← ih]; rfl
    rw [show (zs.flatMap fun z => toACodeL [lookupPC natP M z.1]) =
      (zs.map (·.1)).flatMap fun q => toACodeL [lookupPC natP M q] by rw [List.flatMap_map], z1,
      ← hc, ← toACodeL_append]
    rfl
  rw [ht] at hn
  rw [hb, ht]
  rw [← z1] at hnum
  intro x V0 σ hr hy hi ha
  -- a lookup of the plan has as many identities as the one of the key
  have hlen : ∀ z ∈ zs, (lookupVals vals z.2.1 z.2.2).length =
      2 + (z.1.chunks.zip z.1.hs).length := by
    intro z hz
    have L := z3 z hz σ hi
    have h1 := (mapM_ok L.chunks).length_eq
    have h2 : z.2.1.helperEvals.toList.length = z.1.hs.length := by
      simpa using (congrArg List.length L.hs).symm
    simp only [lookupVals, List.length_append, List.length_map, List.length_zip, h1, h2,
      List.length_cons, List.length_nil]
    omega
  refine Adds.block (Out := fun _ => True) (W := fun k => stackPW (3 * M) k ∨ numerW k) C env ω
    (fun k h => h.elim famW_stack .inl) (fun V0 hr hy => ?_) x V0 σ hr hy hi ha
  have b := Adds.flatMap (step := fun x v : Fr r => x * rd.y + v) (rep := SumAt F rd.y)
    (In := inputs) (W := fun k => stackPW (3 * M) k ∨ numerW k)
    (I := (· = lkHead natP M vals ++ V0)) (quotIn_scratch _) C env ω
    (fun z => toACodeL [lookupPC natP M z.1])
    (fun z => lookupVals vals z.2.1 z.2.2) zs a <| (Numbered.of_map hnum).imp
      (N := a + (zs.flatMap fun z => lookupVals vals z.2.1 z.2.2).length)
      (by rw [List.length_flatMap, List.map_congr_left hlen]) hlen fun z hz n hN hk => by
        have hz1 : z.1 ∈ ls' := z1 ▸ List.mem_map_of_mem hz
        rw [← hlen z hz] at hN
        exact Folds.at (lookup_adds S hr hy (z3 z hz)
          (fun c hc => hM ▸ lk_sizes hz1 hc) ((hn.le hN).at hk)
          (hh.single (List.mem_map_of_mem hz1))) hk
  intro x V σ hV hin ha
  subst hV
  obtain ⟨V', σ', e, ⟨h4, h5, h6⟩, h7⟩ := b x _ σ rfl hin ha
  refine ⟨V', σ', ?_, ⟨⟨_, h4⟩, h5, h6⟩, h7⟩
  exact (semL_append_next _ (lkHead_sem C env ω (vk := vk) F M hr hin)).trans e

/-- **The three families have as many identities as the compiler counted.** The compiler does not
    look at these identities; it counts them (`countsOf`) to know the powers of `y`. With `s > 0`
    products the permutation has `2 + (s - 1) + s` identities. -/
theorem counts_eq (S : QCommon p vk pp ls ts) {n : Midfall.Gen.Quotient.Counts}
    (hn : countsOf vk.cs vk.csDegree = .ok n) :
    (permIds vals vk.cs vk.csDegree frDelta).length = n.perm ∧
      (lookupIds vals vk.cs vk.csDegree).length = n.lookup ∧
      (trashIds vals vk.cs).length = n.trash := by
  -- Strategy: the closed form `permVals` has as many values as its three parts; the number of
  -- products is that of the planner (`permSizes`), which `permCount` computes in the same way.
  refine ⟨?_, lookupIds_length S hn, ?_⟩
  · have hz := permSizes (rd := rd) (lg := lg) S
    obtain ⟨m, h1, h⟩ := bind_ok hn
    obtain ⟨l, -, h⟩ := bind_ok h
    cases h
    have hc : vk.cs.permutation.columns.size = pp.n := by rw [← hz.n]; simp [permArgOf]
    have hd : vk.csDegree - 2 = pp.chunk := hz.chunk
    have h2 := hz.sets
    have h3 := hz.pos
    rw [← hz.m] at h2
    have hl : (permVals permA).length =
        if (permA).zs.length = 0 then 0 else 2 + ((permA).zs.length - 1) + (permA).zs.length := by
      cases h : (permA).zs with
      | nil => simp [permVals, permBoundary, permLinks, h]
      | cons z zs => simp [permVals, permBoundary, permLinks, h]; omega
    rw [permVals_eq S, hl, h2]
    unfold Midfall.Gen.Quotient.permCount at h1
    rw [hc, hd] at h1
    split at h1
    · cases h1
    split at h1
    · next h0 =>
      cases h1
      rw [h0, Nat.zero_add, Nat.div_eq_of_lt (by omega)]; rfl
    · next h0 =>
      cases h1
      have : 0 < (pp.n + pp.chunk - 1) / pp.chunk := Nat.div_pos (by omega) h3
      rw [ite_eq_right (by omega)]
  · obtain ⟨h1, h2⟩ := trashIds_eq S rd lg
    obtain ⟨m, -, h⟩ := bind_ok hn
    obtain ⟨l, -, h⟩ := bind_ok h
    cases h
    simp [h2, h1]

end Families

end Midfall.Proofs.Algebra.Stages
