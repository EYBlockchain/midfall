import MidfallSecurity.Code.Queries
import MidfallSecurity.Core.Planner
import MidfallSecurity.Abstract.RowIdentitiesAux
import Midfall.Proofs.Quotient.Chunks

/-!
# Code.Identities: panic freedom of the identity-evaluation stage

Helper lemmas for C24/T10.  In particular, readable expressions evaluate successfully when the
arrays have the sizes of the key's query lists, and `Logup.expressions` fails only at its one
intended inversion site.  No frozen declaration is changed here.
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Security
open Midfall.Security.Abstract.RowIds
open Midfall.Proofs.Algebra.Stages (TraceKey lIRange_size)

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- The array sizes used by all three verifier expression evaluators. -/
structure EvalSizes (cs : ConstraintSystem (Fr p)) (ae fe ie ch : Array (Fr p)) : Prop where
  advice : ae.size = cs.adviceQueries.size
  fixed : fe.size = cs.fixedQueries.size
  inst : ie.size = cs.instanceQueries.size
  challenges : ch.size = cs.numChallenges

/-- A query which names a key query can be read from an array of the same length. -/
theorem evalE_query_of_namesQuery {qs : Array (Column × Rotation)} {xs : Array (Fr p)}
    {idx : Option ℕ} {col : ℕ} {rot : Rotation} (hs : xs.size = qs.size)
    (h : Midfall.Spec.namesQuery qs idx col rot = true) :
    ∃ v, idx.bind (xs[·]?) = some v := by
  cases idx with
  | none => simp [Midfall.Spec.namesQuery] at h
  | some i =>
      unfold Midfall.Spec.namesQuery at h
      cases hq : qs[i]? with
      | none => simp [hq] at h
      | some q =>
          have hi : i < qs.size := (Array.getElem?_eq_some_iff.mp hq).1
          have hi' : i < xs.size := by rw [hs]; exact hi
          exact ⟨xs[i], by simp [Array.getElem?_eq_getElem hi']⟩

/-- Every readable expression has a value on arrays with the key's sizes. -/
theorem evalE_some_of_readable {cs : ConstraintSystem (Fr p)} {ae fe ie ch : Array (Fr p)}
    (hs : EvalSizes cs ae fe ie ch) (e : Expression (Fr p)) (hr : e.readable cs = true) :
    ∃ v, Midfall.Security.Abstract.Formulas.evalE ae fe ie ch e = some v := by
  induction e with
  | constant c => exact ⟨c, rfl⟩
  | selector s => simp [Expression.readable] at hr
  | fixed q =>
      simpa only [Midfall.Security.Abstract.Formulas.evalE] using
        evalE_query_of_namesQuery hs.fixed hr
  | advice q =>
      simpa only [Midfall.Security.Abstract.Formulas.evalE] using
        evalE_query_of_namesQuery hs.advice hr
  | «instance» q =>
      simpa only [Midfall.Security.Abstract.Formulas.evalE] using
        evalE_query_of_namesQuery hs.inst hr
  | challenge c =>
      simp only [Expression.readable, decide_eq_true_eq] at hr
      have hi : c.index < ch.size := by rw [hs.challenges]; exact hr
      exact ⟨ch[c.index], by simp [Midfall.Security.Abstract.Formulas.evalE,
        Array.getElem?_eq_getElem hi]⟩
  | negated a ih =>
      simp only [Expression.readable] at hr
      obtain ⟨v, hv⟩ := ih hr
      exact ⟨-v, by simp [Midfall.Security.Abstract.Formulas.evalE, hv]⟩
  | sum a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hr
      obtain ⟨u, hu⟩ := iha hr.1
      obtain ⟨v, hv⟩ := ihb hr.2
      exact ⟨u + v, by simp [Midfall.Security.Abstract.Formulas.evalE, hu, hv]⟩
  | product a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hr
      obtain ⟨u, hu⟩ := iha hr.1
      obtain ⟨v, hv⟩ := ihb hr.2
      exact ⟨u * v, by simp [Midfall.Security.Abstract.Formulas.evalE, hu, hv]⟩
  | scaled a c ih =>
      simp only [Expression.readable] at hr
      obtain ⟨v, hv⟩ := ih hr
      exact ⟨v * c, by simp [Midfall.Security.Abstract.Formulas.evalE, hv]⟩

/-- The common callback shape turns an own-evaluator value into a successful Reference evaluation. -/
theorem evaluate_ok_of_cbShape {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {ae fe ie ch : Array (Fr p)} (hcb : CbShape cb ae fe ie ch) {e : Expression (Fr p)} {v : Fr p}
    (hv : Midfall.Security.Abstract.Formulas.evalE ae fe ie ch e = some v) :
    ∃ w, Expression.evaluate cb e = .ok w := by
  have ht : (Expression.evaluate cb e).toOption = some v := by
    rw [evaluate_toOption hcb, hv]
  cases he : Expression.evaluate cb e with
  | ok w => exact ⟨w, rfl⟩
  | error err => simp [he] at ht

/-- Gate callbacks evaluate every readable expression successfully. -/
theorem evaluate_verifier_ok_of_readable {cs : ConstraintSystem (Fr p)} {ae fe ie ch : Array (Fr p)}
    (hs : EvalSizes cs ae fe ie ch) {e : Expression (Fr p)} (hr : e.readable cs = true) :
    ∃ v, Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) e = .ok v := by
  obtain ⟨v, hv⟩ := evalE_some_of_readable hs e hr
  exact evaluate_ok_of_cbShape (shape_verifier ae fe ie ch) hv

/-- LogUp callbacks evaluate every readable expression successfully. -/
theorem evaluate_logup_ok_of_readable {cs : ConstraintSystem (Fr p)} {ae fe ie ch : Array (Fr p)}
    (hs : EvalSizes cs ae fe ie ch) {e : Expression (Fr p)} (hr : e.readable cs = true) :
    ∃ v, Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
  obtain ⟨v, hv⟩ := evalE_some_of_readable hs e hr
  exact evaluate_ok_of_cbShape (shape_logup ae fe ie ch) hv

/-- Trash callbacks evaluate every readable expression successfully. -/
theorem evaluate_trash_ok_of_readable {cs : ConstraintSystem (Fr p)} {ae fe ie ch : Array (Fr p)}
    (hs : EvalSizes cs ae fe ie ch) {e : Expression (Fr p)} (hr : e.readable cs = true) :
    ∃ v, Expression.evaluate (Trash.evalCallbacks ae fe ie ch) e = .ok v := by
  obtain ⟨v, hv⟩ := evalE_some_of_readable hs e hr
  exact evaluate_ok_of_cbShape (shape_trash ae fe ie ch) hv

/-- A successful `mapM` over `Except`, from successful steps. -/
theorem mapM_ok_of_forall {α β : Type} {f : α → Except Fault β} :
    ∀ {l : List α}, (∀ x ∈ l, ∃ y, f x = .ok y) → ∃ ys, l.mapM f = .ok ys
  | [], _ => ⟨[], rfl⟩
  | x :: l, h => by
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨ys, hys⟩ := mapM_ok_of_forall (l := l) fun z hz => h z (List.mem_cons_of_mem x hz)
      exact ⟨y :: ys, by rw [List.mapM_cons, hy, hys]; rfl⟩

/-- A successful `mapExceptArray`, from successful steps. -/
theorem mapExceptArray_ok_of_forall {α β : Type} {f : α → Except Fault β} {xs : Array α}
    (h : ∀ x ∈ xs.toList, ∃ y, f x = .ok y) : ∃ ys, mapExceptArray f xs = .ok ys := by
  suffices H : ∀ (l : List α) (acc : Array β), (∀ x ∈ l, ∃ y, f x = .ok y) →
      ∃ ys, mapExceptArray.go f l acc = .ok ys by
    exact H xs.toList #[] h
  intro l
  induction l with
  | nil => intro acc _; exact ⟨acc, rfl⟩
  | cons x l ih =>
      intro acc h
      obtain ⟨y, hy⟩ := h x List.mem_cons_self
      obtain ⟨ys, hys⟩ := ih (acc.push y) fun z hz => h z (List.mem_cons_of_mem x hz)
      exact ⟨ys, by simp only [mapExceptArray.go, hy, bind, Except.bind]; exact hys⟩

/-- `linearIn` plus readability identifies a fixed-query entry of the selector's column. -/
theorem fixed_mem_of_linearIn_readable {cs : ConstraintSystem (Fr p)} {s : ℕ}
    {e : Expression (Fr p)} (hl : linearIn cs s e = true) (hr : e.readable cs = true) :
    ∃ q ∈ cs.fixedQueries.toList, q.1.index = s := by
  induction e with
  | fixed q =>
      simp only [linearIn, Bool.and_eq_true, beq_iff_eq] at hl
      simp only [Expression.readable] at hr
      cases hi : q.index with
      | none => simp [Midfall.Spec.namesQuery, hi] at hr
      | some i =>
          unfold Midfall.Spec.namesQuery at hr
          rw [hi] at hr
          cases hq : cs.fixedQueries[i]? with
          | none => simp [hq] at hr
          | some q' =>
              simp only [hq, Bool.and_eq_true, beq_iff_eq] at hr
              exact ⟨q', Array.mem_toList_iff.mpr (Array.mem_of_getElem? hq), hr.1.trans hl.1⟩
  | negated a ih =>
      simp only [linearIn] at hl
      simp only [Expression.readable] at hr
      exact ih hl hr
  | scaled a c ih =>
      simp only [linearIn] at hl
      simp only [Expression.readable] at hr
      exact ih hl hr
  | sum a b iha ihb =>
      simp only [linearIn, Bool.and_eq_true] at hl
      simp only [Expression.readable, Bool.and_eq_true] at hr
      exact iha hl.1 hr.1
  | product a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hr
      simp only [linearIn, Bool.or_eq_true, Bool.and_eq_true] at hl
      rcases hl with ⟨hla, -⟩ | ⟨-, hlb⟩
      · exact iha hla hr.1
      · exact ihb hlb hr.2
  | constant c => simp [linearIn] at hl
  | selector s => simp [linearIn] at hl
  | advice q => simp [linearIn] at hl
  | «instance» q => simp [linearIn] at hl
  | challenge c => simp [linearIn] at hl

/-- The verifier's gate tag is the index of `firstSimple`. -/
theorem gateTag_eq_firstSimple {F : Type} (g : Gate F) :
    ((g.queriedSelectors.toList.filter (fun s => s.isSimple)).map (fun s => s.index)).head? =
      (Midfall.Spec.firstSimple g).map (·.index) := by
  rw [List.head?_map, List.head?_filter]
  rfl

/-- A gate's first simple selector has a fixed commitment under C24 and `KeyOf`. -/
theorem firstSimple_lt_fixedCommitments {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    {G₂ Gₜ : Type} [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (hG : KeyGaps vk) :
    ∀ g ∈ C.cs.gates.toList, ∀ poly ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size := by
  intro g hg poly hp s hs
  have hsel := hK.selectors.1 g (by simpa using hg) poly (by simpa using hp)
  rw [hs] at hsel
  have hread : poly.readable C.cs = true := by
    apply hK.queries poly
    simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl ⟨g, hg, hp⟩)
  obtain ⟨q, hq, hqs⟩ := fixed_mem_of_linearIn_readable hsel.1 hread
  have hq' : q ∈ vk.cs.fixedQueries.toList := by rwa [hK.cs]
  have hlt : s.index < C.cs.numFixedColumns := by
    have := hG.fixed q hq'
    rw [hK.cs] at this
    simpa [hqs] using this
  exact (Array.getElem?_eq_some_iff.mp (hK.fixed s.index hlt)).1

/-- `permQueried` gives a successful current-row query lookup for every permutation column. -/
theorem getAnyQueryIndex_ok_of_permQueried {cs : ConstraintSystem (Fr p)}
    (hp : Midfall.Gen.permQueried cs = true) {col : Column}
    (hc : col ∈ cs.permutation.columns.toList) :
    ∃ idx, cs.getAnyQueryIndex col Rotation.cur = .ok idx := by
  unfold Midfall.Gen.permQueried at hp
  rw [← Array.all_toList, List.all_eq_true] at hp
  have h := hp col hc
  cases hq : cs.getAnyQueryIndex col Rotation.cur with
  | ok idx => exact ⟨idx, rfl⟩
  | error e => simp [hq] at h

/-- A successful current-row query lookup returns an index in the corresponding query array. -/
theorem getAnyQueryIndex_lt {cs : ConstraintSystem (Fr p)} {col : Column} {idx : ℕ}
    (hq : cs.getAnyQueryIndex col Rotation.cur = .ok idx) :
    match col.columnType with
    | .advice _ => idx < cs.adviceQueries.size
    | .fixed => idx < cs.fixedQueries.size
    | .instance => idx < cs.instanceQueries.size := by
  cases hct : col.columnType with
  | advice a =>
      unfold ConstraintSystem.getAnyQueryIndex at hq
      rw [hct] at hq
      unfold ConstraintSystem.getAdviceQueryIndex at hq
      cases hf : cs.adviceQueries.toList.findIdx? (fun q => q == (col, Rotation.cur)) with
      | none => simp [hf] at hq
      | some i =>
          simp only [hf, Except.ok.injEq] at hq
          subst idx
          simpa using (List.findIdx?_eq_some_iff_getElem.mp hf).1
  | fixed =>
      unfold ConstraintSystem.getAnyQueryIndex at hq
      rw [hct] at hq
      unfold ConstraintSystem.getFixedQueryIndex at hq
      cases hf : cs.fixedQueries.toList.findIdx? (fun q => q == (col, Rotation.cur)) with
      | none => simp [hf] at hq
      | some i =>
          simp only [hf, Except.ok.injEq] at hq
          subst idx
          simpa using (List.findIdx?_eq_some_iff_getElem.mp hf).1
  | «instance» =>
      unfold ConstraintSystem.getAnyQueryIndex at hq
      rw [hct] at hq
      unfold ConstraintSystem.getInstanceQueryIndex at hq
      cases hf : cs.instanceQueries.toList.findIdx? (fun q => q == (col, Rotation.cur)) with
      | none => simp [hf] at hq
      | some i =>
          simp only [hf, Except.ok.injEq] at hq
          subst idx
          simpa using (List.findIdx?_eq_some_iff_getElem.mp hf).1

/-- Permutation-column evaluation succeeds under `permQueried` and the evaluation-array sizes. -/
theorem columnEval_ok {cs : ConstraintSystem (Fr p)} {ae fe ie ch : Array (Fr p)}
    (hs : EvalSizes cs ae fe ie ch) (hp : Midfall.Gen.permQueried cs = true)
    {col : Column} (hc : col ∈ cs.permutation.columns.toList) :
    ∃ v, Permutation.columnEval cs col ae fe ie = .ok v := by
  obtain ⟨idx, hq⟩ := getAnyQueryIndex_ok_of_permQueried hp hc
  have hb := getAnyQueryIndex_lt hq
  unfold Permutation.columnEval
  rw [hq]
  cases hct : col.columnType with
  | advice a =>
      rw [hct] at hb
      have hi : idx < ae.size := by rw [hs.advice]; exact hb
      exact ⟨ae[idx], atIndex_ok hi _⟩
  | fixed =>
      rw [hct] at hb
      have hi : idx < fe.size := by rw [hs.fixed]; exact hb
      exact ⟨fe[idx], atIndex_ok hi _⟩
  | «instance» =>
      rw [hct] at hb
      have hi : idx < ie.size := by rw [hs.inst]; exact hb
      exact ⟨ie[idx], atIndex_ok hi _⟩

/-- The Lagrange prelude succeeds whenever the blinding factors compute. -/
theorem lagrangeTriple_ok {G₁ : Type} (vk : VerifyingKey (Fr p) G₁) (x xn : Fr p) {b : ℕ}
    (hb : vk.cs.blindingFactors = .ok b) : ∃ tri, lagrangeTriple vk x xn = .ok tri := by
  unfold lagrangeTriple
  rw [hb]
  dsimp only [bind, Except.bind]
  simp [lIRange_size]
  exact ⟨_, rfl⟩

/-- Rewriting a whole monadic step from the equation of its first computation. -/
theorem bind_of_ok {α β : Type} {r : Except Fault α} {a : α} (h : r = .ok a)
    (f : α → Except Fault β) : (r >>= f) = f a := by rw [h]; rfl

/-- Successful computations can be composed without exposing the `do` notation's normal form. -/
theorem exists_ok_bind {α β : Type} {r : Except Fault α} {f : α → Except Fault β}
    (h : ∃ a, r = .ok a) (hf : ∀ a, r = .ok a → ∃ b, f a = .ok b) :
    ∃ b, (r >>= f) = .ok b := by
  obtain ⟨a, ha⟩ := h
  cases r with
  | ok a' =>
      cases ha
      exact hf a rfl
  | error e => cases ha

/-- A computation known to succeed is safe, with any property following from its success equation. -/
theorem safeE_of_exists_ok {α : Type} {S : String → Prop} {Q : α → Prop} {r : Except Fault α}
    (h : ∃ a, r = .ok a) (hq : ∀ a, r = .ok a → Q a) : SafeE S Q r := by
  cases r with
  | ok a => exact hq a rfl
  | error e =>
      obtain ⟨a, ha⟩ := h
      cases ha

/-- A relation held along two lists holds of some left partner of every right member. -/
theorem forall₂_mem_right {α β : Type} {R : α → β → Prop} {l : List α} {r : List β}
    (h : List.Forall₂ R l r) {b : β} (hb : b ∈ r) : ∃ a ∈ l, R a b := by
  induction h with
  | nil => cases hb
  | cons hab htail ih =>
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨_, List.mem_cons_self, hab⟩
      · obtain ⟨a, ha, hR⟩ := ih hb
        exact ⟨a, List.mem_cons_of_mem _ ha, hR⟩

/-- The selector-tag postcondition used by the linearization commitment. -/
def TagsBelow {G : Type} (vk : VerifyingKey (Fr p) G) (es : Array (Option Nat × Fr p)) : Prop :=
  ∀ e ∈ es.toList, ∀ c, e.1 = some c → c < vk.fixedCommitments.size

/-- The gate fold succeeds and every tag is an existing fixed commitment. -/
theorem gateFold_safe {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p]
    [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type} [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (hG : KeyGaps vk)
    {ae fe ie ch : Array (Fr p)} (hs : EvalSizes vk.cs ae fe ie ch) :
    SafeE (· = "proofs/src/plonk/logup.rs:460") (TagsBelow vk)
      (vk.cs.gates.toList.foldlM (init := (#[] : Array (Option Nat × Fr p))) fun acc g => do
        let es ← mapExceptArray
          (fun poly => Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly)
          g.polynomials
        let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
        let simples := sels.map (fun s => s.index)
        let selIdx := match simples with | x :: _ => some x | [] => none
        pure (acc ++ (es.map fun e => (selIdx, e)))) := by
  have hread : ∀ g ∈ vk.cs.gates.toList, ∀ poly ∈ g.polys.toList,
      poly.readable vk.cs = true := by
    intro g hg poly hp
    rw [hK.cs]
    apply hK.queries poly
    simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
    have hg' : g ∈ C.cs.gates.toList := by rwa [← hK.cs]
    have hp' : poly ∈ g.polys.toList := hp
    exact Or.inl (Or.inl ⟨g, hg', hp'⟩)
  have htag : ∀ g ∈ vk.cs.gates.toList, ∀ poly ∈ g.polys.toList, ∀ s,
      Midfall.Spec.firstSimple g = some s → s.index < vk.fixedCommitments.size := by
    intro g hg poly hp
    have hg' : g ∈ C.cs.gates.toList := by rwa [← hK.cs]
    exact firstSimple_lt_fixedCommitments hK hG g hg' poly hp
  refine SafeE.foldlM (I := fun _ out => TagsBelow vk out) _ (by simp [TagsBelow]) ?_
  intro pre g acc hg hacc
  cases hp : g.polys.toList with
  | nil =>
      have hge : g.polys = #[] := by
        apply Array.eq_empty_of_size_eq_zero
        have := congrArg List.length hp
        simpa using this
      simp only [Gate.polynomials, hge, Array.toList_empty, mapExceptArray, mapExceptArray.go,
        bind, Except.bind, pure, Except.pure, Array.map_empty, Array.append_empty]
      exact hacc
  | cons poly ps =>
      have hpoly : poly ∈ g.polys.toList := by rw [hp]; exact List.mem_cons_self
      have hmap : ∃ es, mapExceptArray
          (fun poly => Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly)
          g.polynomials = .ok es := by
        apply mapExceptArray_ok_of_forall
        intro e he
        have he' : e ∈ g.polys.toList := by
          simpa only [Gate.polynomials, Array.mem_toList_iff] using he
        exact evaluate_verifier_ok_of_readable hs (hread g hg e he')
      obtain ⟨es, hes⟩ := hmap
      rw [hes]
      let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
      let simples := sels.map (fun s => s.index)
      let selIdx := match simples with | x :: _ => some x | [] => none
      have htagc : ∀ c, selIdx = some c → c < vk.fixedCommitments.size := by
        have heq : selIdx = (Midfall.Spec.firstSimple g).map (·.index) := by
          dsimp only [selIdx, simples, sels]
          rw [← gateTag_eq_firstSimple g]
          cases (g.queriedSelectors.toList.filter (fun s => s.isSimple)).map (fun s => s.index) <;> rfl
        rw [heq]
        cases hfs : Midfall.Spec.firstSimple g with
        | none => simp
        | some s =>
            simp only [Option.map_some, Option.some.injEq]
            intro c hc
            subst c
            exact htag g hg poly hpoly s hfs
      apply SafeE.ok
      intro e he c hc
      simp only [Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at he
      rcases he with he | ⟨v, hv, rfl⟩
      · exact hacc e he c hc
      · exact htagc c hc

/-- The middle permutation identities succeed when every non-final set has its last evaluation. -/
theorem permutationMiddle_ok {sets : Array (Permutation.SetEvaluated (Fr p))} (l0 : Fr p)
    (hlast : ∀ i s, sets.toList[i]? = some s → i + 1 < sets.size →
      s.permutationProductLastEval.isSome) :
    ∃ mid, ((sets.toList.drop 1).zip sets.toList).mapM
      (fun x : Permutation.SetEvaluated (Fr p) × Permutation.SetEvaluated (Fr p) =>
        match x.2.permutationProductLastEval with
        | none => (Except.error (Fault.panic "proofs/src/plonk/permutation.rs:225") : Except Fault (Fr p))
        | some prevLast => .ok ((x.1.permutationProductEval - prevLast) * l0)) = .ok mid := by
  apply mapM_ok_of_forall
  intro pair hp
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hp
  have hj' : j + 1 < sets.size := by
    have hjlen := hj
    simp only [List.length_zip, List.length_drop, Array.length_toList] at hjlen
    omega
  have hjlt : j < sets.size := by omega
  have hget2 : pair.2 = sets.toList[j]'(by simpa using hjlt) := by
    have h2 := congrArg Prod.snd hget
    have h2' : sets.toList[j]'(by simpa using hjlt) = pair.2 := by
      simpa only [List.getElem_zip] using h2
    exact h2'.symm
  have hs : sets.toList[j]? = some pair.2 := by
    rw [hget2, List.getElem?_eq_getElem]
  have hsOpt := hlast j pair.2 hs hj'
  cases hl : pair.2.permutationProductLastEval with
  | none => rw [hl] at hsOpt; contradiction
  | some e => exact ⟨(pair.1.permutationProductEval - e) * l0, by simp [hl]⟩

/-- All permutation identities succeed under `permQueried`, the evaluation sizes, and the
last-evaluation shape established by `readAlgebra`. -/
theorem permutationExpressions_ok {cs : ConstraintSystem (Fr p)} {csDegree : ℕ}
    {sets : Array (Permutation.SetEvaluated (Fr p))} {common : Permutation.CommonEvaluated (Fr p)}
    {ae fe ie ch : Array (Fr p)} (hs : EvalSizes cs ae fe ie ch)
    (hp : Midfall.Gen.permQueried cs = true) (hdeg : 0 < csDegree - 2)
    (hlast : ∀ i s, sets.toList[i]? = some s → i + 1 < sets.size →
      s.permutationProductLastEval.isSome)
    (l0 lLast lBlind beta gamma x delta : Fr p) :
    ∃ out, Permutation.expressions cs csDegree sets common ae fe ie l0 lLast lBlind beta gamma x
      delta = .ok out := by
  classical
  have hcol : ∀ col ∈ cs.permutation.columns.toList,
      ∃ v, Permutation.columnEval cs col ae fe ie = .ok v := by
    intro col hc
    exact columnEval_ok hs hp hc
  let ev : Column → Fr p := fun col =>
    if hc : col ∈ cs.permutation.columns.toList then Classical.choose (hcol col hc) else 0
  have hev : ∀ col ∈ cs.permutation.columns.toList,
      Permutation.columnEval cs col ae fe ie = .ok (ev col) := by
    intro col hc
    simp only [ev, dif_pos hc]
    exact Classical.choose_spec (hcol col hc)
  obtain ⟨mid, hmid⟩ := permutationMiddle_ok l0 hlast
  let n := min sets.size (min (Permutation.numChunksOf cs.permutation.columns.size (csDegree - 2))
    (Permutation.numChunksOf common.permutationEvals.size (csDegree - 2)))
  have hbody : ∀ ci ∈ List.range n, ∃ b, (do
      let set ← Permutation.atIndex sets ci "proofs/src/plonk/permutation.rs:240"
      let cols := Permutation.chunkOf cs.permutation.columns ci (csDegree - 2)
      let permEvals := Permutation.chunkOf common.permutationEvals ci (csDegree - 2)
      let mut left := set.permutationProductNextEval
      for (col, permEval) in List.zip cols permEvals do
        let eval ← Permutation.columnEval cs col ae fe ie (right := false)
        left := left * (eval + beta * permEval + gamma)
      let mut right := set.permutationProductEval
      let mut currentDelta := (beta * x) * powVartime delta (ci * (csDegree - 2))
      for col in cols do
        let eval ← Permutation.columnEval cs col ae fe ie (right := true)
        right := right * (eval + currentDelta + gamma)
        currentDelta := currentDelta * delta
      pure ((left - right) * (1 - (lLast + lBlind)))) = .ok b := by
    intro ci hci
    have hi : ci < n := List.mem_range.mp hci
    have his : ci < sets.size := by dsimp only [n] at hi; omega
    have hmem : ∀ col ∈ Permutation.chunkOf cs.permutation.columns ci (csDegree - 2),
        col ∈ cs.permutation.columns.toList := by
      intro col hc
      exact List.mem_of_mem_drop (List.mem_of_mem_take hc)
    have hL := Midfall.Security.Abstract.RowIds.perm_left
      (f := fun col => Permutation.columnEval cs col ae fe ie)
      (ev := ev) beta gamma
      ((Permutation.chunkOf cs.permutation.columns ci (csDegree - 2)).zip
        (Permutation.chunkOf common.permutationEvals ci (csDegree - 2)))
      (fun q hq => hev q.1 (hmem q.1 (List.of_mem_zip hq).1))
      sets[ci].permutationProductNextEval
    have hR := Midfall.Security.Abstract.RowIds.perm_right
      (f := fun col => Permutation.columnEval cs col ae fe ie (right := true))
      (ev := ev) gamma delta (Permutation.chunkOf cs.permutation.columns ci (csDegree - 2))
      (fun col hc => Midfall.Security.Abstract.RowIds.columnEval_right (hev col (hmem col hc)))
      sets[ci].permutationProductEval ((beta * x) * powVartime delta (ci * (csDegree - 2)))
    beta_reduce at hL hR
    apply exists_ok_bind ⟨sets[ci], atIndex_ok his _⟩
    intro set hset
    rw [atIndex_ok his] at hset
    cases hset
    apply exists_ok_bind ⟨_, hL⟩
    intro left hleft
    apply exists_ok_bind ⟨_, hR⟩
    intro right hright
    exact ⟨_, rfl⟩
  obtain ⟨products, hproducts⟩ := mapM_ok_of_forall hbody
  dsimp only [n] at hproducts
  unfold Permutation.expressions
  simp only [hdeg, ↓reduceIte]
  apply exists_ok_bind ⟨mid, hmid⟩
  intro middle hmiddle
  apply exists_ok_bind ⟨products, hproducts⟩
  intro products' hproducts'
  exact ⟨_, rfl⟩

/-- Successful lookup chunking preserves the selector and table. -/
theorem chunkByDegree_projections {F : Type} {l : LogupBatchedArgument F}
    {cl : LogupChunkedArgument F} {deg : ℕ} (h : l.chunkByDegree deg = .ok cl) :
    cl.selector = l.selector ∧ cl.tableExpressions = l.tableExpressions := by
  unfold LogupBatchedArgument.chunkByDegree at h
  obtain ⟨nb, hnb, h⟩ := bind_eq_ok.mp h
  obtain ⟨chunks, hchunks, h⟩ := bind_eq_ok.mp h
  cases h
  exact ⟨rfl, rfl⟩

/-- One chunked LogUp expression succeeds or panics only at the intended inversion site. -/
theorem logupExpressions_safe {cs : ConstraintSystem (Fr p)}
    {l : LogupBatchedArgument (Fr p)} {cl : LogupChunkedArgument (Fr p)} {csDegree : ℕ}
    (hl : l ∈ cs.lookups.toList) (hchunk : l.chunkByDegree csDegree = .ok cl)
    (hQ : QueriesConsistent cs) {ae fe ie ch : Array (Fr p)} (hs : EvalSizes cs ae fe ie ch)
    (ev : Logup.Evals (Fr p)) (l0 lLast lBlind theta beta : Fr p) :
    SafeE (· = "proofs/src/plonk/logup.rs:460") (fun _ => True)
      (Logup.expressions ev l0 lLast lBlind theta beta cl ae fe ie ch) := by
  let a : Midfall.Proofs.Algebra.Stages.IdIn (Fr p) :=
    { advice := ae, fixed := fe, inst := ie, chal := ch, sigma := #[], sets := #[],
      lookups := #[], trash := #[], theta := theta, beta := beta, gamma := 0, tau := 0,
      x := 0, l0 := l0, lLast := lLast, lBlind := lBlind }
  have hproj := chunkByDegree_projections hchunk
  have hread : ∀ e : Expression (Fr p),
      (e = cl.selector ∨ e ∈ cl.tableExpressions ∨
        (∃ c ∈ cl.inputExpressionChunks, ∃ es ∈ c, e ∈ es) → e.readable cs = true) := by
    intro e he
    apply hQ e
    simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
    apply Or.inl
    apply Or.inr
    refine ⟨l, hl, ?_⟩
    rcases he with rfl | he | ⟨chunk, hc, inputs, hi, he⟩
    · apply Or.inl
      rw [hproj.1]
      exact List.mem_cons_self
    · apply Or.inr
      rw [← hproj.2]
      exact Array.mem_toList_iff.mpr he
    · apply Or.inl
      apply List.mem_cons_of_mem
      apply List.mem_flatMap.mpr
      have hm : inputs ∈ l.inputExpressions := (Midfall.Proofs.Quotient.chunkByDegree_mem hchunk inputs).mp ⟨chunk, hc, hi⟩
      exact ⟨inputs, Array.mem_toList_iff.mpr hm, Array.mem_toList_iff.mpr he⟩
  have hv : ∀ e, e = cl.selector ∨ e ∈ cl.tableExpressions ∨
      (∃ c ∈ cl.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (Midfall.Proofs.Algebra.Stages.exprT a e) := by
    intro e he
    obtain ⟨v, hv⟩ := evaluate_logup_ok_of_readable hs (hread e he)
    have heq := Midfall.Security.Abstract.RowIds.exprT_eq_of_logup_ok (a := a) hv
    rw [heq]
    exact hv
  have hrun := Midfall.Proofs.Algebra.Stages.lookup_run (a := a) (ev := ev) (l := cl) hv
  cases hr : Logup.expressions ev l0 lLast lBlind theta beta cl ae fe ie ch with
  | ok es => exact trivial
  | error e =>
      rw [hr] at hrun
      have he := hrun.1
      subst e
      exact rfl

/-- Trash identities never panic when their selector and constraints are readable. -/
theorem trashExpressions_safe {cs : ConstraintSystem (Fr p)} {t : TrashArgument (Fr p)}
    (ht : t ∈ cs.trashcans.toList) (hQ : QueriesConsistent cs) {ae fe ie ch : Array (Fr p)}
    (hs : EvalSizes cs ae fe ie ch) (ev : Trash.Eval (Fr p)) (r : Fr p) :
    SafeE (· = "proofs/src/plonk/logup.rs:460") (fun _ => True)
      (Trash.expressions ev t r ae fe ie ch) := by
  have hread : ∀ e ∈ t.selector :: t.constraintExpressions.toList, e.readable cs = true := by
    intro e he
    apply hQ e
    simp only [Midfall.Spec.quotientPolys, List.mem_append, List.mem_flatMap]
    exact Or.inr ⟨t, ht, he⟩
  unfold Trash.expressions
  dsimp only
  refine SafeE.bind (SafeE.foldlM (I := fun _ _ => True) _ trivial ?_) fun compressed _ => ?_
  · intro pre e acc he hacc
    have he' : e ∈ t.selector :: t.constraintExpressions.toList := List.mem_cons_of_mem _ he
    refine SafeE.bind (safeE_of_exists_ok (evaluate_trash_ok_of_readable hs (hread e he'))
      (fun _ _ => trivial)) fun v _ => SafeE.ok trivial
  · refine SafeE.bind (safeE_of_exists_ok
      (evaluate_trash_ok_of_readable hs (hread t.selector List.mem_cons_self))
      (fun _ _ => trivial)) fun q _ => SafeE.ok trivial

/-- One proof's complete identity block is safe and has only existing fixed-commitment tags. -/
theorem oneProof_safe {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p]
    [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type} [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) (hG : KeyGaps vk)
    {ae fe ie ch : Array (Fr p)} (hs : EvalSizes vk.cs ae fe ie ch)
    {pe : Array (Permutation.SetEvaluated (Fr p))}
    (hlast : ∀ i s, pe.toList[i]? = some s → i + 1 < pe.size →
      s.permutationProductLastEval.isSome)
    (le : Array (Logup.Evals (Fr p))) (te : Array (Trash.Eval (Fr p)))
    (common : Permutation.CommonEvaluated (Fr p))
    (l0 lLast lBlind beta gamma theta trashChallenge x delta : Fr p) :
    SafeE (· = "proofs/src/plonk/logup.rs:460") (TagsBelow vk) (do
      let cb := Expression.verifierCallbacks (F := Fr p) ae fe ie ch
      let gateTerms ← vk.cs.gates.toList.foldlM (init := #[]) fun acc g => do
        let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
        let sels := g.queriedSelectors.toList.filter (fun s => s.isSimple)
        let simples := sels.map (fun s => s.index)
        let selIdx := match simples with | x :: _ => some x | [] => none
        pure (acc ++ (es.map fun e => (selIdx, e)))
      let permEs ← Permutation.expressions (p := p) vk.cs vk.csDegree pe common ae fe ie l0
        lLast lBlind beta gamma x delta
      let chunked ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
      let lookupTerms ← (List.zip le.toList chunked.toList).foldlM (init := #[]) fun acc pair => do
        let es ← Logup.expressions (p := p) pair.1 l0 lLast lBlind theta beta pair.2 ae fe ie ch
        pure (acc ++ (es.map fun e => (none, e)))
      let trashTerms ← (List.zip te.toList vk.cs.trashcans.toList).foldlM (init := #[])
        fun acc pair => do
          let es ← Trash.expressions (p := p) pair.1 pair.2 trashChallenge ae fe ie ch
          pure (acc ++ (es.map fun e => (none, e)))
      pure (gateTerms ++ (permEs.map fun e => (none, e)) ++ lookupTerms ++ trashTerms)) := by
  have hQ : QueriesConsistent vk.cs := by rw [hK.cs]; exact hK.queries
  refine SafeE.bind (gateFold_safe hK hG hs) fun gateTerms hgates => ?_
  have hdeg : 0 < vk.csDegree - 2 := by have := hK.shape.trace.degree; omega
  refine SafeE.bind (safeE_of_exists_ok
    (permutationExpressions_ok hs hG.perm hdeg hlast l0 lLast lBlind beta gamma x delta)
    (fun _ _ => trivial)) fun permEs _ => ?_
  refine SafeE.bind (SafeE.mapExcept (R := fun l cl => l.chunkByDegree vk.csDegree = .ok cl)
    vk.cs.lookups ?_) fun chunked hchunked => ?_
  · intro l hl
    obtain ⟨cl, hcl⟩ := hK.shape.trace.chunks l hl
    rw [hcl]
    exact SafeE.ok rfl
  refine SafeE.bind (SafeE.foldlM (I := fun _ out => TagsBelow vk out) _
    (by simp [TagsBelow]) ?_) fun lookupTerms hlookups => ?_
  · intro pre pair acc hp hacc
    obtain ⟨ev, cl⟩ := pair
    have hclmem : cl ∈ chunked.toList := (List.of_mem_zip hp).2
    obtain ⟨l, hl, hchunk⟩ := forall₂_mem_right hchunked hclmem
    refine SafeE.bind (logupExpressions_safe hl hchunk hQ hs ev l0 lLast lBlind theta beta)
      fun es _ => SafeE.ok ?_
    intro e he c hc
    simp only [Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at he
    rcases he with he | ⟨v, hv, rfl⟩
    · exact hacc e he c hc
    · simp at hc
  refine SafeE.bind (SafeE.foldlM (I := fun _ out => TagsBelow vk out) _
    (by simp [TagsBelow]) ?_) fun trashTerms htrash => ?_
  · intro pre pair acc hp hacc
    obtain ⟨ev, t⟩ := pair
    have ht : t ∈ vk.cs.trashcans.toList := (List.of_mem_zip hp).2
    refine SafeE.bind (trashExpressions_safe ht hQ hs ev trashChallenge) fun es _ => SafeE.ok ?_
    intro e he c hc
    simp only [Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at he
    rcases he with he | ⟨v, hv, rfl⟩
    · exact hacc e he c hc
    · simp at hc
  apply SafeE.ok
  intro e he c hc
  simp only [Array.toList_append, List.mem_append, Array.toList_map, List.mem_map] at he
  rcases he with (((hg | ⟨v, hv, rfl⟩) | hl) | ht)
  · exact hgates e hg c hc
  · simp at hc
  · exact hlookups e hl c hc
  · exact htrash e ht c hc

/-- C24 stage 3b, with only the first-half size postconditions as run hypotheses. -/
theorem partiallyEvaluate_safe_aux {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ p]
    [Module (ZMod p) (Additive G₁)] {G₂ Gₜ : Type} [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (delta : Fr p) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (hG : KeyGaps vk) (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (htr : TraceRows vk tr) (halg : AlgRows vk 1 alg) :
    SafeE (· = "proofs/src/plonk/logup.rs:460") (TagsBelow vk)
      (Midfall.Halo2.partiallyEvaluateIdentities (delta := delta) vk alg.fixedEvals
        alg.instanceEvals alg.adviceEvals (alg.permutationsEvaluated.map fun e => e.sets)
        (alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated)
        (alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated)
        alg.permutationsCommon alg.x alg.xn tr.beta tr.gamma tr.theta tr.trashChallenge
        tr.challenges) := by
  obtain ⟨bf, hbf, hbl⟩ := hK.shape.blinding
  unfold Midfall.Halo2.partiallyEvaluateIdentities
  refine SafeE.bind (safeE_of_exists_ok (lagrangeTriple_ok vk alg.x alg.xn hbf)
    (fun _ _ => trivial)) fun tri _ => ?_
  let zipped := List.zip
    (List.zip (List.zip (List.zip alg.adviceEvals.toList alg.instanceEvals.toList)
      (alg.permutationsEvaluated.map fun e => e.sets).toList)
      (alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated).toList)
      (alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated).toList
  refine SafeE.foldlM (I := fun _ out => TagsBelow vk out) zipped
    (init := (#[] : Array (Option Nat × Fr p))) (by intro e he; simp at he) ?_
  intro pre e acc he hacc
  obtain ⟨⟨⟨⟨ae, ie⟩, pe⟩, le⟩, te⟩ := e
  have m4 := List.of_mem_zip he
  have m3 := List.of_mem_zip m4.1
  have m2 := List.of_mem_zip m3.1
  have m1 := List.of_mem_zip m2.1
  have hs : EvalSizes vk.cs ae alg.fixedEvals ie tr.challenges :=
    ⟨halg.advice ae m1.1, halg.fixed, halg.instances ie m1.2, htr.challenges⟩
  have hmem : pe ∈ (alg.permutationsEvaluated.toList.map (fun e => e.sets)) := by
    simpa only [Array.toList_map] using m2.2
  obtain ⟨ev, hev, hsets⟩ := List.mem_map.mp hmem
  have hpe : PermEvalOk ev := halg.perm ev hev
  subst pe
  have hlast : ∀ i s, ev.sets.toList[i]? = some s → i + 1 < ev.sets.size →
      s.permutationProductLastEval.isSome := by
    intro i s hs hi
    apply hpe.last i s ?_ hi
    rw [← Array.getElem?_toList]
    exact hs
  refine SafeE.bind (oneProof_safe hK hG hs hlast le te alg.permutationsCommon tri.l0 tri.lLast
    tri.lBlind tr.beta tr.gamma tr.theta tr.trashChallenge alg.x delta) fun row hrow => ?_
  apply SafeE.ok
  intro e he c hc
  simp only [Array.toList_append, List.mem_append] at he
  rcases he with he | he
  · exact hacc e he c hc
  · exact hrow e he c hc

end Midfall.Security.Code
