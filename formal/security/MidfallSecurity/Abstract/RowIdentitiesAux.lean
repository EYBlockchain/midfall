import MidfallSecurity.Abstract.Run
import Midfall.Proofs.Domain
import Midfall.Proofs.Algebra.Stages.QuotientV.Lookup

/-!
# Rows M3 to M6 of T1, family by family (layer A)

* What this file is: the four family lemmas of `identities_eq` (`Abstract/RowIdentities.lean`).
  Each says: when the Reference's computation of one family of identities succeeds, the own
  formula of `Abstract/Formulas.lean` has the same values. Gates (`gates_ok`), permutation
  (`perm_ok`), LogUp (`lookup_ok`, with the non-zero denominators), trash (`trash_ok`); with them
  the chunking of the lookups (`chunks_ok`) and the cut of `partiallyEvaluateIdentities` into its
  steps (`pei_run`).
* What it is for: `identities_eq`, which assembles them.
* Where it sits: imports `Abstract/Run` (for `permSetsOf`, and through it the Reference and
  `Abstract/Formulas`) and `Proofs/Domain` (`powVartime_eq`); imported by
  `Abstract/RowIdentities`.
* Main declarations: `CbShape`, `evaluate_toOption` (an expression's value), `gateFold`,
  `pei_run`, `gates_ok`, `perm_ok`, `chunks_ok`, `lkStepA`, `logup_run`, `lookup_ok`,
  `lookups_ok`, `trash_ok`, `trashes_ok`.
* How to read it: every lemma goes from a Reference result `= .ok v` to a formula result
  `= some v'`. The Reference fails (`Except.error`) where the formula is `none`, except at a zero
  LogUp denominator, where only the Reference fails; that is why the direction is one way. Three
  pieces are copies, marked so: `gateFold` is the main package's `refGates`
  (`Proofs/Quotient/Gates.lean`), `pei_run` is layer B's `partiallyEvaluateIdentities_run`
  (`Piop/Vanishing/Quotient.lean`) with `gateFold` for `refGates`, and `perm_left_ok` is the main
  package's `perm_left` (`Proofs/Algebra/Stages/Quotient/PermRef.lean`). The last two are copied,
  while `lookup_ok` imports `Proofs/Algebra/Stages/QuotientV/Lookup` for `lookup_run`.
* What it does not do: say anything when the Reference fails; tie the arrays to the proof (the
  hypotheses of `identities_eq` do that).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract.RowIds

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ## `Except` against `Option` -/

/-- **A bind in `Except` succeeds exactly when both parts do.** Proof: by cases on the first
    part. -/
theorem bind_eq_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {v : β} :
    x >>= f = .ok v ↔ ∃ a, x = .ok a ∧ f a = .ok v := by
  -- The two constructors of `x`.
  cases x <;> simp [bind, Except.bind]

/-- `pure` in `Except` is `ok`, and `ok` is injective. Proof: by definition. -/
theorem pure_eq_ok {ε α : Type} {a b : α} : (pure a : Except ε α) = .ok b ↔ a = b := by
  -- `pure` is `Except.pure`, which is `ok`.
  simp [pure, Except.pure]

/-- **A successful `mapExceptArray.go`**: every element succeeded, and the result is the
    accumulator followed by the values. Proof: induction on the list. -/
theorem mapExceptArray_go_ok {α β : Type} {f : α → Except Fault β} :
    ∀ {l : List α} {acc ys : Array β}, mapExceptArray.go f l acc = .ok ys →
      ∃ zs, List.Forall₂ (fun a b => f a = .ok b) l zs ∧ ys = acc ++ zs.toArray
  | [], acc, ys, h => ⟨[], .nil, by simp [mapExceptArray.go] at h; simp [h]⟩
  | a :: l, acc, ys, h => by
    -- One step of the walk, then the rest by induction.
    unfold mapExceptArray.go at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
    obtain ⟨zs, hzs, rfl⟩ := mapExceptArray_go_ok h
    exact ⟨b :: zs, .cons hb hzs, by simp⟩

/-- **A successful `mapExceptArray`**: each element of the input gives the element of the output
    at the same place. Proof: `mapExceptArray_go_ok` from the empty accumulator. -/
theorem mapExceptArray_ok_forall₂ {α β : Type} {f : α → Except Fault β} {xs : Array α}
    {ys : Array β} (h : mapExceptArray f xs = .ok ys) :
    List.Forall₂ (fun a b => f a = .ok b) xs.toList ys.toList := by
  -- From the empty accumulator.
  obtain ⟨zs, hzs, rfl⟩ := mapExceptArray_go_ok h
  simpa using hzs

/-- An `Option` walk over a list whose every element has a value returns these values. Proof:
    induction on the relation. -/
theorem mapM_some_of_forall₂ {α β : Type} {g : α → Option β} :
    ∀ {l : List α} {ys : List β}, List.Forall₂ (fun a b => g a = some b) l ys →
      l.mapM g = some ys
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    -- The head, then the rest.
    simp [List.mapM_cons, h, mapM_some_of_forall₂ hs]

/-- **From an `Except` walk to an `Option` walk**: if each success of `F` is a value of `G`, a
    successful walk with `F` is a walk with `G` with the same values. Proof: induction on the
    list, `bind_eq_ok` at each step. -/
theorem mapM_ok_some {α β : Type} {F : α → Except Fault β} {G : α → Option β} :
    ∀ {l : List α} {ys : List β}, (∀ a ∈ l, ∀ v, F a = .ok v → G a = some v) →
      l.mapM F = .ok ys → l.mapM G = some ys
  | [], ys, _, h => by simpa [pure, Except.pure] using h.symm
  | a :: l, ys, hFG, h => by
    -- The head, then the rest.
    rw [List.mapM_cons] at h
    obtain ⟨b, hb, h⟩ := bind_eq_ok.1 h
    obtain ⟨bs, hbs, h⟩ := bind_eq_ok.1 h
    rw [pure_eq_ok] at h
    subst h
    rw [List.mapM_cons, hFG a (by simp) b hb,
      mapM_ok_some (fun a' ha' => hFG a' (by simp [ha'])) hbs]
    rfl

/-- **A walk that succeeds on every element** returns the images (the converse direction of
    `mapM_ok_some`, for one computed value per element). Proof: induction on the list. -/
theorem mapM_ok_map {α β : Type} {F : α → Except Fault β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, F x = .ok (g x)) → l.mapM F = .ok (l.map g)
  | [], _ => rfl
  | x :: l, h => by
    -- The head, then the rest.
    rw [List.mapM_cons, h x (by simp), mapM_ok_map fun z hz => h z (by simp [hz])]
    rfl

/-- **An `Option` walk of a mapped function**: its values are the images of the values of the
    walk of the inner function. Proof: induction on the list. -/
theorem mapM_map_some {α β γ : Type} {g : α → Option β} {k : β → γ} :
    ∀ {l : List α} {ys : List γ}, l.mapM (fun x => (g x).map k) = some ys →
      ∃ zs, l.mapM g = some zs ∧ ys = zs.map k
  | [], ys, h => ⟨[], rfl, by simpa using h.symm⟩
  | x :: l, ys, h => by
    -- The head, then the rest.
    rw [List.mapM_cons] at h
    cases hx : g x with
    | none => simp [hx] at h
    | some b =>
      cases hl : l.mapM (fun x => (g x).map k) with
      | none => simp [hx, hl] at h
      | some cs =>
        simp only [hx, hl, Option.map_some, Option.bind_eq_bind, Option.bind_some] at h
        obtain ⟨zs, hzs, rfl⟩ := mapM_map_some hl
        refine ⟨b :: zs, ?_, ?_⟩
        · simp [List.mapM_cons, hx, hzs]
        · simpa [pure] using h.symm

/-- **An `Option` walk in which every element has a value with a property** returns values that
    all have it. Proof: induction on the list. -/
theorem mapM_some_exists {α β : Type} {g : α → Option β} {P : β → Prop} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, g a = some b ∧ P b) →
      ∃ ys, l.mapM g = some ys ∧ ∀ b ∈ ys, P b
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    -- The head, then the rest.
    obtain ⟨b, hb, hP⟩ := h a (by simp)
    obtain ⟨ys, hys, hP'⟩ := mapM_some_exists (l := l) fun a' ha' => h a' (by simp [ha'])
    refine ⟨b :: ys, by simp [List.mapM_cons, hb, hys], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hP, hP'⟩

/-- **The fold that appends a list per element, against an `Option` walk.**
    * In words: if the Reference's fold `acc ↦ acc ++ (f b).map (w b)` succeeds, and every
      success of `f b` is a value of `G b`, then the walk of `G` succeeds and the fold's result
      is the accumulator followed by the walk's lists.
    * Hypotheses: `hG`, the values of `G`.
    * Does not say: anything when the fold fails.
    * Proof: induction on the list, the accumulator generalised; `bind_eq_ok` at each step. -/
theorem foldlM_append_some {α β γ : Type} (f : β → Except Fault (Array γ)) (w : β → γ → α)
    (G : β → Option (List α)) (hG : ∀ b es, f b = .ok es → G b = some (es.toList.map (w b))) :
    ∀ (l : List β) (acc res : Array α),
      l.foldlM (fun acc b => do let es ← f b; pure (acc ++ es.map (w b))) acc = .ok res →
      ∃ ys, l.mapM G = some ys ∧ res.toList = acc.toList ++ ys.flatten
  | [], acc, res, h => ⟨[], rfl, by simp [pure, Except.pure] at h; simp [h]⟩
  | b :: l, acc, res, h => by
    -- One step, then the rest by induction.
    rw [List.foldlM_cons] at h
    obtain ⟨acc', h1, h⟩ := bind_eq_ok.1 h
    obtain ⟨es, hes, h1⟩ := bind_eq_ok.1 h1
    rw [pure_eq_ok] at h1
    subst h1
    obtain ⟨ys, hys, hres⟩ := foldlM_append_some f w G hG l _ res h
    refine ⟨es.toList.map (w b) :: ys, by simp [List.mapM_cons, hG b es hes, hys], ?_⟩
    rw [hres]
    simp

/-- **Each element of a successful appending fold succeeded.** Proof: induction on the list. -/
theorem foldlM_append_each_ok {α β γ : Type} (f : β → Except Fault (Array γ)) (w : β → γ → α) :
    ∀ (l : List β) (acc res : Array α),
      l.foldlM (fun acc b => do let es ← f b; pure (acc ++ es.map (w b))) acc = .ok res →
      ∀ b ∈ l, ∃ es, f b = .ok es
  | [], _, _, _ => by simp
  | b :: l, acc, res, h => by
    -- One step, then the rest by induction.
    rw [List.foldlM_cons] at h
    obtain ⟨acc', h1, h⟩ := bind_eq_ok.1 h
    obtain ⟨es, hes, -⟩ := bind_eq_ok.1 h1
    intro b' hb'
    rcases List.mem_cons.1 hb' with rfl | hb'
    · exact ⟨es, hes⟩
    · exact foldlM_append_each_ok f w l acc' res h b' hb'

/-- A relation of `g a = some b` along two lists makes the second the images by `g`, read with a
    default. Proof: induction on the relation. -/
theorem forall₂_some_eq_map {α β : Type} {g : α → Option β} (d : β) :
    ∀ {l : List α} {ys : List β}, List.Forall₂ (fun a b => g a = some b) l ys →
      ys = l.map fun a => (g a).getD d
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hs => by
    -- The head, then the rest.
    simp [h, forall₂_some_eq_map d hs]

/-! ## The value of an expression -/

/-- **The shape of the verifier's evaluation closures**: as `Option`, each closure is the own
    evaluator's case (`Formulas.evalE`). The three closure records of the verifier (gates,
    LogUp, trash) differ only in the line a panic names, and all three have this shape. -/
structure CbShape (cb : Expression.Callbacks (Fr p) (Except Fault (Fr p)))
    (ae fe ie ch : Array (Fr p)) : Prop where
  /-- A constant is its value. -/
  constant : ∀ c, (cb.constant c).toOption = some c
  /-- A virtual selector has none. -/
  selector : ∀ s, (cb.selectorColumn s).toOption = none
  /-- A fixed query reads its index. -/
  fixed : ∀ q : FixedQuery, (cb.fixedColumn q).toOption = q.index.bind (fe[·]?)
  /-- An advice query reads its index. -/
  advice : ∀ q : AdviceQuery, (cb.adviceColumn q).toOption = q.index.bind (ae[·]?)
  /-- An instance query reads its index. -/
  inst : ∀ q : InstanceQuery, (cb.instanceColumn q).toOption = q.index.bind (ie[·]?)
  /-- A challenge reads its index. -/
  challenge : ∀ c : Challenge, (cb.challenge c).toOption = ch[c.index]?
  /-- Negation. -/
  negated : ∀ a, (cb.negated a).toOption = a.toOption.map (- ·)
  /-- Sum, left operand first. -/
  sum : ∀ a b, (cb.sum a b).toOption = (do
    let u ← a.toOption
    let v ← b.toOption
    pure (u + v))
  /-- Product, left operand first. -/
  product : ∀ a b, (cb.product a b).toOption = (do
    let u ← a.toOption
    let v ← b.toOption
    pure (u * v))
  /-- Scaling by a constant. -/
  scaled : ∀ a c, (cb.scaled a c).toOption = a.toOption.map (· * c)

/-- **An expression's value in the verifier is the own evaluator's.**
    * In words: for closures of the verifier's shape, `Expression.evaluate` succeeds exactly when
      `evalE` has a value, and then with that value.
    * Hypotheses: `h`, the shape.
    * Does not say: which panic is raised otherwise.
    * Proof: induction on the expression, one field of `CbShape` per case. -/
theorem evaluate_toOption {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {ae fe ie ch : Array (Fr p)} (h : CbShape cb ae fe ie ch) :
    ∀ e, (Expression.evaluate cb e).toOption = Formulas.evalE ae fe ie ch e
  | .constant c => h.constant c
  | .selector s => h.selector s
  | .fixed q => h.fixed q
  | .advice q => h.advice q
  | .instance q => h.inst q
  | .challenge c => h.challenge c
  | .negated a => by
    simp only [Expression.evaluate, Formulas.evalE, h.negated, evaluate_toOption h a]
  | .sum a b => by
    simp only [Expression.evaluate, Formulas.evalE, h.sum, evaluate_toOption h a,
      evaluate_toOption h b]
  | .product a b => by
    simp only [Expression.evaluate, Formulas.evalE, h.product, evaluate_toOption h a,
      evaluate_toOption h b]
  | .scaled a c => by
    simp only [Expression.evaluate, Formulas.evalE, h.scaled, evaluate_toOption h a]

/-- `ok` is a success. -/
@[simp] theorem toOption_ok {ε α : Type} (a : α) : (Except.ok a : Except ε α).toOption = some a :=
  rfl

/-- `error` is none. -/
@[simp] theorem toOption_error {ε α : Type} (e : ε) :
    (Except.error e : Except ε α).toOption = none := rfl

/-- A successful computation, read as `Option`. -/
theorem toOption_of_ok {ε α : Type} {x : Except ε α} {a : α} (h : x = .ok a) :
    x.toOption = some a := by
  -- Rewrite.
  rw [h]; rfl

/-- `queryEvalsAt` reads the index. Proof: by cases. -/
theorem queryEvalsAt_toOption (xs : Array (Fr p)) (o : Option ℕ) (s : String) :
    (queryEvalsAt xs o s).toOption = o.bind (xs[·]?) := by
  -- The index, then the entry.
  unfold queryEvalsAt
  cases o with
  | none => rfl
  | some i =>
    show _ = xs[i]?
    dsimp only
    cases xs[i]? <;> rfl

/-- The gate closures of the verifier have the shape. Proof: field by field, by cases. -/
theorem shape_verifier (ae fe ie ch : Array (Fr p)) :
    CbShape (Expression.verifierCallbacks ae fe ie ch) ae fe ie ch where
  -- Each field by cases on the operands.
  constant _ := rfl
  selector _ := rfl
  fixed q := queryEvalsAt_toOption _ _ _
  advice q := queryEvalsAt_toOption _ _ _
  inst q := queryEvalsAt_toOption _ _ _
  challenge c := by
    dsimp only [Expression.verifierCallbacks]
    cases ch[c.index]? <;> rfl
  negated a := by cases a <;> rfl
  sum a b := by cases a <;> cases b <;> rfl
  product a b := by cases a <;> cases b <;> rfl
  scaled a c := by cases a <;> rfl

/-- The LogUp closures have the shape. Proof: field by field, by cases. -/
theorem shape_logup (ae fe ie ch : Array (Fr p)) :
    CbShape (Logup.evalCallbacks ae fe ie ch) ae fe ie ch where
  -- Each field by cases on the operands.
  constant _ := rfl
  selector _ := rfl
  fixed q := by
    simp only [Logup.evalCallbacks, Logup.indexQuery, Logup.atIndex]
    cases q.index with
    | none => rfl
    | some i =>
      show _ = fe[i]?
      dsimp only [bind, Except.bind]
      cases fe[i]? <;> rfl
  advice q := by
    simp only [Logup.evalCallbacks, Logup.indexQuery, Logup.atIndex]
    cases q.index with
    | none => rfl
    | some i =>
      show _ = ae[i]?
      dsimp only [bind, Except.bind]
      cases ae[i]? <;> rfl
  inst q := by
    simp only [Logup.evalCallbacks, Logup.indexQuery, Logup.atIndex]
    cases q.index with
    | none => rfl
    | some i =>
      show _ = ie[i]?
      dsimp only [bind, Except.bind]
      cases ie[i]? <;> rfl
  challenge c := by
    simp only [Logup.evalCallbacks, Logup.atIndex]
    cases ch[c.index]? <;> rfl
  negated a := by cases a <;> rfl
  sum a b := by cases a <;> cases b <;> rfl
  product a b := by cases a <;> cases b <;> rfl
  scaled a c := by cases a <;> rfl

/-- The trash closures have the shape. Proof: field by field, by cases. -/
theorem shape_trash (ae fe ie ch : Array (Fr p)) :
    CbShape (Trash.evalCallbacks ae fe ie ch) ae fe ie ch where
  -- Each field by cases on the operands.
  constant _ := rfl
  selector _ := rfl
  fixed q := by
    simp only [Trash.evalCallbacks, Trash.indexQuery, Trash.atIndex]
    cases q.index with
    | none => rfl
    | some i =>
      show _ = fe[i]?
      dsimp only [bind, Except.bind]
      cases fe[i]? <;> rfl
  advice q := by
    simp only [Trash.evalCallbacks, Trash.indexQuery, Trash.atIndex]
    cases q.index with
    | none => rfl
    | some i =>
      show _ = ae[i]?
      dsimp only [bind, Except.bind]
      cases ae[i]? <;> rfl
  inst q := by
    simp only [Trash.evalCallbacks, Trash.indexQuery, Trash.atIndex]
    cases q.index with
    | none => rfl
    | some i =>
      show _ = ie[i]?
      dsimp only [bind, Except.bind]
      cases ie[i]? <;> rfl
  challenge c := by
    simp only [Trash.evalCallbacks, Trash.atIndex]
    cases ch[c.index]? <;> rfl
  negated a := by cases a <;> rfl
  sum a b := by cases a <;> cases b <;> rfl
  product a b := by cases a <;> cases b <;> rfl
  scaled a c := by cases a <;> rfl

/-- **A successful evaluation is the own evaluator's value.** Proof: `evaluate_toOption`. -/
theorem evalE_of_ok {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {ae fe ie ch : Array (Fr p)} (h : CbShape cb ae fe ie ch) {e : Expression (Fr p)} {v : Fr p}
    (he : Expression.evaluate cb e = .ok v) : Formulas.evalE ae fe ie ch e = some v := by
  -- Read the success as `Option`.
  rw [← evaluate_toOption h, he]; rfl

/-- **A successful walk of evaluations is the own evaluator's walk.** Proof: the walk, element
    by element (`mapExceptArray_ok_forall₂`, `evalE_of_ok`). -/
theorem mapM_evalE_of_ok {cb : Expression.Callbacks (Fr p) (Except Fault (Fr p))}
    {ae fe ie ch : Array (Fr p)} (h : CbShape cb ae fe ie ch) {es : Array (Expression (Fr p))}
    {vs : Array (Fr p)} (hv : mapExceptArray (fun e => Expression.evaluate cb e) es = .ok vs) :
    es.toList.mapM (Formulas.evalE ae fe ie ch) = some vs.toList :=
  -- Element by element.
  mapM_some_of_forall₂ ((mapExceptArray_ok_forall₂ hv).imp fun _ _ he => evalE_of_ok h he)

/-- `Option` walk of a mapped list. Proof: induction on the list. -/
theorem mapM_map_list {α β γ : Type} (f : α → β) (g : β → Option γ) :
    ∀ l : List α, (l.map f).mapM g = l.mapM (fun a => g (f a))
  | [] => rfl
  | a :: l => by
    -- The head, then the rest.
    simp [List.mapM_cons, mapM_map_list f g l]

/-- Flattening singletons is a map. Proof: induction on the list. -/
theorem flatten_map_singleton {α β : Type} (f : α → β) :
    ∀ l : List α, (l.map fun a => [f a]).flatten = l.map f
  | [] => rfl
  | a :: l => by
    -- The head, then the rest.
    simp [flatten_map_singleton f l]

/-! ## Horner's fold -/

/-- **The verifier's left fold `acc·θ + v` is the sum with descending powers**, in the form of
    `Formulas.compress`: from `a`, it is `a·θ^m + Σ_i θ^(m−1−i)·v_i`.
    Proof: induction on the list, the initial value generalised; the range of `m + 1` is `0`
    followed by the successors of the range of `m`. -/
theorem foldl_horner_eq (θ : Fr p) : ∀ (vs : List (Fr p)) (a : Fr p),
    vs.foldl (fun acc v => acc * θ + v) a =
      a * θ ^ vs.length +
        ((List.range vs.length).map fun i => θ ^ (vs.length - 1 - i) * vs.getD i 0).sum
  | [], a => by simp
  | v :: vs, a => by
    -- The head gets `θ^m`, the tail shifts by one.
    rw [List.foldl_cons, foldl_horner_eq θ vs, List.length_cons, List.range_succ_eq_map,
      List.map_cons, List.sum_cons, List.map_map]
    have e : ((List.range vs.length).map ((fun i => θ ^ (vs.length + 1 - 1 - i) *
        (v :: vs).getD i 0) ∘ Nat.succ)) =
        (List.range vs.length).map fun i => θ ^ (vs.length - 1 - i) * vs.getD i 0 := by
      refine List.map_congr_left fun i _ => ?_
      simp only [Function.comp, List.getD_cons_succ]
      congr 2
      omega
    rw [e]
    simp only [List.getD_cons_zero, Nat.add_sub_cancel, Nat.sub_zero]
    ring

/-- **`Formulas.compress` of values read**: when the walk of the own evaluator gives `vs`, the
    compression is the verifier's left fold of `vs`. Proof: `foldl_horner_eq` at `0`. -/
theorem compress_of_values (ae fe ie ch : Array (Fr p)) (θ : Fr p) (es : List (Expression (Fr p)))
    (vs : List (Fr p)) (h : es.mapM (Formulas.evalE ae fe ie ch) = some vs) :
    Formulas.compress ae fe ie ch θ es = some (vs.foldl (fun acc v => acc * θ + v) 0) := by
  -- Unfold, then Horner.
  unfold Formulas.compress
  rw [h, foldl_horner_eq]
  simp

/-- **The verifier's `Except` Horner fold**: when it succeeds, every element succeeded and the
    result is the pure fold of the values. Proof: induction on the list, the accumulator
    generalised. -/
theorem foldlM_horner_ok {α : Type} (r : Fr p) (g : α → Except Fault (Fr p)) :
    ∀ (l : List α) (a t : Fr p),
      (l.foldlM (init := a) fun acc e => do pure (acc * r + (← g e))) = .ok t →
      ∃ vs, List.Forall₂ (fun e v => g e = .ok v) l vs ∧
        t = vs.foldl (fun acc v => acc * r + v) a
  | [], a, t, h => ⟨[], .nil, by simpa [pure, Except.pure] using h.symm⟩
  | e :: l, a, t, h => by
    -- One step, then the rest by induction.
    rw [List.foldlM_cons] at h
    obtain ⟨a', h1, h⟩ := bind_eq_ok.1 h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok.1 h1
    rw [pure_eq_ok] at h1
    subst h1
    obtain ⟨vs, hvs, rfl⟩ := foldlM_horner_ok r g l _ t h
    exact ⟨v :: vs, .cons hv hvs, rfl⟩

/-! ## The cut of `partiallyEvaluateIdentities` into its steps -/

/-- The tag the verifier attaches to a gate's terms (`Verifier.lean:361-363`): the index of the
    first simple queried selector, word for word. -/
def selIdxOf (g : Gate (Fr p)) : Option ℕ :=
  match (g.queriedSelectors.toList.filter (fun s => s.isSimple)).map (fun s => s.index) with
  | x :: _ => some x
  | [] => none

/-- **The gates' part of `partiallyEvaluateIdentities`** (there `gateTerms`): for each polynomial
    of each gate, the gate's tag `selIdxOf` and the polynomial's value. The main package's
    `refGates` (`Proofs/Quotient/Gates.lean`), copied, with the tag named. -/
def gateFold (cb : Expression.Callbacks (Fr p) (Except Fault (Fr p)))
    (gates : Array (Gate (Fr p))) : Except Fault (Array (Option Nat × Fr p)) :=
  gates.toList.foldlM (init := #[]) fun acc g => do
    let es ← mapExceptArray (fun poly => Expression.evaluate cb poly) g.polynomials
    pure (acc ++ (es.map fun e => (selIdxOf g, e)))

/-- **`partiallyEvaluateIdentities` for one proof, step after step.**
    * In words: with the Lagrange triple `tri`, the Reference's function on one proof is the
      sequence gates, permutation, cutting of the lookups, lookups, trash, and the four lists in
      order.
    * Hypotheses: `ht`, the triple.
    * Does not say: that any step succeeds.
    * Proof: layer B's `partiallyEvaluateIdentities_run` (`Piop/Vanishing/Quotient.lean`), copied
      with `gateFold` for `refGates` and any `pc`: unfold; the zip of five one-element arrays has
      one element; `rfl`. -/
theorem pei_run {G₁ : Type} (delta : Fr p) (vk : VerifyingKey (Fr p) G₁) (fe ae ie ch : Array (Fr p))
    (sets : Array (Permutation.SetEvaluated (Fr p))) (lks : Array (Logup.Evals (Fr p)))
    (te : Array (Trash.Eval (Fr p))) (pc : Permutation.CommonEvaluated (Fr p))
    (x xn β γ θ r : Fr p) (tri : LagrangeTriple (Fr p)) (ht : lagrangeTriple vk x xn = .ok tri) :
    partiallyEvaluateIdentities delta vk fe #[ie] #[ae] #[sets] #[lks] #[te] pc x xn β γ θ r
        ch = (do
      let gs ← gateFold (Expression.verifierCallbacks ae fe ie ch) vk.cs.gates
      let ps ← Permutation.expressions vk.cs vk.csDegree sets pc ae fe ie tri.l0 tri.lLast
        tri.lBlind β γ x delta
      let Cs ← mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups
      let ls ← (lks.toList.zip Cs.toList).foldlM (init := #[]) fun acc pair => do
        let es ← Logup.expressions pair.1 tri.l0 tri.lLast tri.lBlind θ β pair.2 ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))
      let ts ← (te.toList.zip vk.cs.trashcans.toList).foldlM (init := #[]) fun acc pair => do
        let es ← Trash.expressions pair.1 pair.2 r ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))
      pure (#[] ++ (gs ++ (ps.map fun e => (none, e)) ++ ls ++ ts))) := by
  -- As layer B's `partiallyEvaluateIdentities_run`.
  unfold partiallyEvaluateIdentities
  rw [ht]
  simp only [List.zip_cons_cons, List.zip_nil_right, List.foldlM_cons, List.foldlM_nil, bind_assoc,
    pure_bind]
  rfl

/-! ## M3: the gates -/

/-- **The verifier's tag of a gate is `Formulas.gateTag`**: the head of the list of the indices of
    its simple queried selectors. Proof: by cases on the list. -/
theorem selIdx_eq_gateTag (g : Gate (Fr p)) : selIdxOf g = Formulas.gateTag g := by
  -- The two shapes of the filtered list.
  unfold selIdxOf Formulas.gateTag
  cases g.queriedSelectors.toList.filter (fun s => s.isSimple) <;> rfl

/-- **M3. The verifier's gate terms are the own gate values.**
    * In words: if the Reference's walk over the gates succeeds with `gs`, the own formula
      `gateValues` gives the same list: each polynomial's value (`evaluate_toOption`) with the
      gate's tag (`selIdx_eq_gateTag`), gates in order, polynomials in order.
    * Hypotheses: `h`, the walk succeeds.
    * Does not say: anything when it fails.
    * Proof: `foldlM_append_some` with the walk of `evalE` per gate. -/
theorem gates_ok (cs : ConstraintSystem (Fr p)) (ae fe ie ch : Array (Fr p))
    (gs : Array (Option ℕ × Fr p))
    (h : gateFold (Expression.verifierCallbacks ae fe ie ch) cs.gates = .ok gs) :
    Formulas.gateValues cs ae fe ie ch = some gs.toList := by
  -- The fold against the own walk, one gate at a time.
  obtain ⟨ys, hys, hres⟩ := foldlM_append_some
    (fun g : Gate (Fr p) => mapExceptArray
      (fun poly => Expression.evaluate (Expression.verifierCallbacks ae fe ie ch) poly)
      g.polynomials)
    (fun g e => (selIdxOf g, e))
    (fun g => (g.polys.toList.mapM (Formulas.evalE ae fe ie ch)).map fun es =>
      es.map (Formulas.gateTag g, ·))
    (fun g es hes => by
      have hm := mapM_evalE_of_ok (shape_verifier ae fe ie ch) hes
      simp only [Gate.polynomials] at hm
      rw [hm, selIdx_eq_gateTag]
      rfl)
    cs.gates.toList #[] gs h
  unfold Formulas.gateValues
  rw [hys, hres]
  simp

/-! ## The chunking of the lookups -/

/-- **The verifier's chunking of the lookups is the own one**: a successful `mapExceptArray` of
    `chunkByDegree` is the `Option` walk of the same function. Proof: element by element. -/
theorem chunks_ok (lookups : Array (LogupBatchedArgument (Fr p))) (deg : ℕ)
    (Cs : Array (LogupChunkedArgument (Fr p)))
    (h : mapExceptArray (fun l => l.chunkByDegree deg) lookups = .ok Cs) :
    lookups.toList.mapM (fun l => (l.chunkByDegree deg).toOption) = some Cs.toList :=
  -- Element by element.
  mapM_some_of_forall₂ ((mapExceptArray_ok_forall₂ h).imp fun _ _ hb => toOption_of_ok hb)

/-! ## M6: trash -/

/-- **M6. One trash argument: the verifier's value is the own one.**
    * In words: if `Trash.expressions` succeeds, it returns one value, `Formulas.trashValues`.
    * Hypotheses: `h`.
    * Does not say: anything when it fails.
    * Proof: the Horner fold (`foldlM_horner_ok`, `compress_of_values`) and the selector
      (`evalE_of_ok`). -/
theorem trash_ok (ae fe ie ch : Array (Fr p)) (r : Fr p) (arg : TrashArgument (Fr p))
    (t : Trash.Eval (Fr p)) (es : Array (Fr p))
    (h : Trash.expressions t arg r ae fe ie ch = .ok es) :
    ∃ v, Formulas.trashValues ae fe ie ch r arg t.trashEval = some v ∧ es = #[v] := by
  -- The compressed constraints, then the selector, then the value.
  unfold Trash.expressions at h
  obtain ⟨comp, hcomp, h⟩ := bind_eq_ok.1 h
  obtain ⟨q, hq, h⟩ := bind_eq_ok.1 h
  rw [pure_eq_ok] at h
  obtain ⟨vs, hvs, rfl⟩ := foldlM_horner_ok r _ _ 0 comp hcomp
  refine ⟨_, ?_, h.symm⟩
  unfold Formulas.trashValues
  rw [compress_of_values ae fe ie ch r _ vs (mapM_some_of_forall₂
    (hvs.imp fun _ _ he => evalE_of_ok (shape_trash ae fe ie ch) he)),
    evalE_of_ok (shape_trash ae fe ie ch) hq]
  rfl

/-- **M6. All trash arguments.**
    * In words: if the Reference's trash fold over the values `tes` (as `Trash.Eval`) and the
      arguments succeeds with `ts`, the own walk of `trashValues` succeeds with the same values,
      untagged.
    * Hypotheses: `h`.
    * Does not say: anything when it fails.
    * Proof: `foldlM_append_some` with `trash_ok`, then the walk over the mapped zip
      (`mapM_map_list`, `mapM_map_some`). -/
theorem trashes_ok (ae fe ie ch : Array (Fr p)) (r : Fr p) (tes : List (Fr p))
    (args : List (TrashArgument (Fr p))) (ts : Array (Option ℕ × Fr p))
    (h : ((tes.map fun t => (⟨t⟩ : Trash.Eval (Fr p))).zip args).foldlM (init := #[])
      (fun acc pair => do
        let es ← Trash.expressions pair.1 pair.2 r ae fe ie ch
        pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ts) :
    ∃ tr, (tes.zip args).mapM (fun x => Formulas.trashValues ae fe ie ch r x.2 x.1) = some tr ∧
      ts.toList = tr.map ((none : Option ℕ), ·) := by
  -- The fold, then the walk over the zip.
  obtain ⟨ys, hys, hres⟩ := foldlM_append_some
    (fun pair : Trash.Eval (Fr p) × TrashArgument (Fr p) =>
      Trash.expressions pair.1 pair.2 r ae fe ie ch)
    (fun _ e => ((none : Option ℕ), e))
    (fun pair => (Formulas.trashValues ae fe ie ch r pair.2 pair.1.trashEval).map fun v =>
      [((none : Option ℕ), v)])
    (fun pair es hes => by
      obtain ⟨v, hv, rfl⟩ := trash_ok ae fe ie ch r pair.2 pair.1 es hes
      rw [hv]
      rfl)
    _ #[] ts h
  rw [List.zip_map_left, mapM_map_list] at hys
  obtain ⟨zs, hzs, rfl⟩ := mapM_map_some hys
  refine ⟨zs, hzs, ?_⟩
  rw [hres, flatten_map_singleton]
  rfl

/-- Both loops of the permutation read the same column values; only the panic line differs. -/
theorem columnEval_right {cs : ConstraintSystem (Fr p)} {c : Column}
    {a f i : Array (Fr p)} {v : Fr p} (h : Permutation.columnEval cs c a f i = .ok v) :
    Permutation.columnEval cs c a f i (right := true) = .ok v := by
  have at_ok : ∀ {xs : Array (Fr p)} {k : ℕ} {s t : String},
      Permutation.atIndex xs k s = .ok v → Permutation.atIndex xs k t = .ok v := by
    intro xs k s t h
    unfold Permutation.atIndex at h ⊢
    cases e : xs[k]? with
    | none => rw [e] at h; cases h
    | some x => rw [e] at h; exact h
  have hd : ∀ {A B : Type} (x : A) (f : A → Except Fault B), (Except.ok x >>= f) = f x :=
    fun _ _ => rfl
  obtain ⟨m, t⟩ := c
  unfold Permutation.columnEval at h ⊢
  cases e : cs.getAnyQueryIndex ⟨m, t⟩ .cur with
  | error x => rw [e] at h; cases h
  | ok k =>
    rw [e, hd] at h
    rw [hd]
    cases t <;> exact at_ok h

/-- The left loop over columns is a product. -/
theorem perm_left {f : Column → Except Fault (Fr p)} {ev : Column → Fr p} (b g : Fr p) :
    ∀ (l : List (Column × Fr p)), (∀ x ∈ l, f x.1 = .ok (ev x.1)) → ∀ s : Fr p,
      (forIn l s fun x s => do
        let e ← f x.1
        pure (ForInStep.yield (s * (e + b * x.2 + g)))) =
      Except.ok (ε := Fault) (s * (l.map fun x => ev x.1 + b * x.2 + g).prod)
  | [], _, s => by simp; rfl
  | x :: l, h, s => by
    rw [List.forIn_cons, h x (by simp)]
    refine (perm_left b g l (fun z hz => h z (by simp [hz])) _).trans ?_
    rw [List.map_cons, List.prod_cons, mul_assoc]

/-- The right loop over columns is a product with the delta ladder. -/
theorem perm_right {f : Column → Except Fault (Fr p)} {ev : Column → Fr p} (g t : Fr p) :
    ∀ (l : List Column), (∀ x ∈ l, f x = .ok (ev x)) → ∀ (s d : Fr p),
      (forIn l (s, d) fun x s => do
        let e ← f x
        pure (ForInStep.yield (s.1 * (e + s.2 + g), s.2 * t))) =
      Except.ok (ε := Fault) (s * (l.zipIdx.map fun x => ev x.1 + d * t ^ x.2 + g).prod,
        d * t ^ l.length)
  | [], _, s, d => by simp; rfl
  | x :: l, h, s, d => by
    rw [List.forIn_cons, h x (by simp)]
    refine (perm_right g t l (fun z hz => h z (by simp [hz])) _ _).trans ?_
    rw [List.zipIdx_cons', List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id, List.length_cons, pow_succ',
      pow_zero, mul_one, mul_assoc]

/-- A successful column evaluation is the own `columnValue`. -/
theorem columnValue_eq_of_columnEval {cs : ConstraintSystem (Fr p)} {c : Column}
    {ae fe ie : Array (Fr p)} {v : Fr p}
    (h : Permutation.columnEval cs c ae fe ie = .ok v) :
    Formulas.columnValue cs ae fe ie c = some v := by
  unfold Permutation.columnEval at h
  unfold Formulas.columnValue
  cases hq : cs.getAnyQueryIndex c Rotation.cur with
  | error f =>
    rw [hq] at h
    simp [bind, Except.bind] at h
  | ok idx =>
    rw [hq] at h
    dsimp only [bind, Except.bind] at h
    cases ht : c.columnType with
    | advice a =>
      simp only [ht] at h ⊢
      unfold Permutation.atIndex at h
      cases he : ae[idx]? <;> simp_all
    | fixed =>
      simp only [ht] at h ⊢
      unfold Permutation.atIndex at h
      cases he : fe[idx]? <;> simp_all
    | «instance» =>
      simp only [ht] at h ⊢
      unfold Permutation.atIndex at h
      cases he : ie[idx]? <;> simp_all

/-- An `Option` walk of a function with known values is the map. -/
theorem mapM_some_map {α β : Type} {g : α → Option β} {f : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, g x = some (f x)) → l.mapM g = some (l.map f)
  | [], _ => rfl
  | x :: l, h => by
    rw [List.mapM_cons, h x (by simp)]
    change (Option.bind (List.mapM g l) fun rest => some (f x :: rest)) =
      some (f x :: List.map f l)
    rw [mapM_some_map fun y hy => h y (List.mem_cons_of_mem x hy)]
    rfl


/-- The last element of `List.range (n + 1)` is `n`. -/
theorem getLast?_range_succ (n : ℕ) : (List.range (n + 1)).getLast? = some n := by
  rw [List.getLast?_eq_getElem?]
  simp



/-- A successful `mapM` in `Except` succeeds on each element. -/
theorem mapM_except_each_ok {α β : Type} {F : α → Except Fault β} :
    ∀ {l : List α} {vs : List β}, l.mapM F = .ok vs → ∀ a ∈ l, ∃ b, F a = .ok b
  | [], vs, h, a, ha => by simp at ha
  | x :: l, vs, h, a, ha => by
    rw [List.mapM_cons] at h
    rw [bind_eq_ok] at h
    obtain ⟨b, hb, hrest⟩ := h
    rw [bind_eq_ok] at hrest
    obtain ⟨bs, hbs, hpure⟩ := hrest
    rw [pure_eq_ok] at hpure
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨b, hb⟩
    · exact mapM_except_each_ok hbs a ha'

/-- A successful `forIn` whose step evaluates a function succeeds on every element. -/
theorem forIn_map_step_ok {α β γ : Type} (f : α → Except Fault β)
    (g : β → α → γ → γ) :
    ∀ (l : List α) (init : γ) (res : γ),
      forIn l init (fun a st => do let e ← f a; pure (ForInStep.yield (g e a st))) = .ok res →
      ∀ a ∈ l, ∃ v, f a = .ok v
  | [], _, _, _, a, ha => by simp at ha
  | x :: l, init, res, h, a, ha => by
    rw [List.forIn_cons] at h
    rw [bind_eq_ok] at h
    obtain ⟨y, hy, hrest⟩ := h
    rw [bind_eq_ok] at hy
    obtain ⟨e, he, hpure⟩ := hy
    rw [pure_eq_ok] at hpure
    rw [← hpure] at hrest
    simp only at hrest
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact ⟨e, he⟩
    · exact forIn_map_step_ok f g l (g e x init) res hrest a ha'

/-- A successful right `columnEval` is also a successful left one. -/
theorem columnEval_left_of_right {cs : ConstraintSystem (Fr p)} {c : Column}
    {ae fe ie : Array (Fr p)} {v : Fr p}
    (h : Permutation.columnEval cs c ae fe ie (right := true) = .ok v) :
    Permutation.columnEval cs c ae fe ie = .ok v := by
  have at_ok : ∀ {xs : Array (Fr p)} {k : ℕ} {s t : String},
      Permutation.atIndex xs k s = .ok v → Permutation.atIndex xs k t = .ok v := by
    intro xs k s t h
    unfold Permutation.atIndex at h ⊢
    cases e : xs[k]? with
    | none => rw [e] at h; cases h
    | some x => rw [e] at h; exact h
  have hd : ∀ {A B : Type} (x : A) (f : A → Except Fault B), (Except.ok x >>= f) = f x :=
    fun _ _ => rfl
  obtain ⟨m, t⟩ := c
  unfold Permutation.columnEval at h ⊢
  cases e : cs.getAnyQueryIndex ⟨m, t⟩ .cur with
  | error x => rw [e] at h; cases h
  | ok k =>
    rw [e, hd] at h
    rw [hd]
    cases t <;> exact at_ok h

/-- **A successful `Permutation.expressions` evaluates every column it reads.** -/
theorem perm_expressions_columns (cs : ConstraintSystem (Fr p)) (deg : ℕ)
    (sets : Array (Permutation.SetEvaluated (Fr p)))
    (pc : Permutation.CommonEvaluated (Fr p))
    (ae fe ie : Array (Fr p))
    (l0 lLast lBlind beta gamma x delta : Fr p) (ps : Array (Fr p))
    (hdeg : 0 < deg - 2)
    (h : Permutation.expressions cs deg sets pc ae fe ie l0 lLast lBlind beta gamma x delta
      = .ok ps) :
    ∀ c ∈ List.range (min sets.size (min (Permutation.numChunksOf cs.permutation.columns.size (deg - 2))
        (Permutation.numChunksOf pc.permutationEvals.size (deg - 2)))),
      ∀ col ∈ Permutation.chunkOf cs.permutation.columns c (deg - 2),
        ∃ v, Permutation.columnEval cs col ae fe ie = .ok v := by
  unfold Permutation.expressions at h
  dsimp only at h
  rw [if_pos (by omega : deg - 2 > 0)] at h
  rw [bind_eq_ok] at h
  obtain ⟨mid, hmid, h⟩ := h
  beta_reduce at h
  rw [bind_eq_ok] at h
  obtain ⟨prods, hprods, _⟩ := h
  intro c hc
  have hc' := List.mem_range.mp hc
  obtain ⟨body, hbody⟩ := mapM_except_each_ok hprods c hc
  intro col hcol
  rw [bind_eq_ok] at hbody
  obtain ⟨set, hset, hbody⟩ := hbody
  rw [bind_eq_ok] at hbody
  obtain ⟨s1, hleft, hbody⟩ := hbody
  beta_reduce at hbody
  rw [bind_eq_ok] at hbody
  obtain ⟨s2, hright, hbody⟩ := hbody
  have hright_ok := forIn_map_step_ok
    (f := fun col : Column => Permutation.columnEval cs col ae fe ie (right := true))
    (g := fun e col st => (st.1 * (e + st.2 + gamma), st.2 * delta))
    (Permutation.chunkOf cs.permutation.columns c (deg - 2)) _ s2 hright col hcol
  obtain ⟨v, hv⟩ := hright_ok
  exact ⟨v, columnEval_left_of_right hv⟩


/-- The permutation identities of the Reference coincide with the own formula when the columns
    all evaluate. -/
theorem perm_ok (cs : ConstraintSystem (Fr p)) (deg k : ℕ)
    (pe sig : List (Fr p)) (ae fe ie : Array (Fr p))
    (tri : LagrangeTriple (Fr p)) (β γ x δ : Fr p)
    (sets : Array (Permutation.SetEvaluated (Fr p)))
    (pc : Permutation.CommonEvaluated (Fr p))
    (ps : Array (Fr p))
    (hdeg : 0 < deg - 2)
    (hpe : sets.toList = permSetsOf pe k)
    (hpc : pc.permutationEvals.toList = sig)
    (h : Permutation.expressions cs deg sets pc ae fe ie tri.l0 tri.lLast tri.lBlind
      β γ x δ = .ok ps) :
    Formulas.permValues cs deg k pe sig ae fe ie tri β γ x δ = some ps.toList := by
  let L := deg - 2
  have hLpos : 0 < L := by simpa [L] using hdeg
  let cols := cs.permutation.columns.toList
  let ev : Column → Fr p := fun c => (Formulas.columnValue cs ae fe ie c).getD 0
  let z (i : ℕ) : Fr p := pe.getD (3 * i) 0
  let zω (i : ℕ) : Fr p := pe.getD (3 * i + 1) 0
  let zl (i : ℕ) : Fr p := pe.getD (3 * i + 2) 0
  let firstF : List (Fr p) := if k = 0 then [] else [tri.l0 * (1 - z 0)]
  let lastF : List (Fr p) :=
    if k = 0 then [] else [(z (k - 1) ^ 2 - z (k - 1)) * tri.lLast]
  let middleF : List (Fr p) :=
    (List.range (k - 1)).map fun i => (z (i + 1) - zl i) * tri.l0
  let productsF : ℕ → Fr p := fun c =>
    let cc := (cols.drop (c * L)).take L
    let sc := (sig.drop (c * L)).take L
    let vs := cc.map ev
    ((zω c * ((vs.zip sc).map fun y => y.1 + β * y.2 + γ).prod) -
      (z c * ((List.range vs.length).map fun i =>
        vs.getD i 0 + β * x * δ ^ (c * L + i) + γ).prod)) *
      (1 - (tri.lLast + tri.lBlind))
  let nc := min k (min (Formulas.permValues.numChunks cols.length L)
    (Formulas.permValues.numChunks sig.length L))
  have hformula : Formulas.permValues cs deg k pe sig ae fe ie tri β γ x δ =
      some (firstF ++ lastF ++ middleF ++ (List.range nc).map productsF) := by
    let body : ℕ → Option (Fr p) := fun c =>
      (List.mapM (Formulas.columnValue cs ae fe ie) ((cols.drop (c * L)).take L)).bind
        fun vs =>
        let left := zω c * ((vs.zip ((sig.drop (c * L)).take L)).map
          fun y => y.1 + β * y.2 + γ).prod
        let right := z c * ((List.range vs.length).map fun i =>
          vs.getD i 0 + β * x * δ ^ (c * L + i) + γ).prod
        pure ((left - right) * (1 - (tri.lLast + tri.lBlind)))
    have hne : ¬ (deg - 2 = 0) := by omega
    unfold Formulas.permValues
    simp only [hne, ite_false, Option.bind_eq_bind]
    change (List.mapM body (List.range nc)).bind
      (fun products => some (firstF ++ lastF ++ middleF ++ products)) =
      some (firstF ++ lastF ++ middleF ++ (List.range nc).map productsF)
    have hbody : ∀ c ∈ List.range nc, body c = some (productsF c) := by
      intro c hc
      dsimp only [body, productsF]
      have hs_size : sets.size = k := by
        have := congrArg List.length hpe
        simpa [permSetsOf] using this
      have hpc_len : pc.permutationEvals.size = sig.length := by
        rw [← hpc]; simp
      have hchunks := perm_expressions_columns cs deg sets pc ae fe ie
        tri.l0 tri.lLast tri.lBlind β γ x δ ps hdeg h
      have hcc_ok : ∀ col ∈ (cols.drop (c * L)).take L,
          ∃ v, Permutation.columnEval cs col ae fe ie = .ok v := by
        intro col hcol
        refine hchunks c ?_ col ?_
        · simpa [nc, L, hs_size, hpc_len, Formulas.permValues.numChunks,
            Permutation.numChunksOf, divCeil, cols] using hc
        · simpa [L, Permutation.chunkOf] using hcol
      have hmap : List.mapM (Formulas.columnValue cs ae fe ie) ((cols.drop (c * L)).take L) =
          some (((cols.drop (c * L)).take L).map ev) := by
        apply mapM_some_map
        intro col hcol
        obtain ⟨v, hv⟩ := hcc_ok col hcol
        have hcv := columnValue_eq_of_columnEval hv
        have hev : ev col = v := by simp [ev, hcv]
        rw [hev]; exact hcv
      rw [hmap]
      simp only [Option.bind_some]
      rfl
    rw [mapM_some_map (l := List.range nc) (g := body) (f := productsF) hbody]
    simp only [Option.bind_some]
  have hsets_eq : sets = (permSetsOf pe k).toArray := by
    apply Array.toList_inj.mp
    simpa using hpe
  let zs := permSetsOf pe k
  let setsA := zs.toArray
  have hsetsA_def : setsA = (permSetsOf pe k).toArray := rfl
  rw [show sets = setsA by simpa [setsA, zs] using hsets_eq] at h
  have hmid_list : ((zs.drop 1).zip zs).map
      (fun x => (x.1.permutationProductEval - x.2.permutationProductLastEval.getD 0) *
        tri.l0) = middleF := by
    apply List.ext_getElem
    · simp [zs, permSetsOf, middleF, List.length_zip]
    · intro i h1 h2
      have hmin : i < min (zs.drop 1).length zs.length := by
        simpa [List.length_zip] using h1
      have hi1 : i < (zs.drop 1).length := lt_of_lt_of_le hmin (min_le_left _ _)
      have hi2 : i < zs.length := lt_of_lt_of_le hmin (min_le_right _ _)
      have hzs_len : zs.length = k := by simp [zs, permSetsOf]
      have hdrop_len : (zs.drop 1).length = k - 1 := by simp [zs, permSetsOf]
      have hlt : i + 1 < k := by
        rw [hzs_len] at hi2
        rw [hdrop_len] at hi1
        omega
      have hmid_i : i < k - 1 := by
        rwa [hdrop_len] at hi1
      simp only [List.getElem_map, List.getElem_zip, List.getElem_drop, List.getElem_range]
      simp only [zs, permSetsOf, List.getElem_map, List.getElem_range]
      have hlast_some : (if i + 1 < k then
          some (pe.getD (3 * i + 2) 0) else none : Option (Fr p)).getD 0 =
          pe.getD (3 * i + 2) 0 := by simp [hlt]
      rw [hlast_some]
      simp only [middleF, List.getElem_map, List.getElem_range]
      have hthree : 3 * (1 + i) = 3 * (i + 1) := by omega
      rw [hthree]
  have hfirst : (match setsA[0]? with
      | some s => [tri.l0 * (1 - s.permutationProductEval)]
      | none => []) = firstF := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [setsA, zs, permSetsOf, firstF]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp [setsA, zs, permSetsOf, List.range_succ_eq_map, firstF, z]
  have hlast : (match setsA.toList.reverse.head? with
      | some s => [((s.permutationProductEval * s.permutationProductEval) -
          s.permutationProductEval) * tri.lLast]
      | none => []) = lastF := by
    by_cases hk0 : k = 0
    · subst hk0
      simp [setsA, zs, permSetsOf, lastF]
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hsetsA_tolist : setsA.toList = zs := by simp [setsA]
      have hgetlast : zs.reverse.head? = zs.getLast? := by
        simp [List.head?_reverse]
      have hzs_toList : zs = (List.range (k' + 1)).map (fun i =>
          ({ permutationProductEval := pe.getD (3 * i) 0
             permutationProductNextEval := pe.getD (3 * i + 1) 0
             permutationProductLastEval := if i + 1 < k' + 1 then
               some (pe.getD (3 * i + 2) 0) else none } :
            Permutation.SetEvaluated (Fr p))) := by
        simp [zs, permSetsOf]
      rw [hsetsA_tolist, hgetlast, hzs_toList, List.getLast?_map, getLast?_range_succ]
      simp only [lastF, show ¬ (k' + 1 = 0) by omega, ite_false, z]
      simp only [Nat.add_sub_cancel, Option.map_some]
      congr 1
      ring_nf
  let nRef := min setsA.size (min (Permutation.numChunksOf cs.permutation.columns.size L)
    (Permutation.numChunksOf pc.permutationEvals.size L))
  have hsetsA_size : setsA.size = k := by simp [setsA, zs, permSetsOf]
  have hpc_size : pc.permutationEvals.size = sig.length := by
    rw [← hpc]; simp
  have hn : nRef = nc := by
    simp [nRef, nc, hsetsA_size, hpc_size, Formulas.permValues.numChunks,
      Permutation.numChunksOf, divCeil, cols, L]
  have hchunk : ∀ c ∈ List.range nRef,
      (do
        let set ← Permutation.atIndex setsA c "proofs/src/plonk/permutation.rs:240"
        let cols := Permutation.chunkOf cs.permutation.columns c L
        let permEvals := Permutation.chunkOf pc.permutationEvals c L
        let mut left := set.permutationProductNextEval
        for (col, permEval) in List.zip cols permEvals do
          let eval ← Permutation.columnEval cs col ae fe ie
          left := left * (eval + β * permEval + γ)
        let mut right := set.permutationProductEval
        let mut currentDelta := β * x * powVartime δ (c * L)
        for col in cols do
          let eval ← Permutation.columnEval cs col ae fe ie (right := true)
          right := right * (eval + currentDelta + γ)
          currentDelta := currentDelta * δ
        return (left - right) * (1 - (tri.lLast + tri.lBlind))) =
      .ok (productsF c) := by
    intro c hc
    have hc_lt : c < nRef := List.mem_range.mp hc
    have hc_sets : c < setsA.size := lt_of_lt_of_le hc_lt (min_le_left _ _)
    have hc_k : c < k := by simpa [hsetsA_size] using hc_sets
    have hset_at : setsA[c] =
        ({ permutationProductEval := z c
           permutationProductNextEval := zω c
           permutationProductLastEval := if c + 1 < k then some (zl c) else none } :
          Permutation.SetEvaluated (Fr p)) := by
      simp [setsA, zs, permSetsOf, z, zω, zl, hc_k]
    have hcc : Permutation.chunkOf cs.permutation.columns c L =
        (cols.drop (c * L)).take L := rfl
    have hsc : Permutation.chunkOf pc.permutationEvals c L =
        (sig.drop (c * L)).take L := by
      unfold Permutation.chunkOf
      rw [hpc]
    let cc := (cols.drop (c * L)).take L
    let sc := (sig.drop (c * L)).take L
    have hcc_ok : ∀ col ∈ cc, ∃ v, Permutation.columnEval cs col ae fe ie = .ok v := by
      have hchunks := perm_expressions_columns cs deg setsA pc ae fe ie
        tri.l0 tri.lLast tri.lBlind β γ x δ ps hdeg h
      intro col hcol
      exact hchunks c (by simpa [nRef, L] using hc) col (by simpa [cc, L, Permutation.chunkOf] using hcol)
    have hcol_ev : ∀ col ∈ cc, Permutation.columnEval cs col ae fe ie = .ok (ev col) := by
      intro col hcol
      obtain ⟨v, hv⟩ := hcc_ok col hcol
      have hcv := columnValue_eq_of_columnEval hv
      have hev : ev col = v := by simp [ev, hcv]
      rw [hev]; exact hv
    have hcol_v : ∀ col ∈ cc, Formulas.columnValue cs ae fe ie col = some (ev col) := by
      intro col hcol
      obtain ⟨v, hv⟩ := hcc_ok col hcol
      have hcv := columnValue_eq_of_columnEval hv
      have hev : ev col = v := by simp [ev, hcv]
      rw [hev]; exact hcv
    have hcc_map : List.mapM (Formulas.columnValue cs ae fe ie) cc = some (cc.map ev) := by
      apply mapM_some_map
      intro col hcol
      exact hcol_v col hcol
    -- rewrite the chunk body
    rw [show Permutation.atIndex setsA c "proofs/src/plonk/permutation.rs:240" =
        .ok (setsA[c]) by simp [Permutation.atIndex, Array.getElem?_eq_getElem hc_sets]]
    rw [hset_at, hcc, hsc]
    -- loops
    have hL : (forIn (cc.zip sc) (zω c) fun (x : Column × Fr p) (s : Fr p) => do
        let e ← Permutation.columnEval cs x.1 ae fe ie
        pure (ForInStep.yield (s * (e + β * x.2 + γ)))) =
        .ok (zω c * ((cc.zip sc).map fun (x : Column × Fr p) =>
          ev x.1 + β * x.2 + γ).prod) := by
      apply perm_left (f := fun col => Permutation.columnEval cs col ae fe ie) (ev := ev)
      intro x hx
      have hxcc : x.1 ∈ cc := (List.of_mem_zip hx).1
      exact hcol_ev x.1 hxcc
    have hR : (forIn cc (z c, β * x * powVartime δ (c * L))
        fun (col : Column) (s : Fr p × Fr p) => do
        let e ← Permutation.columnEval cs col ae fe ie (right := true)
        pure (ForInStep.yield (s.1 * (e + s.2 + γ), s.2 * δ))) =
        .ok (z c * (cc.zipIdx.map fun (y : Column × ℕ) =>
            ev y.1 + (β * x * powVartime δ (c * L)) * δ ^ y.2 + γ).prod,
          (β * x * powVartime δ (c * L)) * δ ^ cc.length) := by
      apply perm_right (f := fun col => Permutation.columnEval cs col ae fe ie (right := true))
        (ev := ev) γ δ
      intro col hcol
      exact columnEval_right (hcol_ev col hcol)
    dsimp only [cc, sc] at hL hR
    simp only [bind, Except.bind] at hL hR
    simp only [bind, Except.bind]
    rw [hL]
    simp only [bind, Except.bind]
    rw [hR]
    simp only [bind, Except.bind, pure, Except.pure]
    -- final algebra and list equalities
    have hleftlist : List.map (fun y : Fr p × Fr p => y.1 + β * y.2 + γ)
          ((List.map ev cc).zip sc) =
        List.map (fun x : Column × Fr p => ev x.1 + β * x.2 + γ) (cc.zip sc) := by
      rw [List.zip_map_left, List.map_map]
      rfl
    have hrightlist : List.map
          (fun i => (List.map ev cc).getD i 0 + β * x * δ ^ (c * L + i) + γ)
          (List.range (List.map ev cc).length) =
        List.map (fun y : Column × ℕ =>
          ev y.1 + β * x * powVartime δ (c * L) * δ ^ y.2 + γ) cc.zipIdx := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hicc : i < cc.length := by simpa using h1
        have hlen_zip : i < (cc.zipIdx (0 : ℕ)).length := by simp [hicc]
        simp only [List.getElem_map, List.getElem_range, List.getElem_zipIdx, Nat.zero_add]
        have hget : (List.map ev cc).getD i 0 = ev cc[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hicc),
            List.getElem_map]
          rfl
        rw [hget]
        simp only [Midfall.Proofs.powVartime_eq]
        have hp : β * x * δ ^ (c * L) * δ ^ i = β * x * δ ^ (c * L + i) := by
          rw [mul_assoc, ← pow_add]
        rw [hp]
    dsimp only [cc, sc] at hleftlist hrightlist
    simp only [Except.ok.injEq]
    dsimp only [productsF]
    rw [hleftlist, hrightlist]
  have hmid_map : List.mapM (m := Except Fault)
      (fun (x : Permutation.SetEvaluated (Fr p) × Permutation.SetEvaluated (Fr p)) =>
        match x.2.permutationProductLastEval with
        | none => Except.error (Fault.panic "proofs/src/plonk/permutation.rs:225")
        | some prevLast => Except.ok ((x.1.permutationProductEval - prevLast) * tri.l0))
      ((setsA.toList.drop 1).zip setsA.toList) =
      Except.ok middleF := by
    have hsetsA_tolist : setsA.toList = zs := by simp [setsA]
    rw [hsetsA_tolist]
    let F : Permutation.SetEvaluated (Fr p) × Permutation.SetEvaluated (Fr p) →
        Except Fault (Fr p) := fun x =>
      match x.2.permutationProductLastEval with
      | none => Except.error (Fault.panic "proofs/src/plonk/permutation.rs:225")
      | some prevLast => Except.ok ((x.1.permutationProductEval - prevLast) * tri.l0)
    let g : Permutation.SetEvaluated (Fr p) × Permutation.SetEvaluated (Fr p) → Fr p :=
      fun x => (x.1.permutationProductEval - x.2.permutationProductLastEval.getD 0) * tri.l0
    have hmap := mapM_ok_map (F := F) (g := g) (l := (zs.drop 1).zip zs) (by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
      have hmin : i < min (zs.drop 1).length zs.length := by
        simpa [List.length_zip] using hi
      have hi1 := lt_of_lt_of_le hmin (min_le_left _ _)
      have hi2 := lt_of_lt_of_le hmin (min_le_right _ _)
      have hzs_len : zs.length = k := by simp [zs, permSetsOf]
      have hdrop_len : (zs.drop 1).length = k - 1 := by simp [zs, permSetsOf]
      have hlt : i + 1 < k := by
        rw [hdrop_len] at hi1
        rw [hzs_len] at hi2
        omega
      have hi_k : i < k := by omega
      have hi_next : i + 1 < (List.range k).length := by simp [hlt]
      have hi_range : i < (List.range k).length := by simp [hi_k]
      simp only [F, g, List.getElem_zip, List.getElem_drop]
      simp only [zs, permSetsOf, List.getElem_map, List.getElem_range]
      simp [hlt])
    dsimp only [F, g] at hmap
    rw [hmid_list] at hmap
    exact hmap


  have hprods : List.mapM (fun chunkIndex => (do
      let set ← Permutation.atIndex setsA chunkIndex "proofs/src/plonk/permutation.rs:240"
      let cols := Permutation.chunkOf cs.permutation.columns chunkIndex (deg - 2)
      let permEvals := Permutation.chunkOf pc.permutationEvals chunkIndex (deg - 2)
      let mut left := set.permutationProductNextEval
      for (col, permEval) in List.zip cols permEvals do
        let eval ← Permutation.columnEval cs col ae fe ie
        left := left * (eval + β * permEval + γ)
      let mut right := set.permutationProductEval
      let mut currentDelta := β * x * powVartime δ (chunkIndex * (deg - 2))
      for col in cols do
        let eval ← Permutation.columnEval cs col ae fe ie (right := true)
        right := right * (eval + currentDelta + γ)
        currentDelta := currentDelta * δ
      return (left - right) * (1 - (tri.lLast + tri.lBlind))))
      (List.range nRef) =
      .ok ((List.range nRef).map productsF) := by
    apply mapM_ok_map (g := productsF)
    intro c hc
    simpa [L] using hchunk c hc

  have hps : ps = (firstF ++ lastF ++ middleF ++ (List.range nRef).map productsF).toArray := by
    unfold Permutation.expressions at h
    dsimp only at h
    rw [if_pos (by omega : deg - 2 > 0)] at h
    rw [bind_eq_ok] at h
    obtain ⟨middle, hmid, h⟩ := h
    have hmiddle : middle = middleF := by
      have h1 : Except.ok middleF = Except.ok middle := hmid_map.symm.trans hmid
      have hm : middleF = middle := (Except.ok.injEq middleF middle).mp h1
      exact hm.symm
    subst middle
    beta_reduce at h
    rw [bind_eq_ok] at h
    obtain ⟨products, hprod, h⟩ := h
    have hproducts : products = (List.range nRef).map productsF := by
      have h1 : Except.ok ((List.range nRef).map productsF) = Except.ok products :=
        hprods.symm.trans hprod
      exact ((Except.ok.injEq ((List.range nRef).map productsF) products).mp h1).symm
    subst products
    beta_reduce at h
    simp only [pure, Except.pure] at h
    injection h with hval
    rw [← hval]
    congr 1
    change (((match setsA[0]? with
          | some s => [tri.l0 * (1 - s.permutationProductEval)]
          | none => []) ++
        (match setsA.toList.reverse.head? with
          | some s => [(s.permutationProductEval * s.permutationProductEval -
              s.permutationProductEval) * tri.lLast]
          | none => [])) ++ middleF ++ List.map productsF (List.range nRef)) =
      firstF ++ lastF ++ middleF ++ List.map productsF (List.range nRef)
    rw [hfirst, hlast]

  rw [hformula, ← hn, hps]


/-- One step of the Reference's lookup loop: the two `mapExceptArray` walks of a chunk. -/
def lkStepEval (ae fe ie ch : Array (Fr p)) (θ β : Fr p)
    (x : Array (Array (Expression (Fr p))) × Fr p) (s : Fr p × Array (Fr p)) :
    Except Fault (ForInStep (Fr p × Array (Fr p))) := do
  let cb := Logup.evalCallbacks ae fe ie ch
  let compressExprs (input : Array (Expression (Fr p))) : Except Fault (Fr p) := do
    let vs ← mapExceptArray (fun e => Expression.evaluate cb e) input
    pure (vs.foldl (fun acc v => acc * θ + v) 0)
  let withBeta ← mapExceptArray (fun input => do
    let v ← compressExprs input
    pure (v + β)) x.1
  let partials ← mapExceptArray (fun f =>
    match invert f with
    | none => .error (Fault.panic "proofs/src/plonk/logup.rs:460")
    | some fi => .ok (withBeta.foldl (fun a b => a * b) 1 * fi)) withBeta
  pure (ForInStep.yield (s.1 + x.2,
    s.2.push (x.2 * withBeta.foldl (fun a b => a * b) 1 -
      partials.foldl (fun a b => a + b) 0)))

/-- A successful `lkStepEval` is a `yield`. -/
theorem lkStepEval_yield (ae fe ie ch : Array (Fr p)) (θ β : Fr p)
    (x : Array (Array (Expression (Fr p))) × Fr p) (s : Fr p × Array (Fr p))
    {y : ForInStep (Fr p × Array (Fr p))}
    (h : lkStepEval ae fe ie ch θ β x s = .ok y) :
    ∃ s', y = .yield s' := by
  unfold lkStepEval at h
  rw [bind_eq_ok] at h
  obtain ⟨wb, hwb, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨ps, hps, h⟩ := h
  rw [pure_eq_ok] at h
  exact ⟨_, h.symm⟩

/-- A relation along two lists gives the relation at matching positions. -/
theorem forall₂_get {α β : Type} {R : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ R l1 l2 →
      ∀ i (h1 : i < l1.length), ∃ h2 : i < l2.length, R l1[i] l2[i]
  | [], [], .nil, i, h1 => by simp at h1
  | _ :: _, _ :: _, .cons h hs, 0, _ => ⟨by simp, h⟩
  | a :: as, b :: bs, .cons h hs, i + 1, h1 => by
    have h1' : i < as.length := by simpa using h1
    obtain ⟨h2, hr⟩ := forall₂_get hs i h1'
    exact ⟨by simpa using h2, hr⟩

/-- **Every input expression of one successful lookup step evaluates.** Proof: decompose the
    `withBeta` walk, then its per-input compression walk. -/
theorem lkStepEval_ok_inputs (ae fe ie ch : Array (Fr p)) (θ β : Fr p)
    (x : Array (Array (Expression (Fr p))) × Fr p) (s : Fr p × Array (Fr p))
    {y : ForInStep (Fr p × Array (Fr p))}
    (h : lkStepEval ae fe ie ch θ β x s = .ok y) :
    ∀ input ∈ x.1.toList, ∀ e ∈ input, ∃ v,
      Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
  unfold lkStepEval at h
  rw [bind_eq_ok] at h
  obtain ⟨wb, hwb, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨ps, hps, h⟩ := h
  have hF := mapExceptArray_ok_forall₂ hwb
  intro input hin e he
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hin
  cases hget
  obtain ⟨hi2, hrel⟩ := forall₂_get hF i hi
  have hrel' : (do
      let v ← (do
        let vs ← mapExceptArray (fun e =>
          Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e) (x.1.toList[i])
        pure (Array.foldl (fun acc v => acc * θ + v) 0 vs))
      pure (v + β)) = .ok wb.toList[i] := by
    simpa using hrel
  rw [bind_eq_ok] at hrel'
  obtain ⟨v, hv, _⟩ := hrel'
  rw [bind_eq_ok] at hv
  obtain ⟨vs, hvs, _⟩ := hv
  have hE := mapExceptArray_ok_forall₂ hvs
  have heL : e ∈ (x.1.toList[i]).toList := Array.mem_toList_iff.mpr he
  obtain ⟨j, hj, hgetE⟩ := List.mem_iff_getElem.mp heL
  cases hgetE
  obtain ⟨hj2, hrelE⟩ := forall₂_get hE j hj
  exact ⟨vs.toList[j], by simpa using hrelE⟩

/-- **A successful lookup fold evaluates every input expression.** -/
theorem forIn_lkStepEval_ok_inputs (ae fe ie ch : Array (Fr p)) (θ β : Fr p) :
    ∀ (pairs : List (Array (Array (Expression (Fr p))) × Fr p))
      (acc res : Fr p × Array (Fr p)),
      forIn pairs acc (fun x s => lkStepEval ae fe ie ch θ β x s) = .ok res →
      ∀ c ∈ pairs, ∀ input ∈ c.1.toList, ∀ e ∈ input, ∃ v,
        Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v
  | [], acc, res, _, c, hc => by simp at hc
  | x :: xs, acc, res, h, c, hc => by
    rw [List.forIn_cons] at h
    rw [bind_eq_ok] at h
    obtain ⟨y, hy, hrest⟩ := h
    obtain ⟨y', rfl⟩ := lkStepEval_yield ae fe ie ch θ β x acc hy
    simp only at hrest
    intro input hinput e he
    rcases List.mem_cons.mp hc with hcx | hc'
    · subst c
      exact lkStepEval_ok_inputs ae fe ie ch θ β x acc hy input hinput e he
    · exact forIn_lkStepEval_ok_inputs ae fe ie ch θ β xs y' res hrest c hc' input hinput e he

/-- A member of the left list of a zip has a partner when the lists have the same length. -/
theorem mem_zip_of_mem_left {α β : Type} {l1 : List α} {l2 : List β}
    (hlen : l1.length = l2.length) {a : α} (ha : a ∈ l1) : ∃ b, (a, b) ∈ l1.zip l2 := by
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ha
  have hi2 : i < l2.length := by omega
  refine ⟨l2[i], ?_⟩
  apply List.mem_iff_getElem.mpr
  refine ⟨i, ?_, ?_⟩
  · simp [List.length_zip, hi, hi2]
  · rw [List.getElem_zip]
    exact Prod.ext hget rfl

/-- **A successful `Logup.expressions` evaluates every expression of its argument.** -/
theorem logup_expressions_eval_ok (ae fe ie ch : Array (Fr p))
    (l0 lLast lBlind θ β : Fr p) (l : LogupChunkedArgument (Fr p))
    (ev : Logup.Evals (Fr p)) (es : Array (Fr p))
    (h : Logup.expressions ev l0 lLast lBlind θ β l ae fe ie ch = .ok es) :
    ∀ e : Expression (Fr p),
      (e = l.selector ∨ e ∈ l.tableExpressions ∨
        ∃ p ∈ l.inputExpressionChunks.toList.zip ev.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      ∃ v, Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
  unfold Logup.expressions at h
  dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨compTable, hct, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨selArr, hselArr, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨sel, hsel, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨s, hloop, h⟩ := h
  have hTable : ∀ e ∈ l.tableExpressions, ∃ v,
      Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
    rw [bind_eq_ok] at hct
    obtain ⟨vs, hvs, _⟩ := hct
    have hF := mapExceptArray_ok_forall₂ hvs
    intro e he
    have heL : e ∈ l.tableExpressions.toList := Array.mem_toList_iff.mpr he
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp heL
    cases hget
    obtain ⟨hi2, hrel⟩ := forall₂_get hF i hi
    exact ⟨vs.toList[i], by simpa using hrel⟩
  have hSel : ∃ v, Expression.evaluate (Logup.evalCallbacks ae fe ie ch) l.selector = .ok v := by
    have hF := mapExceptArray_ok_forall₂ hselArr
    have hmem : l.selector ∈ (#[l.selector] : Array (Expression (Fr p))).toList := by simp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨hi2, hrel⟩ := forall₂_get hF i hi
    exact ⟨selArr.toList[i], by simpa [hget] using hrel⟩
  have hLoop : ∀ p ∈ l.inputExpressionChunks.toList.zip ev.helperEvals.toList,
      ∀ input ∈ p.1.toList, ∀ e ∈ input, ∃ v,
      Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
    have hloop' : forIn (l.inputExpressionChunks.toList.zip ev.helperEvals.toList)
        ((0 : Fr p), (#[] : Array (Fr p)))
        (fun x s => lkStepEval ae fe ie ch θ β x s) = .ok s := by
      change forIn (l.inputExpressionChunks.toList.zip ev.helperEvals.toList)
        ((0 : Fr p), (#[] : Array (Fr p)))
        (fun x s => lkStepEval ae fe ie ch θ β x s) = .ok s at hloop
      exact hloop
    have haux := forIn_lkStepEval_ok_inputs ae fe ie ch θ β
      (l.inputExpressionChunks.toList.zip ev.helperEvals.toList)
      (0, #[]) s hloop'
    exact haux
  intro e hcases
  rcases hcases with rfl | hmem | ⟨p, hp, es, hes, he⟩
  · exact hSel
  · exact hTable e hmem
  · exact hLoop p hp es (Array.mem_toList_iff.mpr hes) e he

/-- The sum of the products of all others is the sum over `eraseIdx`. -/
theorem sum_eraseIdx_eq_othersSum {F : Type} [CommSemiring F] : ∀ fs : List F,
    ((List.range fs.length).map fun j => (fs.eraseIdx j).prod).sum = othersSum fs
  | [] => by simp [othersSum]
  | f :: fs => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons,
      List.eraseIdx_cons_zero, othersSum]
    congr 1
    have hmap : List.map (fun x => ((f :: fs).eraseIdx x).prod)
        (List.map Nat.succ (List.range fs.length)) =
        List.map (fun i => f * (fs.eraseIdx i).prod) (List.range fs.length) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp [List.eraseIdx_cons_succ, List.prod_cons]
    rw [hmap, List.sum_map_mul_left, sum_eraseIdx_eq_othersSum fs]

/-- `compress` of expressions with values is `compT`. -/
theorem compress_eq_compT (a : IdIn (Fr p)) {es : Array (Expression (Fr p))}
    (hv : ∀ e ∈ es, Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e
      = .ok (exprT a e)) :
    Formulas.compress a.advice a.fixed a.inst a.chal a.theta es.toList =
      some (compT a a.theta es) := by
  have hmap : es.toList.mapM (Formulas.evalE a.advice a.fixed a.inst a.chal) =
      some (es.toList.map fun e => exprT a e) := by
    apply mapM_some_map
    intro e he
    exact evalE_of_ok (shape_logup _ _ _ _) (hv e (Array.mem_toList_iff.mp he))
  have hc := compress_of_values a.advice a.fixed a.inst a.chal a.theta es.toList
    (es.toList.map fun e => exprT a e) hmap
  rw [hc]
  simp [compT, List.foldl_map]

/-- The value of `exprT` at a successful evaluation. -/
theorem exprT_eq_of_logup_ok (a : IdIn (Fr p)) {e : Expression (Fr p)} {v : Fr p}
    (h : Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok v) :
    exprT a e = v := by
  have hE := evalE_of_ok (shape_logup a.advice a.fixed a.inst a.chal) h
  have hV : (Expression.evaluate
      (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e).toOption = some v := by
    rw [evaluate_toOption (shape_verifier a.advice a.fixed a.inst a.chal), hE]
  cases hv : Expression.evaluate
      (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e with
  | error err => simp [hv] at hV
  | ok w =>
    simp [hv] at hV
    unfold exprT
    rw [hv, hV]
    rfl

/-- **The own denominators of a lookup are the `densT` lists of its paired chunks.** -/
theorem lookupDenominators_eq_densT (a : IdIn (Fr p)) (l : LogupChunkedArgument (Fr p))
    (ev : Logup.Evals (Fr p))
    (hv : ∀ e : Expression (Fr p),
      (e = l.selector ∨ e ∈ l.tableExpressions ∨
        ∃ p ∈ l.inputExpressionChunks.toList.zip ev.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok (exprT a e)) :
    Formulas.lookupDenominators a.advice a.fixed a.inst a.chal a.theta a.beta l
        ev.helperEvals.toList =
      some ((l.inputExpressionChunks.toList.zip ev.helperEvals.toList).map fun p => densT a p.1) := by
  let chunks := l.inputExpressionChunks.toList
  let hs := ev.helperEvals.toList
  have hchunk : ∀ c ∈ (chunks.zip hs).map Prod.fst, (c.toList.mapM fun input =>
      (Formulas.compress a.advice a.fixed a.inst a.chal a.theta input.toList).map
        (· + a.beta)) = some (densT a c) := by
    intro c hc
    obtain ⟨q, hq, hq_eq⟩ := List.mem_map.mp hc
    rw [← hq_eq]
    let F := fun input : Array (Expression (Fr p)) =>
      (Formulas.compress a.advice a.fixed a.inst a.chal a.theta input.toList).map
        (· + a.beta)
    let g := fun input : Array (Expression (Fr p)) =>
      compT a a.theta input + a.beta
    have hF : ∀ input ∈ q.1.toList, F input = some (g input) := by
      intro input hinput
      have hcompress := compress_eq_compT a (es := input) (by
        intro e he
        exact hv e (Or.inr (Or.inr ⟨q, hq, input,
          Array.mem_toList_iff.mp hinput, he⟩)))
      simp [F, g, hcompress]
    have hmap := mapM_some_map hF
    simpa [g, densT] using hmap
  have hlist : (List.map Prod.fst (chunks.zip hs)).mapM (fun c =>
      (c.toList.mapM fun input =>
        (Formulas.compress a.advice a.fixed a.inst a.chal a.theta input.toList).map
          (· + a.beta))) = some ((chunks.zip hs).map fun p => densT a p.1) := by
    have hmapM := mapM_some_map
      (g := fun c : Array (Array (Expression (Fr p))) =>
        c.toList.mapM fun input =>
          (Formulas.compress a.advice a.fixed a.inst a.chal a.theta input.toList).map
            (· + a.beta))
      (f := fun c => densT a c) (l := List.map Prod.fst (chunks.zip hs)) (by
        intro c hc
        exact hchunk c hc)
    have hchunks_eq : (List.map Prod.fst (chunks.zip hs)).map (fun c => densT a c) =
        (chunks.zip hs).map fun p => densT a p.1 := by
      rw [List.map_map]; rfl
    rw [hmapM, hchunks_eq]
  unfold Formulas.lookupDenominators
  simpa [chunks, hs] using hlist


/-- Zipping the second components of pairs with a function of the first gives the paired values. -/
theorem zip_map_snd_map {α β γ : Type} (pairs : List (α × β)) (f : α → γ) :
    (pairs.map Prod.snd).zip (pairs.map fun p => f p.1) =
      pairs.map fun p => (p.2, f p.1) := by
  induction pairs with
  | nil => rfl
  | cons p ps ih => simp [ih]

/-- The second components of a zip are the second list when lengths agree. -/
theorem map_snd_zip_eq_right {α β : Type} {l1 : List α} {l2 : List β}
    (h : l1.length = l2.length) : (l1.zip l2).map Prod.snd = l2 := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi1 : i < l1.length := by omega
    simp [List.getElem_zip, hi1]


/-- The lookup argument with its input chunks kept only as far as helpers accompany them. -/
def lookupArgTrim (l : LogupChunkedArgument (Fr p)) (hs : List (Fr p)) :
    LogupChunkedArgument (Fr p) :=
  { l with inputExpressionChunks := (l.inputExpressionChunks.toList.zip hs).map Prod.fst |>.toArray }

/-- Trimming the chunks does not change the paired chunks of the zip with the helpers. -/
theorem zip_chunks_trim (l : LogupChunkedArgument (Fr p)) (hs : List (Fr p)) :
    (lookupArgTrim l hs).inputExpressionChunks.toList.zip hs =
      l.inputExpressionChunks.toList.zip hs := by
  apply List.ext_getElem
  · simp [lookupArgTrim, List.length_zip]
  · intro i h1 h2
    have hi : i < l.inputExpressionChunks.toList.length := by
      have := h2
      simp [List.length_zip] at this
      exact this.1
    have hi2 : i < hs.length := by
      have := h2
      simp [List.length_zip] at this
      exact this.2
    have h1' : i < ((lookupArgTrim l hs).inputExpressionChunks.toList).length := by
      have := h1
      simp [List.length_zip] at this
      exact this.1
    simp [List.getElem_zip, lookupArgTrim, hi, hi2, h1']

/-- Pairing the first components of a zip again with the second list gives the same zip. -/
theorem map_fst_zip_zip {α β : Type} (l1 : List α) (l2 : List β) :
    ((l1.zip l2).map Prod.fst).zip l2 = l1.zip l2 := by
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i _ h2
    have h2' : i < l1.length ∧ i < l2.length := by simpa [List.length_zip] using h2
    simp [List.getElem_zip, List.getElem_map, h2'.1, h2'.2]

/-- Trimming the chunks does not change `Logup.expressions`. -/
theorem logup_expressions_trim (ev : Logup.Evals (Fr p)) (l0 lLast lBlind theta beta : Fr p)
    (l : LogupChunkedArgument (Fr p))
    (ae fe ie ch : Array (Fr p)) :
    Logup.expressions ev l0 lLast lBlind theta beta
        (lookupArgTrim l ev.helperEvals.toList) ae fe ie ch =
      Logup.expressions ev l0 lLast lBlind theta beta l ae fe ie ch := by
  unfold Logup.expressions
  simp only [lookupArgTrim]
  rw [map_fst_zip_zip]

/-- Trimming the chunks does not change `lookupVals`. -/
theorem lookupVals_trim (a : IdIn (Fr p)) (ev : Logup.Evals (Fr p))
    (l : LogupChunkedArgument (Fr p)) :
    lookupVals a ev (lookupArgTrim l ev.helperEvals.toList) = lookupVals a ev l := by
  unfold lookupVals
  rw [zip_chunks_trim]
  simp only [lookupArgTrim]

/-- Trimming the chunks does not change `ZeroDen`. -/
theorem zeroDen_trim (a : IdIn (Fr p)) (ev : Logup.Evals (Fr p))
    (l : LogupChunkedArgument (Fr p)) :
    ZeroDen a ev (lookupArgTrim l ev.helperEvals.toList) ↔ ZeroDen a ev l := by
  unfold ZeroDen SomeChunk
  rw [zip_chunks_trim]

/-- Trimming the chunks does not change `lookupDenominators`. -/
theorem lookupDenominators_trim (ae fe ie ch : Array (Fr p)) (theta beta : Fr p)
    (l : LogupChunkedArgument (Fr p)) (hs : List (Fr p)) :
    Formulas.lookupDenominators ae fe ie ch theta beta (lookupArgTrim l hs) hs =
      Formulas.lookupDenominators ae fe ie ch theta beta l hs := by
  unfold Formulas.lookupDenominators
  rw [zip_chunks_trim]

/-- Zipping the helpers with the densities of paired chunks pairs each helper with its chunk's
    density, even when the helper list is longer. -/
theorem zip_snd_dens_of_pairs {α β γ : Type} (l1 : List α) (l2 : List β) (f : α → γ) :
    l2.zip ((l1.zip l2).map fun q => f q.1) =
      (l1.zip l2).map fun q => (q.2, f q.1) := by
  apply List.ext_getElem
  · simp [List.length_zip]
  · intro i _ h2
    have h2' : i < l1.length ∧ i < l2.length := by simpa [List.length_zip] using h2
    have hLlen : i < (l2.zip ((l1.zip l2).map fun q => f q.1)).length := by
      simp [List.length_zip, List.length_map, h2'.1, h2'.2]
    simp [List.getElem_zip, List.getElem_map, h2'.1, h2'.2, hLlen]

/-- **The own lookup values and denominators are the Reference's**, when no denominator is zero. -/
theorem lookup_ok (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (θ β : Fr p) (arg : LogupChunkedArgument (Fr p)) (ev : Logup.Evals (Fr p))
    (ev' : Fr p × List (Fr p) × Fr p × Fr p)
    (hev : ev = ⟨ev'.1, ev'.2.1.toArray, ev'.2.2.1, ev'.2.2.2⟩)
    (es : Array (Fr p))
    (h : Logup.expressions ev tri.l0 tri.lLast tri.lBlind θ β arg ae fe ie ch = .ok es) :
    Formulas.lookupValues ae fe ie ch tri θ β arg ev' = some es.toList ∧
    ∃ ds, Formulas.lookupDenominators ae fe ie ch θ β arg ev'.2.1 = some ds ∧
      ∀ d ∈ ds.flatten, d ≠ 0 := by
  let a : IdIn (Fr p) :=
    { advice := ae, fixed := fe, inst := ie, chal := ch,
      sigma := #[], sets := #[], lookups := #[], trash := #[],
      theta := θ, beta := β, gamma := 0, tau := 0, x := 0,
      l0 := tri.l0, lLast := tri.lLast, lBlind := tri.lBlind }
  let l' := lookupArgTrim arg ev.helperEvals.toList
  have hE := logup_expressions_eval_ok ae fe ie ch tri.l0 tri.lLast tri.lBlind θ β arg ev es h
  have hv : ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.tableExpressions ∨
        ∃ p ∈ arg.inputExpressionChunks.toList.zip ev.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e
        = .ok (exprT a e) := by
    intro e he
    obtain ⟨v, hv_e⟩ := hE e he
    have htr := exprT_eq_of_logup_ok a hv_e
    rw [htr]
    simpa [a] using hv_e
  have hv_trim : ∀ e : Expression (Fr p),
      (e = l'.selector ∨ e ∈ l'.tableExpressions ∨
        ∃ c ∈ l'.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e
        = .ok (exprT a e) := by
    intro e he
    apply hv e
    rcases he with h | h | ⟨c, hc, es, hes, e_mem⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      have hcL : c ∈ l'.inputExpressionChunks.toList := Array.mem_toList_iff.mpr hc
      have hmap : l'.inputExpressionChunks.toList =
          (arg.inputExpressionChunks.toList.zip ev.helperEvals.toList).map Prod.fst := by
        simp [l', lookupArgTrim]
      rw [hmap] at hcL
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hcL
      exact ⟨p, hp, es, by rw [hp_eq]; exact hes, e_mem⟩
  have hres' : es.toList = lookupVals a ev l' ∧ ¬ ZeroDen a ev l' := by
    have hrun := lookup_run (a := a) (ev := ev) (l := l') hv_trim
    dsimp only [a] at hrun
    rw [logup_expressions_trim ev tri.l0 tri.lLast tri.lBlind θ β arg
      ae fe ie ch, h] at hrun
    exact hrun
  have hres : es.toList = lookupVals a ev arg ∧ ¬ ZeroDen a ev arg := by
    rw [lookupVals_trim a ev arg] at hres'
    have hz : ¬ ZeroDen a ev arg := fun h => hres'.2 ((zeroDen_trim a ev arg).mpr h)
    exact ⟨hres'.1, hz⟩
  have htable : Formulas.compress a.advice a.fixed a.inst a.chal a.theta
      arg.tableExpressions.toList = some (compT a a.theta arg.tableExpressions) := by
    apply compress_eq_compT a
    intro e he
    exact hv e (Or.inr (Or.inl he))
  have hsel : Formulas.evalE a.advice a.fixed a.inst a.chal arg.selector =
      some (exprT a arg.selector) := by
    have h0 := hv arg.selector (Or.inl rfl)
    exact evalE_of_ok (shape_logup a.advice a.fixed a.inst a.chal) h0
  let densList := (arg.inputExpressionChunks.toList.zip ev.helperEvals.toList).map
    fun p => densT a p.1
  have hden := lookupDenominators_eq_densT a arg ev hv
  have hhl : ev.helperEvals.toList = ev'.2.1 := by simp [hev]
  have hden' : Formulas.lookupDenominators ae fe ie ch θ β arg ev'.2.1 = some densList := by
    rw [← hhl]
    simpa [a] using hden
  have hval_eq : Formulas.lookupValues ae fe ie ch tri θ β arg ev' =
      some (lookupVals a ev arg) := by
    unfold Formulas.lookupValues
    dsimp only
    rw [show Formulas.compress a.advice a.fixed a.inst a.chal a.theta
        arg.tableExpressions.toList = some (compT a a.theta arg.tableExpressions) from htable]
    rw [hsel]
    rw [show Formulas.lookupDenominators a.advice a.fixed a.inst a.chal a.theta a.beta arg ev'.2.1
        = some densList from by simpa [a] using hden']
    simp
    unfold lookupVals
    simp only [hev]
    have hdensDef : densList = (arg.inputExpressionChunks.toList.zip ev'.2.1).map
        fun p => densT a p.1 := by
      simp [densList, hhl]
    rw [hdensDef]
    let pairs := arg.inputExpressionChunks.toList.zip ev'.2.1
    have hzipL : ev'.2.1.zip (pairs.map fun p => densT a p.1) =
        pairs.map fun p => (p.2, densT a p.1) :=
      zip_snd_dens_of_pairs (arg.inputExpressionChunks.toList) ev'.2.1
        (fun c => densT a c)
    rw [hzipL]
    simp only [List.map_map, Function.comp_def]
    have hmid : List.map (fun p : Array (Array (Expression (Fr p))) × Fr p =>
          p.2 * (densT a p.1).prod -
            (List.map (fun j => ((densT a p.1).eraseIdx j).prod)
              (List.range (densT a p.1).length)).sum) pairs =
        List.map (fun c : Array (Array (Expression (Fr p))) × Fr p =>
          c.2 * (densT a c.1).prod - othersSum (densT a c.1)) pairs := by
      apply List.map_congr_left
      intro p _
      rw [sum_eraseIdx_eq_othersSum (densT a p.1)]
    rw [hmid]
    simp [a, pairs, List.map_map, Function.comp_def]
  refine ⟨?_, densList, hden', ?_⟩
  · rw [hval_eq, hres.1]
  · intro d hd hzero
    obtain ⟨l, hl, hdl⟩ := List.mem_flatten.mp hd
    obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hl
    exact hres.2 ⟨pr, hpr, by rw [← hzero]; exact hdl⟩


/-- **M5. All lookups.** In words: if the Reference's fold over the lookups and their chunks
    succeeds with `ls`, then the own `lookupValues` walk succeeds with the same values' flattened
    list, and the own `lookupDenominators` walk succeeds with non-zero denominators throughout.
    Proof: induction on the zipped list with `lookup_ok` at each step. -/
theorem lookups_ok (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (θ β : Fr p)
    (pairs : List ((Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p)))
    (ls : Array (Option ℕ × Fr p))
    (h : ((pairs.map fun q =>
        ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2))).foldlM
        (init := #[]) (fun acc pair => do
          let es ← Logup.expressions pair.1 tri.l0 tri.lLast tri.lBlind θ β pair.2 ae fe ie ch
          pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ls) :
    (∃ lk, pairs.mapM (fun q => Formulas.lookupValues ae fe ie ch tri θ β q.2 q.1) = some lk ∧
      ls.toList = lk.flatten.map (none, ·)) ∧
    ∃ dss, pairs.mapM (fun q => Formulas.lookupDenominators ae fe ie ch θ β q.2 q.1.2.1) =
      some dss ∧ ∀ d ∈ dss.flatten.flatten, d ≠ 0 := by
  let K := fun q : (Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p) =>
    ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2)
  have H : ∀ (pairs : List ((Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p)))
      (acc res : Array (Option ℕ × Fr p)),
      List.foldlM (fun acc pair => do
          let es ← Logup.expressions pair.1 tri.l0 tri.lLast tri.lBlind θ β pair.2 ae fe ie ch
          pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) acc (pairs.map K) = .ok res →
      (∃ lk, pairs.mapM (fun q => Formulas.lookupValues ae fe ie ch tri θ β q.2 q.1) = some lk ∧
        res.toList = acc.toList ++ lk.flatten.map (none, ·)) ∧
      ∃ dss, pairs.mapM (fun q => Formulas.lookupDenominators ae fe ie ch θ β q.2 q.1.2.1) =
        some dss ∧ ∀ d ∈ dss.flatten.flatten, d ≠ 0 := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc res h
      simp only [List.map_nil, List.foldlM_nil, pure_eq_ok] at h
      subst h
      simp [List.mapM_nil]
    | cons q rest ih =>
      intro acc res h
      simp only [List.map_cons] at h
      rw [List.foldlM_cons] at h
      obtain ⟨acc', hstep, hrest⟩ := bind_eq_ok.1 h
      obtain ⟨es, hes, hpure⟩ := bind_eq_ok.1 hstep
      rw [pure_eq_ok] at hpure
      subst acc'
      obtain ⟨hval, ds, hden, hnz⟩ := lookup_ok ae fe ie ch tri θ β q.2
        (⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p))
        q.1 rfl es hes
      obtain ⟨⟨lkRest, hlkRest, hresRest⟩, dssRest, hdssRest, hnzRest⟩ :=
        ih (acc ++ (es.map fun e => ((none : Option ℕ), e))) res hrest
      refine ⟨⟨es.toList :: lkRest, ?_, ?_⟩, ds :: dssRest, ?_, ?_⟩
      · simp [List.mapM_cons, hval, hlkRest]
      · rw [hresRest]
        simp only [Array.toList_append, List.flatten_cons]
        rw [Array.toList_map, List.map_append, List.append_assoc]
      · simp [List.mapM_cons, hden, hdssRest]
      · intro d hd
        rw [List.flatten_cons, List.flatten_append] at hd
        rcases List.mem_append.mp hd with hd' | hd'
        · exact hnz d hd'
        · exact hnzRest d hd'
  obtain ⟨h1, h2⟩ := H pairs #[] ls (by simpa [K] using h)
  exact ⟨h1, h2⟩


/-! ## Zero-safe lookup identities (for W7.S6 / T3) -/

/-- One step of the zero-safe lookup loop, with the partial products as a parameter. -/
def lkStepZS (ae fe ie ch : Array (Fr p)) (θ β : Fr p) (cp : ChunkPartials p)
    (x : Array (Array (Expression (Fr p))) × Fr p) (s : Fr p × Array (Fr p)) :
    Except Fault (ForInStep (Fr p × Array (Fr p))) := do
  let cb := Logup.evalCallbacks ae fe ie ch
  let withBeta ← mapExceptArray (fun input => do
    let vs ← mapExceptArray (fun e => Expression.evaluate cb e) input
    pure ((vs.foldl (fun acc v => acc * θ + v) 0) + β)) x.1
  let partials ← cp withBeta
  pure (ForInStep.yield (s.1 + x.2,
    s.2.push (x.2 * withBeta.foldl (fun a b => a * b) 1 -
      partials.foldl (fun a b => a + b) 0)))

/-- A successful zero-safe lookup step is a `yield`. -/
theorem lkStepZS_yield (ae fe ie ch : Array (Fr p)) (θ β : Fr p) (cp : ChunkPartials p)
    (x : Array (Array (Expression (Fr p))) × Fr p) (s : Fr p × Array (Fr p))
    {y : ForInStep (Fr p × Array (Fr p))}
    (h : lkStepZS ae fe ie ch θ β cp x s = .ok y) :
    ∃ s', y = .yield s' := by
  unfold lkStepZS at h
  rw [bind_eq_ok] at h
  obtain ⟨wb, hwb, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨ps, hps, h⟩ := h
  rw [pure_eq_ok] at h
  exact ⟨_, h.symm⟩

/-- **Every input expression of one successful zero-safe lookup step evaluates.** -/
theorem lkStepZS_eval_inputs (ae fe ie ch : Array (Fr p)) (θ β : Fr p) (cp : ChunkPartials p)
    (x : Array (Array (Expression (Fr p))) × Fr p) (s : Fr p × Array (Fr p))
    {y : ForInStep (Fr p × Array (Fr p))}
    (h : lkStepZS ae fe ie ch θ β cp x s = .ok y) :
    ∀ input ∈ x.1.toList, ∀ e ∈ input, ∃ v,
      Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
  unfold lkStepZS at h
  rw [bind_eq_ok] at h
  obtain ⟨wb, hwb, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨ps, hps, h⟩ := h
  have hF := mapExceptArray_ok_forall₂ hwb
  intro input hin e he
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hin
  cases hget
  obtain ⟨hi2, hrel⟩ := forall₂_get hF i hi
  have hrel' : (do
      let vs ← mapExceptArray (fun e =>
        Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e) (x.1.toList[i])
      pure (Array.foldl (fun acc v => acc * θ + v) 0 vs + β)) = .ok wb.toList[i] := by
    simpa using hrel
  rw [bind_eq_ok] at hrel'
  obtain ⟨vs, hvs, _⟩ := hrel'
  have hE := mapExceptArray_ok_forall₂ hvs
  have heL : e ∈ (x.1.toList[i]).toList := Array.mem_toList_iff.mpr he
  obtain ⟨j, hj, hgetE⟩ := List.mem_iff_getElem.mp heL
  cases hgetE
  obtain ⟨hj2, hrelE⟩ := forall₂_get hE j hj
  exact ⟨vs.toList[j], by simpa using hrelE⟩

/-- **A successful zero-safe lookup fold evaluates every input expression.** -/
theorem forIn_lkStepZS_eval_inputs (ae fe ie ch : Array (Fr p)) (θ β : Fr p)
    (cp : ChunkPartials p) :
    ∀ (pairs : List (Array (Array (Expression (Fr p))) × Fr p))
      (acc res : Fr p × Array (Fr p)),
      forIn pairs acc (fun x s => lkStepZS ae fe ie ch θ β cp x s) = .ok res →
      ∀ c ∈ pairs, ∀ input ∈ c.1.toList, ∀ e ∈ input, ∃ v,
        Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v
  | [], acc, res, _, c, hc => by simp at hc
  | x :: xs, acc, res, h, c, hc => by
    rw [List.forIn_cons] at h
    rw [bind_eq_ok] at h
    obtain ⟨y, hy, hrest⟩ := h
    obtain ⟨y', rfl⟩ := lkStepZS_yield ae fe ie ch θ β cp x acc hy
    simp only at hrest
    intro input hinput e he
    rcases List.mem_cons.mp hc with hcx | hc'
    · subst c
      exact lkStepZS_eval_inputs ae fe ie ch θ β cp x acc hy input hinput e he
    · exact forIn_lkStepZS_eval_inputs ae fe ie ch θ β cp xs y' res hrest c hc' input hinput e he

/-- **A successful zero-safe lookup identity call evaluates every expression it reads.** -/
theorem lookupExpressionsVia_eval_ok (ae fe ie ch : Array (Fr p)) (θ β : Fr p)
    (l0 lLast lBlind : Fr p) (arg : LogupChunkedArgument (Fr p)) (ev : Logup.Evals (Fr p))
    (es : Array (Fr p))
    (h : lookupExpressionsVia zeroSafePartials ev l0 lLast lBlind θ β arg ae fe ie ch = .ok es) :
    ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.tableExpressions ∨
        ∃ p ∈ arg.inputExpressionChunks.toList.zip ev.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      ∃ v, Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
  unfold lookupExpressionsVia at h
  dsimp only at h
  rw [bind_eq_ok] at h
  obtain ⟨ct, hct, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨selArr, hselArr, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨sel, hsel, h⟩ := h
  rw [bind_eq_ok] at h
  obtain ⟨s, hfor, h⟩ := h
  have hTable : ∀ e ∈ arg.tableExpressions.toList, ∃ v,
      Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
    rw [bind_eq_ok] at hct
    obtain ⟨vs, hvs, _⟩ := hct
    have hF := mapExceptArray_ok_forall₂ hvs
    intro e he
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp he
    cases hget
    obtain ⟨hi2, hrel⟩ := forall₂_get hF i hi
    exact ⟨vs.toList[i], by simpa using hrel⟩
  have hSel : ∃ v, Expression.evaluate (Logup.evalCallbacks ae fe ie ch) arg.selector = .ok v := by
    have hF := mapExceptArray_ok_forall₂ hselArr
    have hmem : arg.selector ∈ (#[arg.selector] : Array (Expression (Fr p))).toList := by simp
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    obtain ⟨hi2, hrel⟩ := forall₂_get hF i hi
    exact ⟨selArr.toList[i], by simpa [hget] using hrel⟩
  have hLoop : ∀ p ∈ arg.inputExpressionChunks.toList.zip ev.helperEvals.toList,
      ∀ input ∈ p.1.toList, ∀ e ∈ input, ∃ v,
      Expression.evaluate (Logup.evalCallbacks ae fe ie ch) e = .ok v := by
    have hfor' : forIn (arg.inputExpressionChunks.toList.zip ev.helperEvals.toList)
        ((0 : Fr p), (#[] : Array (Fr p)))
        (fun x s => lkStepZS ae fe ie ch θ β zeroSafePartials x s) = .ok s := by
      simpa [lkStepZS] using hfor
    exact forIn_lkStepZS_eval_inputs ae fe ie ch θ β zeroSafePartials
      (arg.inputExpressionChunks.toList.zip ev.helperEvals.toList) (0, #[]) s hfor'
  intro e hcases
  rcases hcases with rfl | hmem | ⟨p, hp, es, hes, he⟩
  · exact hSel
  · exact hTable e (Array.mem_toList_iff.mpr hmem)
  · exact hLoop p hp es (Array.mem_toList_iff.mpr hes) e he

/-- Trimming the chunks does not change the zero-safe lookup identity call. -/
theorem lookupExpressionsVia_zeroSafe_trim (ev : Logup.Evals (Fr p)) (l0 lLast lBlind theta beta : Fr p)
    (arg : LogupChunkedArgument (Fr p)) (ae fe ie ch : Array (Fr p)) :
    lookupExpressionsVia zeroSafePartials ev l0 lLast lBlind theta beta
        (lookupArgTrim arg ev.helperEvals.toList) ae fe ie ch =
      lookupExpressionsVia zeroSafePartials ev l0 lLast lBlind theta beta arg ae fe ie ch := by
  unfold lookupExpressionsVia lookupArgTrim
  simp only [List.toList_toArray]
  rw [map_fst_zip_zip]

/-- **The own lookup values are the Reference's (zero-safe partial products).**  Same as
    `lookup_ok` but for `lookupExpressionsVia zeroSafePartials`, without any denominator
    condition. -/
theorem lookup_ok_zeroSafe (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (θ β : Fr p) (arg : LogupChunkedArgument (Fr p)) (ev : Logup.Evals (Fr p))
    (ev' : Fr p × List (Fr p) × Fr p × Fr p)
    (hev : ev = ⟨ev'.1, ev'.2.1.toArray, ev'.2.2.1, ev'.2.2.2⟩)
    (es : Array (Fr p))
    (h : lookupExpressionsVia zeroSafePartials ev tri.l0 tri.lLast tri.lBlind θ β arg
      ae fe ie ch = .ok es) :
    Formulas.lookupValues ae fe ie ch tri θ β arg ev' = some es.toList := by
  let a : IdIn (Fr p) :=
    { advice := ae, fixed := fe, inst := ie, chal := ch,
      sigma := #[], sets := #[], lookups := #[], trash := #[],
      theta := θ, beta := β, gamma := 0, tau := 0, x := 0,
      l0 := tri.l0, lLast := tri.lLast, lBlind := tri.lBlind }
  let l' := lookupArgTrim arg ev.helperEvals.toList
  have hE := lookupExpressionsVia_eval_ok ae fe ie ch θ β tri.l0 tri.lLast tri.lBlind
    arg ev es h
  have hv : ∀ e : Expression (Fr p),
      (e = arg.selector ∨ e ∈ arg.tableExpressions ∨
        ∃ p ∈ arg.inputExpressionChunks.toList.zip ev.helperEvals.toList,
          ∃ es ∈ p.1, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e
        = .ok (exprT a e) := by
    intro e he
    obtain ⟨v, hv_e⟩ := hE e he
    have htr := exprT_eq_of_logup_ok a hv_e
    rw [htr]
    simpa [a] using hv_e
  have hv_trim : ∀ e : Expression (Fr p),
      (e = l'.selector ∨ e ∈ l'.tableExpressions ∨
        ∃ c ∈ l'.inputExpressionChunks, ∃ es ∈ c, e ∈ es) →
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e
        = .ok (exprT a e) := by
    intro e he
    apply hv e
    rcases he with h | h | ⟨c, hc, es, hes, e_mem⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · right; right
      have hcL : c ∈ l'.inputExpressionChunks.toList := Array.mem_toList_iff.mpr hc
      have hmap : l'.inputExpressionChunks.toList =
          (arg.inputExpressionChunks.toList.zip ev.helperEvals.toList).map Prod.fst := by
        simp [l', lookupArgTrim]
      rw [hmap] at hcL
      obtain ⟨p, hp, hp_eq⟩ := List.mem_map.mp hcL
      exact ⟨p, hp, es, by rw [hp_eq]; exact hes, e_mem⟩
  have htrim : lookupExpressionsVia zeroSafePartials ev tri.l0 tri.lLast tri.lBlind θ β
      (lookupArgTrim arg ev.helperEvals.toList) ae fe ie ch = .ok es := by
    rw [lookupExpressionsVia_zeroSafe_trim]
    exact h
  have hres' : es.toList = lookupVals a ev l' := by
    have hrun := lookupVia_run (zeroSafePartials_like (q := p) (.panic "")) (a := a)
      (ev := ev) hv_trim
    dsimp only [a] at hrun
    rw [htrim] at hrun
    exact hrun.1
  have hres : es.toList = lookupVals a ev arg := by
    change es.toList = lookupVals a ev (lookupArgTrim arg ev.helperEvals.toList) at hres'
    rwa [lookupVals_trim a ev arg] at hres'
  have htable : Formulas.compress a.advice a.fixed a.inst a.chal a.theta
      arg.tableExpressions.toList = some (compT a a.theta arg.tableExpressions) := by
    apply compress_eq_compT a
    intro e he
    exact hv e (Or.inr (Or.inl he))
  have hsel : Formulas.evalE a.advice a.fixed a.inst a.chal arg.selector =
      some (exprT a arg.selector) := by
    have h0 := hv arg.selector (Or.inl rfl)
    exact evalE_of_ok (shape_logup a.advice a.fixed a.inst a.chal) h0
  let densList := (arg.inputExpressionChunks.toList.zip ev.helperEvals.toList).map
    fun p => densT a p.1
  have hden := lookupDenominators_eq_densT a arg ev hv
  have hhl : ev.helperEvals.toList = ev'.2.1 := by simp [hev]
  have hden' : Formulas.lookupDenominators ae fe ie ch θ β arg ev'.2.1 = some densList := by
    rw [← hhl]
    simpa [a] using hden
  have hval_eq : Formulas.lookupValues ae fe ie ch tri θ β arg ev' =
      some (lookupVals a ev arg) := by
    unfold Formulas.lookupValues
    dsimp only
    rw [show Formulas.compress a.advice a.fixed a.inst a.chal a.theta
        arg.tableExpressions.toList = some (compT a a.theta arg.tableExpressions) from htable]
    rw [hsel]
    rw [show Formulas.lookupDenominators a.advice a.fixed a.inst a.chal a.theta a.beta arg ev'.2.1
        = some densList from by simpa [a] using hden']
    simp
    unfold lookupVals
    simp only [hev]
    have hdensDef : densList = (arg.inputExpressionChunks.toList.zip ev'.2.1).map
        fun p => densT a p.1 := by
      simp [densList, hhl]
    rw [hdensDef]
    let pairs := arg.inputExpressionChunks.toList.zip ev'.2.1
    have hzipL : ev'.2.1.zip (pairs.map fun p => densT a p.1) =
        pairs.map fun p => (p.2, densT a p.1) :=
      zip_snd_dens_of_pairs (arg.inputExpressionChunks.toList) ev'.2.1
        (fun c => densT a c)
    rw [hzipL]
    simp only [List.map_map, Function.comp_def]
    have hmid : List.map (fun p : Array (Array (Expression (Fr p))) × Fr p =>
          p.2 * (densT a p.1).prod -
            (List.map (fun j => ((densT a p.1).eraseIdx j).prod)
              (List.range (densT a p.1).length)).sum) pairs =
        List.map (fun c : Array (Array (Expression (Fr p))) × Fr p =>
          c.2 * (densT a c.1).prod - othersSum (densT a c.1)) pairs := by
      apply List.map_congr_left
      intro p _
      rw [sum_eraseIdx_eq_othersSum (densT a p.1)]
    rw [hmid]
    simp [a, pairs, List.map_map, Function.comp_def]
  rw [hval_eq, hres]


/-- **All zero-safe lookups**: the Reference's zero-safe identity fold over the lookups gives
    the own `lookupValues` walk with the same flattened values. -/
theorem lookups_ok_zeroSafe (ae fe ie ch : Array (Fr p)) (tri : LagrangeTriple (Fr p))
    (θ β : Fr p)
    (pairs : List ((Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p)))
    (ls : Array (Option ℕ × Fr p))
    (h : ((pairs.map fun q =>
        ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2))).foldlM
        (init := #[]) (fun acc pair => do
          let es ← lookupExpressionsVia zeroSafePartials pair.1 tri.l0 tri.lLast tri.lBlind
            θ β pair.2 ae fe ie ch
          pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) = .ok ls) :
    ∃ lk, pairs.mapM (fun q => Formulas.lookupValues ae fe ie ch tri θ β q.2 q.1) = some lk ∧
      ls.toList = lk.flatten.map (none, ·) := by
  let K := fun q : (Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p) =>
    ((⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p)), q.2)
  have H : ∀ (pairs : List ((Fr p × List (Fr p) × Fr p × Fr p) × LogupChunkedArgument (Fr p)))
      (acc res : Array (Option ℕ × Fr p)),
      List.foldlM (fun acc pair => do
          let es ← lookupExpressionsVia zeroSafePartials pair.1 tri.l0 tri.lLast tri.lBlind
            θ β pair.2 ae fe ie ch
          pure (acc ++ (es.map fun e => ((none : Option ℕ), e)))) acc (pairs.map K) = .ok res →
      ∃ lk, pairs.mapM (fun q => Formulas.lookupValues ae fe ie ch tri θ β q.2 q.1) = some lk ∧
        res.toList = acc.toList ++ lk.flatten.map (none, ·) := by
    intro pairs
    induction pairs with
    | nil =>
      intro acc res h
      simp only [List.map_nil, List.foldlM_nil, pure_eq_ok] at h
      subst h
      exact ⟨[], by simp [List.mapM_nil], by simp⟩
    | cons q rest ih =>
      intro acc res h
      simp only [List.map_cons] at h
      rw [List.foldlM_cons] at h
      obtain ⟨acc', hstep, hrest⟩ := bind_eq_ok.1 h
      obtain ⟨es, hes, hpure⟩ := bind_eq_ok.1 hstep
      rw [pure_eq_ok] at hpure
      subst acc'
      have hval := lookup_ok_zeroSafe ae fe ie ch tri θ β q.2
        (⟨q.1.1, q.1.2.1.toArray, q.1.2.2.1, q.1.2.2.2⟩ : Logup.Evals (Fr p))
        q.1 rfl es hes
      obtain ⟨lkRest, hlkRest, hresRest⟩ :=
        ih (acc ++ (es.map fun e => ((none : Option ℕ), e))) res hrest
      refine ⟨es.toList :: lkRest, ?_, ?_⟩
      · simp [List.mapM_cons, hval, hlkRest]
      · rw [hresRest]
        simp only [Array.toList_append, List.flatten_cons]
        rw [Array.toList_map, List.map_append, List.append_assoc]
  obtain ⟨lk, hlk, hres⟩ := H pairs #[] ls (by simpa [K] using h)
  exact ⟨lk, hlk, by simpa using hres⟩

end Midfall.Security.Abstract.RowIds
