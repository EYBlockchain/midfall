import MidfallSecurity.Abstract.Run
import Midfall.Proofs.Domain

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
  package's `perm_left` (`Proofs/Algebra/Stages/Quotient/PermRef.lean`). Copied, not imported, to
  keep layer A off the polynomial imports of layer B and the plan imports of the main package.
* What it does not do: say anything when the Reference fails; tie the arrays to the proof (the
  hypotheses of `identities_eq` do that).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract.RowIds

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract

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

end Midfall.Security.Abstract.RowIds
