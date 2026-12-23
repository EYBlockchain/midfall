import Midfall.Proofs.Coverage.Blocks.Opening
import Midfall.Proofs.Coverage.Sections.Lin
import Midfall.Proofs.Coverage.Sections.Opening.Names
import Midfall.Proofs.Coverage.Cursor

/-!
# Midfall.Proofs.Coverage.Sections.Opening.Kit: one rule for each form of statement of the section

## Purpose
The rules of `Triples.lean` in the form that the sub-blocks of the multi-open use, so that each
sub-block is a list of rule applications. Layer: coverage (SPEC §3, §11).

## Main definitions
* `cst ns K D`, `fst' ns K D`: the two forms of bound of the section, before its first unguarded
  call (all calls tested) and after it (`success` is 0 if a call has failed).
* `rK`: of the values, only that of `r` is known.

## Main statements
* `letR`, `asgR`, `storeE`, `storeData`, `copyE`: declarations, assignments, stores and copies.
* `ok_data`, `ok_vk`: loads of the two regions that are written before the section.
* `accInv`, `accRange`, `accZip` and their `Flat` forms: code built by a `map` over a list.
* `blockR`, `blockF`, `blockC`: blocks. `loopC`: the counted loop.
* `siR`: the call of `scalar_inv`. `flagR`: a guarded precompile call.

## Proof strategy
Each rule follows from the general one by weakening the state after the statement to the bound. The
bounds are lower bounds of the check's state (`SLe`), so a rule may forget values and slots.

## Assumptions
The layout is a main block's (`IsMain`) and its regions are in order (`MainMap.ok`), where a rule
speaks of `persD`.

## Not covered
Helpers that return early: the section calls `scalar_inv` only, which does not.

## References
`Midfall/Proofs/Coverage/Triples.lean`, `Sections/Lin.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-! ### The bounds -/

/-- A clean bound: no failed call is untested. -/
abbrev cst (ns : List String) (K : List (String × U256)) (D : DSet) : SState :=
  { ns := ns, K := K, D := D, clean := true, flags := [] }

/-- A bound in which `success` is 0 if a call has failed. -/
abbrev fst' (ns : List String) (K : List (String × U256)) (D : DSet) : SState :=
  { ns := ns, K := K, D := D, clean := false, flags := ["success"] }

/-- Of the values, only that of `r`. -/
abbrev rK : List (String × U256) := [("r", BitVec.ofNat 256 frMod)]

variable {C : Ctx} {m : MainMap} {fs : Option (List String)}

/-- One clean bound is below another: more values, more slots. -/
theorem sle_cst {L : Layout} {ns : List String} {K K' : List (String × U256)} {D D' : DSet}
    (hK : KLe K K') (hD : DLe L D D') : SLe L (cst ns K D) (cst ns K' D') :=
  ⟨rfl, hK, hD, Or.inl rfl⟩

/-- The value of `r` alone is below a list that knows it. -/
theorem kle_rK {K : List (String × U256)} (h : look K "r" = some (BitVec.ofNat 256 frMod)) :
    KLe rK K := by
  intro y v hy
  simp only [look_cons, look_nil] at hy
  split at hy
  · next e => subst e; rw [h]; exact hy
  · cases hy

/-- Setting another name keeps the value of `r`. -/
theorem kle_rK_kset {K : List (String × U256)} {x : String} (o : Option U256)
    (h : look K "r" = some (BitVec.ofNat 256 frMod)) (hx : x ≠ "r") : KLe rK (kset K x o) :=
  kle_rK (by rw [look_kset, ite_eq_right hx]; exact h)

/-! ### One statement -/

/-- `let x := e` from a clean bound. -/
theorem letC {ns : List String} {K K' : List (String × U256)} {D : DSet} {x : String} {e : AExpr}
    (he : e.ok C.L (cst ns K D) = true) (hx : x ∉ ns) (hf : C.L.varFree x = true)
    (hK : KLe K' (kset K x (e.stat K))) :
    Acc1 C fs (cst ns K D) (.letE x e) (cst (x :: ns) K' D) :=
  Acc1.letE_le he hx hf ⟨rfl, hK, DLe.refl _ _, Or.inl rfl⟩

/-- `x := e` from a clean bound. -/
theorem asgC {ns : List String} {K K' : List (String × U256)} {D : DSet} {x : String} {e : AExpr}
    (he : e.ok C.L (cst ns K D) = true) (hx : x ∈ ns) (hf : C.L.varFree x = true)
    (hK : KLe K' (kset K x (e.stat K))) :
    Acc1 C fs (cst ns K D) (.assign x e) (cst ns K' D) :=
  Acc1.assign_le he hx hf ⟨rfl, hK, DLe.refl _ _, Or.inl rfl⟩

/-- `let x := e` when only `r` is known, before and after. -/
theorem letR (h : IsMain C.L m) {ns : List String} {D : DSet} {x : String} {e : AExpr}
    (he : e.ok C.L (cst ns rK D) = true) (hx : x ∉ ns) (hr : "r" ∈ ns) (hv : x ≠ "vk") :
    Acc1 C fs (cst ns rK D) (.letE x e) (cst (x :: ns) rK D) :=
  letC he hx (h.varFree hv) (kle_rK_kset _ rfl fun e => hx (e ▸ hr))

/-- `x := e` when only `r` is known, before and after. -/
theorem asgR (h : IsMain C.L m) {ns : List String} {D : DSet} {x : String} {e : AExpr}
    (he : e.ok C.L (cst ns rK D) = true) (hx : x ∈ ns) (hr : x ≠ "r") (hv : x ≠ "vk") :
    Acc1 C fs (cst ns rK D) (.assign x e) (cst ns rK D) :=
  asgC he hx (h.varFree hv) (kle_rK_kset _ rfl hr)

/-- **`mstore` of any accepted expression** into `r[i]`, a slot of an ordinary region. -/
theorem storeE {T : SState} {r : RegionName} {i : Nat} {a e : AExpr} (hao : a.ok C.L T = true)
    (ha : a.stat T.K = some (BitVec.ofNat 256 (C.L.addr r i))) (hs : i < (C.L.region r).words)
    (hro : C.L.isRom r = false) (he : e.ok C.L T = true) :
    Acc1 C fs T (.store a r i e) (stPost C.L r i T) :=
  Acc1.store_le hao he (by simp [slotOk, hs]) hro ha (SLe.refl _ _)

/-- **`mcopy`** of `w` meaningful words into an ordinary region. -/
theorem copyE {T : SState} {r r' : RegionName} {i i' w : Nat} {dst src : AExpr}
    (hdo : dst.ok C.L T = true) (hd : dst.stat T.K = some (BitVec.ofNat 256 (C.L.addr r i)))
    (hso : src.ok C.L T = true) (hs : src.stat T.K = some (BitVec.ofNat 256 (C.L.addr r' i')))
    (hw : i + w ≤ (C.L.region r).words) (hw' : i' + w ≤ (C.L.region r').words)
    (hro : C.L.isRom r = false) (hD : ∀ k < w, T.D.has C.L r' (i' + k) = true) :
    Acc1 C fs T (.copyM dst r i src r' i' w) { T with D := T.D.write C.L r i w } := by
  refine Acc1.of_check ⟨⟨some { T with D := T.D.write C.L r i w }, none⟩, ?_, rfl, SLe.refl _ _⟩
  have hD' : ∀ k, k < w → T.D.has C.L r' (i' + k) = true := hD
  simp only [ACode.check]
  rw [ite_eq_right (by simp [hdo, hso]), ite_eq_right (by simp [hw, hw', hro]),
    ite_eq_right (by simpa using hD'), ite_eq_left ⟨hd, hs⟩]

/-- `mstore` into the region `data`, when the slots are those of `persD`: they stay so. -/
theorem storeData (h : IsMain C.L m) (hm : m.ok = true) {ns : List String}
    {K : List (String × U256)} {sel cl : Bool} {F : List String} {i : Nat} {a e : AExpr}
    (hao : a.ok C.L { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } = true)
    (ha : a.stat K = some (BitVec.ofNat 256 (C.L.addr .data i)))
    (hs : i < (C.L.region .data).words)
    (he : e.ok C.L { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } = true) :
    Acc1 C fs { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F }
      (.store a .data i e)
      { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F } :=
  Acc1.weaken (storeE hao ha hs (h.isRom (by decide)) he)
    ⟨rfl, KLe.refl _, persD_write h hm (DLe.refl _ _) _ _ _ (Or.inl ⟨rfl, hs⟩),
      FLe.congr (FLe.refl { ns := ns, K := K, D := persD C.L sel, clean := cl, flags := F }) rfl rfl
        rfl rfl⟩

/-- A load of a word of `data` at its address is accepted, in every bound above `persD`. -/
theorem ok_data (h : IsMain C.L m) (hm : m.ok = true) {S : SState} {sel : Bool}
    (hD : DLe C.L (persD C.L sel) S.D) {a : AExpr} {i : Nat} (hao : a.ok C.L S = true)
    (ha : a.stat S.K = some (BitVec.ofNat 256 (C.L.addr .data i)))
    (hi : i < (C.L.region .data).words) : (AExpr.load a .data i).ok C.L S = true := by
  simp [AExpr.ok, hao, ha, slotOk, hi, hD _ _ (persD_data h hm sel hi)]

/-- A load of a word of the payload at its address is accepted, in every bound above `persD`. -/
theorem ok_vk (h : IsMain C.L m) (hm : m.ok = true) {S : SState} {sel : Bool}
    (hD : DLe C.L (persD C.L sel) S.D) {a : AExpr} {i : Nat} (hao : a.ok C.L S = true)
    (ha : a.stat S.K = some (BitVec.ofNat 256 (C.L.addr .vk i)))
    (hi : i < (C.L.region .vk).words) : (AExpr.load a .vk i).ok C.L S = true := by
  simp [AExpr.ok, hao, ha, slotOk, hi, hD _ _ (persD_vk h hm sel hi)]

/-- **Words written one group after another**: writing the first `a` words of a region and then the
    next `b` makes the first `a + b` meaningful. -/
theorem dle_write (L : Layout) (D : DSet) (r : RegionName) (a b : Nat) :
    DLe L (D.write L r 0 (a + b)) ((D.write L r 0 a).write L r a b) := by
  intro q i h
  rw [DSet.has_write_iff] at h ⊢
  rw [DSet.has_write_iff]
  rcases h with ⟨rfl, -, h⟩ | ⟨h1, h2⟩
  · by_cases hi : a ≤ i
    · exact Or.inl ⟨rfl, hi, by omega⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, by omega, by omega⟩, by omega⟩
  · exact Or.inr ⟨Or.inr ⟨h1, by omega⟩, by omega⟩

/-! ### Lists -/

/-- A list of builders' statements, each of which keeps the bound. -/
theorem accInv {S : SState} : ∀ (xs : List PCode), (∀ x ∈ xs, Acc1 C fs S x.toACode S) →
    Acc C fs S (toACodeL xs) S
  | [], _ => Acc.nil (SLe.refl _ _)
  | x :: xs, h => Acc.cons (h x List.mem_cons_self)
      (accInv xs fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Groups of statements, each of which keeps the bound. -/
theorem accInvFlat {α : Type} {S : SState} (f : α → List PCode) :
    ∀ (l : List α), (∀ a ∈ l, Acc C fs S (toACodeL (f a)) S) →
      Acc C fs S (toACodeL (l.flatMap f)) S
  | [], _ => Acc.nil (SLe.refl _ _)
  | a :: l, h => by
      rw [List.flatMap_cons, toACodeL_append]
      exact Acc.append (h a List.mem_cons_self)
        (accInvFlat f l fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Two pieces of builders' code, one after the other. -/
theorem accApp {S T1 T2 : SState} {xs ys : List PCode} (h1 : Acc C fs S (toACodeL xs) T1)
    (h2 : Acc C fs T1 (toACodeL ys) T2) : Acc C fs S (toACodeL (xs ++ ys)) T2 := by
  rw [toACodeL_append]; exact Acc.append h1 h2

/-- One statement alone. -/
theorem accOne {S T : SState} {x : ACode} (h : Acc1 C fs S x T) : Acc C fs S [x] T :=
  Acc.cons h (Acc.nil (SLe.refl _ _))

/-- One statement for each number below `n`: the bound is a function of the number. -/
theorem accRange (g : Nat → PCode) (T : Nat → SState) (n : Nat)
    (h : ∀ k < n, Acc1 C fs (T k) (g k).toACode (T (k + 1))) :
    Acc C fs (T 0) (toACodeL ((List.range n).map g)) (T n) := by
  rw [toACodeL_map]; exact Acc.rangeMap (fun k => (g k).toACode) T n h

/-- A group of statements for each number below `n`. -/
theorem accRangeFlat (g : Nat → List PCode) (T : Nat → SState) (n : Nat)
    (h : ∀ k < n, Acc C fs (T k) (toACodeL (g k)) (T (k + 1))) :
    Acc C fs (T 0) (toACodeL ((List.range n).flatMap g)) (T n) := by
  rw [toACodeL_flatMap]; exact Acc.rangeFlat (fun k => toACodeL (g k)) T n h

/-- **A block that ends clean**: its names go, and of the values only `r` is kept. -/
theorem blockR {ns ns' : List String} {K K' : List (String × U256)} {D D' D'' : DSet}
    {b : List ACode} (h : Acc C fs (cst ns K D) b (cst ns' K' D')) (xs : List String)
    (hns : ns' = xs ++ ns) (hr : "r" ∈ ns)
    (hK : look K' "r" = some (BitVec.ofNat 256 frMod)) (hD : DLe C.L D'' D') :
    Acc1 C fs (cst ns K D) (.block b) (cst ns rK D'') := by
  subst hns
  refine Acc1.weaken (Acc1.block h (exitTo_cons (xs := xs) rfl)) (sle_cst ?_ hD)
  exact kle_rK (by rw [look_scopeK, ite_eq_left hr]; exact hK)

/-- **A block that ends with `success` untested.** -/
theorem blockF {S : SState} {ns ns' : List String} {K' : List (String × U256)} {D' D'' : DSet}
    {b : List ACode} (h : Acc C fs S b (fst' ns' K' D')) (hS : S.ns = ns) (xs : List String)
    (hns : ns' = xs ++ ns) (hr : "r" ∈ ns) (hs : "success" ∈ ns)
    (hK : look K' "r" = some (BitVec.ofNat 256 frMod)) (hD : DLe C.L D'' D') :
    Acc1 C fs S (.block b) (fst' ns rK D'') := by
  subst hns hS
  refine Acc1.weaken (Acc1.block h (exitTo_cons (xs := xs) rfl)) ⟨rfl, ?_, hD, ?_⟩
  · exact kle_rK (by rw [look_scopeK, ite_eq_left hr]; exact hK)
  · exact Or.inr ⟨rfl, by simp [scopeF, hs]⟩

/-- **One statement for each entry of a list, with its position**: the bound is a function of the
    position. Hypothesis: the statement of entry `e` at position `k` goes from `T k` to
    `T (k + 1)`. -/
theorem accZip {α : Type} (g : α × Nat → PCode) (T : Nat → SState) :
    ∀ (l : List α) (s : Nat),
      (∀ k e, l[k]? = some e → Acc1 C fs (T (s + k)) (g (e, s + k)).toACode (T (s + k + 1))) →
      Acc C fs (T s) (toACodeL ((l.zipIdx s).map g)) (T (s + l.length))
  | [], s, _ => Acc.nil (SLe.refl _ _)
  | a :: l, s, h => by
      rw [List.zipIdx_cons, List.map_cons, List.length_cons]
      refine Acc.cons (h 0 a rfl) ?_
      have := accZip g T l (s + 1) fun k e he => by
        have := h (k + 1) e (by simpa using he)
        rwa [show s + (k + 1) = s + 1 + k by omega] at this
      rwa [show s + 1 + l.length = s + (l.length + 1) by omega] at this

/-- `accZip` for groups of statements. -/
theorem accZipFlat {α : Type} (g : α × Nat → List PCode) (T : Nat → SState) :
    ∀ (l : List α) (s : Nat),
      (∀ k e, l[k]? = some e → Acc C fs (T (s + k)) (toACodeL (g (e, s + k))) (T (s + k + 1))) →
      Acc C fs (T s) (toACodeL ((l.zipIdx s).flatMap g)) (T (s + l.length))
  | [], s, _ => Acc.nil (SLe.refl _ _)
  | a :: l, s, h => by
      rw [List.zipIdx_cons, List.flatMap_cons, List.length_cons]
      refine accApp (h 0 a rfl) ?_
      have := accZipFlat g T l (s + 1) fun k e he => by
        have := h (k + 1) e (by simpa using he)
        rwa [show s + (k + 1) = s + 1 + k by omega] at this
      rwa [show s + 1 + l.length = s + (l.length + 1) by omega] at this

/-- An entry of a list with positions is the list's entry at that position. -/
theorem zip_mem {α : Type} {l : List α} {e : α} {k : Nat} (h : (e, k) ∈ l.zipIdx) :
    l[k]? = some e := by
  have := List.mem_zipIdx_iff_getElem?.mp h; simpa using this

/-! ### A counted loop -/

/-- A block from a clean bound back to a clean bound on the same scope, when the values kept are
    those of names of the scope. -/
theorem blockC {ns : List String} {K K' : List (String × U256)} {D D' : DSet} {b : List ACode}
    (xs : List String) (h : Acc C fs (cst ns K D) b (cst (xs ++ ns) K' D'))
    (hK : ∀ p ∈ K', p.1 ∈ ns) : Acc1 C fs (cst ns K D) (.block b) (cst ns K' D') := by
  refine Acc1.weaken (Acc1.block h (exitTo_cons (xs := xs) rfl)) (sle_cst ?_ (DLe.refl _ _))
  exact kle_scopeK hK

/-- **The counted loop** `for { let i := a } lt(i, b) { i := add(i, 1) } { … }` with `b = a + n`,
    from clean bounds. `K j` are the known values at the head of iteration `j`, the counter's
    aside; the body of iteration `j` takes them to `K (j + 1)`.

    Hypotheses: the counter is fresh and not the key's address variable (`hi`, `hf`), and `K` says
    nothing of it (`hKi`); `K` is about names around the loop (`hKs`); all bodies print the same
    text (`herase`); the bound of the counter fits (`hb`, `hlt`); and `hbody`. -/
theorem loopC {ns : List String} {i : String} {a b n : Nat} {D : DSet}
    {body : Nat → List ACode} (K : Nat → List (String × U256)) (hb : b = a + n) (hlt : b < 2 ^ 32)
    (hi : i ∉ ns) (hf : C.L.varFree i = true) (hKs : ∀ j, ∀ p ∈ K j, p.1 ∈ ns)
    (herase : ∀ j, emitL (body j) = emitL (body 0))
    (hbody : ∀ j < n, Acc1 C fs (cst (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K j) D)
      (.block (body j)) (cst (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K (j + 1)) D)) :
    Acc1 C fs (cst ns (K 0) D)
      (.forN n [.letE i (.lit a)] (.op2 .lt (.var i) (.lit b))
        (fun _ => [.assign i (.op2 .add (.var i) (.lit 1))]) body) (cst ns (K n) D) := by
  -- Strategy: `Acc1.forN` with the counter's value added to `K j`.
  subst hb
  have hcond : ∀ j, j ≤ n → (AExpr.op2 .lt (.var i) (.lit (a + n))).stat
      ((i, BitVec.ofNat 256 (a + j)) :: K j) = some (b2w (decide (a + j < a + n))) := by
    intro j hj
    have hv : (AExpr.var i).stat ((i, BitVec.ofNat 256 (a + j)) :: K j) =
        some (BitVec.ofNat 256 (a + j)) := by simp [AExpr.stat, look_cons]
    simp only [AExpr.stat] at hv ⊢
    rw [hv]
    simp only
    rw [lt_eval_ofNat (a + j) (a + n) (by omega) (by omega)]
  refine Acc1.weaken (Acc1.forN
    (fun j => cst (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K j) D)
    (fun j => cst (i :: ns) ((i, BitVec.ofNat 256 (a + j)) :: K (j + 1)) D) ?_ ?_ ?_ ?_
    hbody ?_ (exitTo_cons (xs := [i]) rfl)) ?_
  · intro j
    rw [herase j]
    simp only [stmtsBeq_refl, Bool.and_self]
  · exact accOne (letC rfl hi hf (by simpa [AExpr.stat] using kle_front rfl))
  · intro j hj
    exact ⟨by simp [AExpr.ok], _, hcond j (Nat.le_of_lt hj), by simp [hj, b2w]⟩
  · exact ⟨by simp [AExpr.ok], by simpa [b2w] using hcond n (Nat.le_refl n)⟩
  · intro j _
    refine blockC [] (accOne (asgC (by simp [AExpr.ok]) List.mem_cons_self hf ?_)) ?_
    · intro x v hx
      rw [look_kset]
      simp only [look_cons] at hx ⊢
      by_cases e : i = x
      · subst e
        simp [AExpr.stat, look_cons, Op2.eval] at hx ⊢
        rw [← hx, ← Nat.add_assoc, BitVec.ofNat_add (a + j) 1]
      · rw [ite_eq_right e] at hx ⊢; rw [ite_eq_right e]; exact hx
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hKs _ _ hp)
  · refine sle_cst (fun x v hx => ?_) (DLe.refl _ _)
    have hx' : x ∈ ns := hKs n _ (look_mem hx)
    have hxi : i ≠ x := fun e => hi (e ▸ hx')
    simp only [look_scopeK, hx', ite_true, look_cons, hxi, ite_false]
    exact hx

/-! ### Calls -/

/-- **`let y := scalar_inv(x)`** in the table of the main block: the frame is scratch below the
    payload, so the slots of `persD` stay. -/
theorem siR (h : IsMain C.L m) (hm : m.ok = true) {A s : Nat} (hA : A = m.frame)
    (hF : C.F.lookup "scalar_inv" = some (scalarInvPF A 0).sig.2) {ns : List String} {sel : Bool}
    {y x : String} (hx : x ∈ ns) (hy : y ∉ ns) (hr : "r" ∈ ns) (hxr : x ≠ "r") (hyv : y ≠ "vk") :
    Acc1 C fs (cst ns rK (persD C.L sel)) (siCallPC y x s A).toACode
      (cst (y :: ns) rK (persD C.L sel)) := by
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp hm
  have h1 := (si_triple C.L y x s fs (lb ns rK (persD C.L sel))
    ⟨hyv, hx, hy, by rw [h.fr, hA], by rw [h.fr], h.romNamed⟩).clean (si_noFlag y x s A)
  have h2 : Acc1 ⟨C.L, C.F⟩ fs _ _ _ := h1.ext (FSub.single hF)
  refine Acc1.weaken h2 (sle_cst (kle_rK ?_) ?_)
  · simp only [siPost, look_kset]
    rw [ite_eq_right (by rintro rfl; exact hy hr), ite_eq_right hxr]
    rfl
  · exact persD_write h hm (DLe.refl _ _) _ _ _ (Or.inr (Or.inr (Or.inl (by
      simp only [Layout.addr, h.fr, h.vk]; omega))))

/-- **What the check asks of a precompile call** (`Midfall.Ir.ioOk`), when the printed input length
    is a literal: both addresses are those of their slots, the words are inside their regions and
    meaningful, and the output region may be written. -/
theorem io_ok {L : Layout} {T : SState} {io : PCallIO} (hl : io.inL = none)
    (hi : io.inE.toAExpr.ok L T = true) (ho : io.outE.toAExpr.ok L T = true)
    (hia : io.inE.toAExpr.stat T.K = some (BitVec.ofNat 256 (L.addr io.inR io.inI)))
    (hoa : io.outE.toAExpr.stat T.K = some (BitVec.ofNat 256 (L.addr io.outR io.outI)))
    (hiw : io.inI + io.inW ≤ (L.region io.inR).words)
    (how : io.outI + io.outW ≤ (L.region io.outR).words)
    (hD : ∀ j < io.inW, T.D.has L io.inR (io.inI + j) = true)
    (hD' : ∀ j < io.outW, T.D.has L io.outR (io.outI + j) = true)
    (hro : L.isRom io.outR = false) : ioOk L T io.toCallIO = true := by
  have hlen : io.toCallIO.lenE = .lit (32 * io.inW) := by
    simp [CallIO.lenE, PCallIO.toCallIO, hl]
  simp only [ioOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.not_eq_true', hlen]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hi, ho⟩, hia⟩, hoa⟩, hiw⟩, how⟩, hD⟩, hD'⟩, hro⟩, rfl⟩, rfl⟩

/-- **A guarded flag call** (`flagCallIfPC`), from a clean bound or from one where `success` is 0
    if a call has failed: `success` is 0 afterwards if a call has failed. The slots `D'` are
    meaningful whether the call is made or skipped. -/
theorem flagR (h : IsMain C.L m) {ns : List String} {D D' : DSet} {cl : Bool} {F : List String}
    {s : Nat} {io : PCallIO} (hc : cl = true ∨ "success" ∈ F) (hs : "success" ∈ ns)
    (hr : "r" ∈ ns)
    (hio : ioOk C.L { ns := ns, K := rK, D := D, clean := cl, flags := F } io.toCallIO = true)
    (hD : DLe C.L D' D)
    (hD' : DLe C.L D' (D.write C.L io.outR io.outI io.outW)) :
    Acc1 C fs { ns := ns, K := rK, D := D, clean := cl, flags := F }
      (flagCallIfPC "success" s io).toACode (fst' ns rK D') := by
  -- the body starts clean
  have hb : bodyS { ns := ns, K := rK, D := D, clean := cl, flags := F } (.var "success") =
    { ns := ns, K := rK, D := D, clean := true, flags := F } := by
    unfold bodyS
    rcases hc with rfl | hc
    · split <;> rfl
    · simp [isFlagE, hc]
  have hle : SLe C.L { ns := ns, K := rK, D := D, clean := cl, flags := F }
    { ns := ns, K := rK, D := D, clean := true, flags := F } :=
    ⟨rfl, KLe.refl _, DLe.refl _ _, Or.inl rfl⟩
  have hio' : ioOk C.L { ns := ns, K := rK, D := D, clean := true, flags := F } io.toCallIO =
    true := ioOk_mono hle _ hio
  have hbody : checkL C fs { ns := ns, K := rK, D := D, clean := true, flags := F } 0
    [ACode.callFlag s "success" io.toCallIO] =
      .ok
        ⟨some
          { ns := ns, K := kset rK "success" none, D := io.toCallIO.after C.L D, clean := false,
            flags := ["success"] },
        none⟩ := by
    simp [checkL, ACode.check, hs, h.varFree (y := "success") (by decide), hio', atE, bindE,
      joinO]
  refine Acc1.of_check ⟨⟨some
    { ns := ns, K := kjoin rK (scopeK ns (kset rK "success" none)),
      D := D.join (io.toCallIO.after C.L D), clean := false,
      flags := fjoin { ns := ns, K := rK, D := D, clean := cl, flags := F }
        { ns := ns, K := scopeK ns (kset rK "success" none), D := io.toCallIO.after C.L D,
          clean := false, flags := scopeF ns ["success"] } }, none⟩, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · simp only [flagCallIfPC, PCode.toACode, toACodeL, PExpr.toAExpr, ACode.check]
    rw [ite_eq_right (by simp [AExpr.ok, hs]),
      show (AExpr.var "success").stat rK = none by simp [AExpr.stat, look_cons], hb]
    dsimp only
    rw [hbody]
    simp only [bindE_ok_eq, exitBlock, exitTo_mk, Except.map, skipS, skipClean, joinO, joinS,
      ite_true, Bool.false_eq_true, ite_false, Bool.and_false]
  · exact kle_rK (look_kjoin_iff.mpr ⟨rfl, by
      rw [look_scopeK, ite_eq_left hr, look_kset]; rfl⟩)
  · intro q j hq
    rw [DSet.has_join, hD q j hq]
    exact hD' q j hq
  · refine Or.inr ⟨rfl, fun y hy => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    subst hy
    rcases hc with rfl | hc
    · simp [fjoin, scopeF, hs]
    · unfold fjoin
      split
      · simp [scopeF, hs]
      · simp [scopeF, hs, hc]

end Midfall.Proofs.Coverage.Open
