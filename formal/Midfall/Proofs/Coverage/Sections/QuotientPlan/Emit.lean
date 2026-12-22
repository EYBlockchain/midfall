import Midfall.Proofs.Coverage.Sections.QuotientPlan.Blocks
import Midfall.Gen.Plan.Quotient.Fuse

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Emit: moved instructions and operands

## Purpose
Defines the moved instruction and the relation `Up` between two emitters, and shows that the
operands of the fused instruction `modarith7` move along. Layer: coverage (SPEC §3, §11).

## Main definitions
* `MA7.up`, `QInstr.up`, `CInstr.up`: an instruction, `d` bytes higher.
* `Up d E E'`: for every table of constants, `E'` gives the moved code of `E`, the same table, or
  the same error.
* `Fused.up`: the operands of `modarith7`, moved.

## Main statements
* `takeBlocks_up`, `spreadAll_up`, `accepted_up`, `fuseSum_up`, `fuse_up`.

## Proof strategy
The greedy loop takes the same block in each round, so what it leaves is moved too; it must also
still fit (`findBlockF_rest`: what is left are terms of the list). The limits count operands.

## Assumptions
`Fits d` for the words of the expression.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Quotient/Modarith.lean` (the Rust lines are in its docstrings).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Quotient
open Midfall.Halo2 (frWord)

/-! ### Instructions that are moved -/

/-- A pair (constant, address), the address `d` bytes higher. -/
def upK (d : Nat) (t : Nat × Nat) : Nat × Nat := (t.1, t.2 + d)

/-- The operands of `modarith7`, moved. -/
def _root_.Midfall.Ir.Qvm.MA7.up (d : Nat) (m : MA7) : MA7 where
  cond := m.cond.map (· + d)
  seed := m.seed
  lin := m.lin.map (·.map (upK d))
  rows := m.rows.map fun r => (r.1 + d, r.2.map (upK d))
  pairs := m.pairs.map fun r => (r.1 + d, r.2.1 + d, r.2.2)
  mems := m.mems.map (upK d)
  prods := m.prods.map fun t => (t.1, upP d t.2)

/-- An instruction of the interpreter, moved. -/
def _root_.Midfall.Ir.Qvm.QInstr.up (d : Nat) : QInstr → QInstr
  | .pushMem q => .pushMem (q + d)
  | .addMemU16 q => .addMemU16 (q + d)
  | .mulMemU16 q => .mulMemU16 (q + d)
  | .addConstMem q c => .addConstMem (q + d) c
  | .addProd l r => .addProd (l + d) (r + d)
  | .runProdConst ts => .runProdConst (ts.map fun t => (t.1 + d, t.2.1 + d, t.2.2))
  | .lin7 ts => .lin7 (ts.map (upK d))
  | .modarith7 m => .modarith7 (m.up d)
  | i => i

/-- An instruction of the compiler, moved: every address `d` bytes higher, the rest as it is. -/
def _root_.Midfall.Gen.Quotient.CInstr.up (d : Nat) : CInstr → CInstr
  | .base i => .base (i.up d)
  | .pushMemU32 q => .pushMemU32 (q + d)
  | .addProdConst l r c => .addProdConst (l + d) (r + d) c
  | .runConstMem ts => .runConstMem (ts.map fun t => (t.1 + d, t.2))
  | .row7 l ts => .row7 (l + d) (ts.map (upK d))
  | .pair7 l r cs => .pair7 (l + d) (r + d) cs
  | .affineSum ls ps => .affineSum (ls.map fun t => (t.1 + d, t.2))
      (ps.map fun t => (t.1 + d, t.2.1 + d, t.2.2))
  | i => i

/-- What an emitter returns, moved: the code, and the same table. -/
def upC (d : Nat) (r : List CInstr × List U256) : List CInstr × List U256 :=
  (r.1.map (CInstr.up d), r.2)

/-- **The emitter `E'` is `E` with moved addresses.** -/
def Up (d : Nat) (E E' : CEmitter) : Prop := ∀ T, E' T = (E T).map (upC d)

section
variable {p : ℕ} {d : Nat}

/-! ### The operands of `modarith7` -/

/-- The operands of `modarith7` with scalars, moved. -/
def _root_.Midfall.Gen.Quotient.Fused.up (d : Nat) (m : Fused p) : Fused p :=
  ⟨m.cond.map (· + d), m.seed, m.blocks.map (Block.up d), reKey (· + d) m.mems,
    reKey (upP d) m.prods⟩

/-- The linear blocks of the moved operands are the moved blocks. -/
theorem lin_up (m : Fused p) : (m.up d).lin = m.lin.map (reKey (· + d)) := by
  simp only [Fused.lin, Fused.up, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun b _ => by cases b <;> rfl

/-- The rows of the moved operands are the moved rows. -/
theorem rows_up (m : Fused p) :
    (m.up d).rows = m.rows.map fun r => (r.1 + d, reKey (· + d) r.2) := by
  simp only [Fused.rows, Fused.up, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun b _ => by cases b <;> rfl

/-- The products of vectors of the moved operands are the moved products. -/
theorem pairs_up (m : Fused p) :
    (m.up d).pairs = m.pairs.map fun r => (r.1 + d, r.2.1 + d, r.2.2) := by
  simp only [Fused.pairs, Fused.up, List.filterMap_map, List.map_filterMap]
  exact List.filterMap_congr fun b _ => by cases b <;> rfl

/-- The condition word of a product, and the other factor, are recognised after moving. -/
theorem condSplit_up {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    condSplit (e.up d) = (condSplit e).map fun s => (s.1 + d, s.2.up d) := by
  cases e with
  | mul a b =>
    simp only [QExpr.up, condSplit, memTerm_up h.1, memTerm_up h.2, scaleE_up]
    cases memTerm a <;> cases memTerm b <;> rfl
  | _ => rfl

/-- What a search leaves are terms of the list, when every candidate leaves such terms. -/
theorem search_rest {R : QExpr (Fr p) → Prop} {l : List Nat} {g : Nat → Option (Found p)}
    {f : Found p} (h : l.findSome? g = some f) (hg : ∀ b f, g b = some f → Keys R f.2) :
    Keys R f.2 :=
  let ⟨b, _, hb⟩ := List.exists_of_findSome?_eq_some h
  hg b _ hb

variable {R : QExpr (Fr p) → Prop} {ts : Terms p} {f : Found p}

/-- What is left after the products of two vectors are terms of the list. -/
theorem findPair_rest (H : Keys R ts) (h : findPair ts = some f) : Keys R f.2 :=
  search_rest h fun _ _ h => search_rest h fun _ _ h => by
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact others_keys H

/-- What is left after a row are terms of the list. -/
theorem findRow_rest (H : Keys R ts) (h : findRow ts = some f) : Keys R f.2 :=
  search_rest h fun _ _ h => by
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact others_keys H

/-- What is left after a linear block are terms of the list. -/
theorem findLin_rest (H : Keys R ts) (h : findLin ts = some f) : Keys R f.2 :=
  search_rest h fun _ _ h => by
    obtain ⟨cs, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact others_keys H

/-- What is left after a row that is one term are terms of the list. -/
theorem findFactoredRow_rest (H : Keys R ts) (h : findFactoredRow ts = some f) : Keys R f.2 := by
  induction ts generalizing f with
  | nil => cases h
  | cons t ts ih =>
    have H' : Keys R ts := fun t ht => H t (List.mem_cons_of_mem _ ht)
    rw [findFactoredRow] at h
    split at h
    · cases h; exact H'
    · obtain ⟨f', hf, rfl⟩ := Option.map_eq_some_iff.1 h
      intro u hu
      rcases List.mem_cons.1 hu with rfl | hu
      exacts [H _ (List.mem_cons_self ..), ih H' hf u hu]

/-- What is left after a block of `modarith7` are terms of the list. -/
theorem findBlockF_rest (H : Keys R ts) (h : findBlockF ts = some f) : Keys R f.2 := by
  simp only [findBlockF, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩
  exacts [findPair_rest H h, findFactoredRow_rest H h, findRow_rest H h, findLin_rest H h]

/-- What is left after a limb block are terms of the list. -/
theorem findBlock_rest (H : Keys R ts) (h : findBlock ts = some f) : Keys R f.2 := by
  simp only [findBlock, Option.or_eq_some_iff] at h
  rcases h with h | ⟨-, h | ⟨-, h⟩⟩
  exacts [findPair_rest H h, findRow_rest H h, findLin_rest H h]

/-- **Taking blocks out of a list of terms**: the same blocks and the same rest, moved; the rest
    still has addresses that can be moved. -/
theorem takeBlocks_up : ∀ (n : Nat) {ts : Terms p}, Keys (QExpr.AllMem (Fits d)) ts →
    takeBlocks n (upT d ts) =
      ((takeBlocks n ts).1.map (Block.up d), upT d (takeBlocks n ts).2) ∧
    Keys (QExpr.AllMem (Fits d)) (takeBlocks n ts).2 := by
  intro n
  induction n with
  | zero => exact fun H => ⟨rfl, H⟩
  | succ n ih =>
    intro ts H
    rw [takeBlocks, takeBlocks, findBlockF_up H]
    cases hf : findBlockF ts with
    | none => exact ⟨rfl, H⟩
    | some f =>
      obtain ⟨b, rest⟩ := f
      obtain ⟨h1, h2⟩ := ih (findBlockF_rest H hf)
      exact ⟨by simp only [Option.map_some, upF, h1]; rfl, h2⟩

/-- The two addresses of a product are put in the same order. -/
theorem ordered_up (a b : Nat) : ordered (a + d) (b + d) = upP d (ordered a b) := by
  simp only [ordered, Nat.add_le_add_iff_right]
  split <;> rfl

/-- The two lists of scaled words and products, moved. -/
def upS (d : Nat) (u : Lin p Nat × Lin p (Nat × Nat)) : Lin p Nat × Lin p (Nat × Nat) :=
  (reKey (· + d) u.1, reKey (upP d) u.2)

/-- One term that is no block becomes the same scaled words and products, moved. -/
theorem spread_up (c : Fr p) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    spread c (e.up d) = (spread c e).map (upS d) := by
  simp only [spread, factors_up h]
  cases hx : factors e with
  | none => rfl
  | some x =>
    have hf := sums_fit h hx
    obtain ⟨cs, ms, ss⟩ := x
    rcases ms with _ | ⟨q, _ | ⟨r, _ | ⟨s, ms⟩⟩⟩
    · rfl
    · rcases ss with _ | ⟨s, _ | ⟨s', ss⟩⟩ <;> [rfl; skip; rfl]
      have H : Keys (QExpr.AllMem (Fits d)) (affine s 1).2 :=
        walk_mem 1 (hf s (List.mem_singleton_self _))
      simp only [Factors.up, Option.map_some, List.map_cons, List.map_nil, affine_up,
        (pickMem_same H).all]
      cases (affine s 1).2.mapM (pick memTerm) with
      | none => rfl
      | some us =>
        simp only [Option.map_some, upS, reKey, List.map_map, List.map_cons, List.map_nil]
        congr 2
        exact List.map_congr_left fun u _ => by simp only [Function.comp_apply, ordered_up]
    · cases ss
      · simp only [Factors.up, Option.map_some, List.map_cons, List.map_nil, ordered_up]; rfl
      · rfl
    · cases ss <;> rfl

/-- All terms that are no block become the same scaled words and products, moved. -/
theorem spreadAll_up : ∀ {ts : Terms p}, Keys (QExpr.AllMem (Fits d)) ts →
    spreadAll (upT d ts) = (spreadAll ts).map (upS d) := by
  intro ts H
  have h : (upT d ts).mapM (fun t => spread t.1 t.2) =
      (ts.mapM fun t => spread t.1 t.2).map (List.map (upS d)) := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have ih := ih fun t ht => H t (List.mem_cons_of_mem _ ht)
      rw [upT, reKey_cons, List.mapM_cons, List.mapM_cons]
      dsimp only
      rw [spread_up _ (H t (List.mem_cons_self ..)), ih]
      cases spread t.1 t.2 <;> cases ts.mapM (fun t => spread t.1 t.2) <;> rfl
  rw [spreadAll, spreadAll, h]
  cases ts.mapM (fun t => spread t.1 t.2) with
  | none => rfl
  | some xs =>
    simp only [Option.map_some, bind, Option.bind, upS, reKey, List.flatMap_map, List.map_flatMap]

/-- The limits of `modarith7` count operands, so they do not see the addresses. -/
theorem accepted_up (m : Fused p) : (m.up d).accepted = m.accepted := by
  have h : (m.up d).blocks.isEmpty = m.blocks.isEmpty := by
    simp only [Fused.up]; cases m.blocks <;> rfl
  have h' : (m.up d).prods.isEmpty = m.prods.isEmpty := by
    simp only [Fused.up, reKey]; cases m.prods <;> rfl
  have h'' : (m.up d).cond.isSome = m.cond.isSome := by
    simp only [Fused.up]; cases m.cond <;> rfl
  simp only [Fused.accepted, lin_up, rows_up, pairs_up, h, h', h'']
  simp only [Fused.up, length_reKey, List.length_map]
  rfl

/-- **A sum as one `modarith7`**: the same operands, moved. -/
theorem fuseSum_up (cond : Option Nat) {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    fuseSum (cond.map (· + d)) (e.up d) = (fuseSum cond e).map (Fused.up d) := by
  have hf : ∀ (cond : Option Nat) (e : QExpr (Fr p)), fuseSum cond e =
      (spreadAll (takeBlocks (nonzero (affine e 1).2).length (nonzero (affine e 1).2)).2).bind
        fun u => let m : Fused p := ⟨cond, (affine e 1).1,
          (takeBlocks (nonzero (affine e 1).2).length (nonzero (affine e 1).2)).1,
          tidy leAddr u.1, tidy lePair u.2⟩
          if m.accepted then some m else none := fun _ _ => rfl
  have H : Keys (QExpr.AllMem (Fits d)) (nonzero (affine e 1).2) := nonzero_keys (walk_mem 1 h)
  rw [hf, hf, affine_up]
  dsimp only
  rw [show nonzero (upT d (affine e 1).2) = upT d (nonzero (affine e 1).2) from nonzero_reKey _ _]
  generalize nonzero (affine e 1).2 = ts at *
  generalize (affine e 1).1 = k
  obtain ⟨h1, h2⟩ := takeBlocks_up ts.length H
  rw [length_reKey, h1]
  dsimp only
  rw [spreadAll_up h2]
  cases spreadAll _ with
  | none => rfl
  | some u =>
    simp only [Option.map_some, Option.bind_some, upS, tidy_reKey (up_inj d) (leAddr_up d),
      tidy_reKey (upP_inj d) (lePair_up d)]
    have ha := accepted_up (d := d) (⟨cond, k, (takeBlocks ts.length ts).1, tidy leAddr u.1,
      tidy lePair u.2⟩ : Fused p)
    simp only [Fused.up] at ha
    rw [ha]
    split <;> rfl

/-- **An expression as one `modarith7`**, with or without a word in front: the same operands, moved.
    -/
theorem fuse_up {e : QExpr (Fr p)} (h : e.AllMem (Fits d)) :
    fuse (e.up d) = (fuse e).map (Fused.up d) := by
  refine or_up ?_ (fuseSum_up none h)
  rw [condSplit_up h]
  cases hc : condSplit e with
  | none => rfl
  | some c => exact fuseSum_up (some c.1) (((condSplit_den (v := fun _ => 0) hc).2 h).2)

end

end Midfall.Proofs.Coverage.QuotientPlan
