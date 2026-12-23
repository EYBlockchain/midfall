import Midfall.Proofs.Coverage.Sections.QuotientPlan.Code
import Midfall.Proofs.Coverage.Sections.QuotientPlan.Names
import Midfall.Proofs.Quotient.Total

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.Compile: the compiler at moved addresses

## Purpose
The whole compiler: with every evaluation `d` bytes higher it gives the same program, each address
in it `d` bytes higher. So the program has the same number of bytes and constants, the same largest
power and the same stack. Layer: coverage (SPEC §3, §11).

## Main definitions
* `MovedQ d L L'`: the addresses of the table `L'` are those of `L`, `d` bytes higher, the named
  word of the public inputs' evaluation included.
* `GateId.up`, `Program.up`: an identity and a program, moved.

## Main statements
* `compact_up`, `maxDepth_up`, `length_encodeC_up`.
* `evalWord_up`, `queryN_up`, `lowerN_up`: a polynomial read with the moved table is the moved
  polynomial. `toQ_up`, `lower_up`: also with its columns forgotten.
* `compile_up`: **`compile` with `L'` is `compile` with `L`, moved.**

## Proof strategy
One stage of `compile` after the other: reading the polynomials (`lowerN_up`, then the columns are
forgotten), the gates' code (`emitC_up`), the compaction, the refusals, the stack. The format
writes every address with two bytes, so the number of bytes stays.

## Assumptions
The addresses of the gates fit (`H` of `compile_up`).

## Not covered
The choice of the forms: see `Choice.lean` and `Program.lean`.

## References
`Midfall/Gen/Plan/Quotient/Program.lean` (`compile`), `Compact.lean`, `Instr.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm Midfall.Gen.Quotient Midfall.Proofs.Quotient Midfall.Halo2

/-! ### The compaction -/

section
variable {d : Nat}

/-- An instruction that adds a scaled word is recognised by the compaction after moving. -/
theorem asLin_up (i : CInstr) : asLin (i.up d) = (asLin i).map fun t => (t.1 + d, t.2) := by
  cases i with
  | base i => cases i <;> rfl
  | _ => rfl

/-- An instruction that adds a scaled product is recognised by the compaction after moving. -/
theorem asProd_up (i : CInstr) :
    asProd (i.up d) = (asProd i).map fun t => (t.1 + d, t.2.1 + d, t.2.2) := by
  cases i with
  | base i => cases i <;> rfl
  | _ => rfl

/-- An instruction belongs to a run before and after moving. -/
theorem inRun_up (i : CInstr) : inRun (i.up d) = inRun i := by
  simp only [inRun, asLin_up, asProd_up, Option.isSome_map]

/-- The runs of moved code are the moved runs. -/
theorem runs_up (c : List CInstr) :
    runs (c.map (CInstr.up d)) = (runs c).map (List.map (CInstr.up d)) := by
  induction c with
  | nil => rfl
  | cons i c ih =>
    rw [List.map_cons, runs, runs, inRun_up, ih]
    cases inRun i with
    | false => cases runs c <;> rfl
    | true =>
      cases runs c with
      | nil => rfl
      | cons g gs =>
        cases g with
        | nil => rfl
        | cons j g =>
          simp only [List.map_cons, inRun_up]
          split <;> rfl

/-- One run is compacted alike. -/
theorem compactRun_up (g : List CInstr) :
    compactRun (g.map (CInstr.up d)) = (compactRun g).map (List.map (CInstr.up d)) := by
  have h1 : (g.map (CInstr.up d)).filterMap asLin =
      (g.filterMap asLin).map fun t => (t.1 + d, t.2) := by
    rw [List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun i _ => asLin_up i
  have h2 : (g.map (CInstr.up d)).filterMap asProd =
      (g.filterMap asProd).map fun t => (t.1 + d, t.2.1 + d, t.2.2) := by
    rw [List.filterMap_map, List.map_filterMap]
    exact List.filterMap_congr fun i _ => asProd_up i
  unfold compactRun
  simp only [h1, h2, List.length_map, List.isEmpty_map]
  split; · rfl
  split; · rfl
  split; · rfl
  split <;> rfl

/-- **The compaction of moved code** is the moved compacted code: it counts operands and looks at
    the kinds of instructions. -/
theorem compact_up (c : List CInstr) :
    compact (c.map (CInstr.up d)) = (compact c).map (List.map (CInstr.up d)) := by
  have h : ∀ gs : List (List CInstr), (gs.map (List.map (CInstr.up d))).mapM compactRun =
      (gs.mapM compactRun).map (List.map (List.map (CInstr.up d))) := by
    intro gs
    induction gs with
    | nil => rfl
    | cons g gs ih =>
      rw [List.map_cons, List.mapM_cons, List.mapM_cons, compactRun_up, ih]
      cases compactRun g with
      | error e => rfl
      | ok x => cases gs.mapM compactRun <;> rfl
  rw [compact, compact, runs_up, h]
  cases (runs c).mapM compactRun with
  | error e => rfl
  | ok gs => simp only [Except.map, bind, Except.bind, List.map_flatten]

/-! ### Refusals, the stack, the bytes -/

/-- The opcode does not change. -/
theorem op_up (i : CInstr) : (i.up d).op = i.op := by
  cases i with
  | base i => cases i <;> rfl
  | _ => rfl

/-- No instruction is refused only because it was moved. -/
theorem refusal_up (i : CInstr) : refusal (i.up d) = refusal i := by
  cases i with
  | base i =>
    cases i with
    | modarith7 m =>
      simp only [CInstr.up, QInstr.up, refusal]
      have : (m.up d).proved = m.proved := List.isEmpty_map
      rw [this]
    | _ => rfl
  | _ => rfl

/-- The stack after an instruction does not depend on its address. -/
theorem stepDepth_up (k : Nat) (i : CInstr) : stepDepth k (i.up d) = stepDepth k i := by
  have : (i.up d).effect = i.effect := by
    cases i with
    | base i => cases i <;> rfl
    | _ => rfl
  rw [stepDepth, stepDepth, this]

/-- **The largest stack** of moved code is that of the code. -/
theorem maxDepth_up : ∀ (c : List CInstr) (n k m : Nat),
    maxDepth n k m (c.map (CInstr.up d)) = maxDepth n k m c := by
  intro c
  induction c with
  | nil => exact fun _ _ _ => rfl
  | cons i c ih =>
    intro n k m
    simp only [List.map_cons, maxDepth, stepDepth_up, ih]

/-- An address is written with two bytes. -/
theorem length_u16 (a : Nat) : (u16 a).length = 2 := rfl

/-- The bytes of two lists of operands have one length when each operand's have. -/
theorem length_flatMap_up {α γ : Type} {u : α → α} {f : α → List γ}
    (h : ∀ a, (f (u a)).length = (f a).length) (l : List α) :
    ((l.map u).flatMap f).length = (l.flatMap f).length := by
  simp only [List.length_flatMap, List.map_map]
  congr 1
  exact List.map_congr_left fun a _ => h a

/-- The bytes of scaled words: as many after moving. -/
theorem length_linBytes_up (l : List (Nat × Nat)) :
    (linBytes (l.map (upK d))).length = (linBytes l).length :=
  length_flatMap_up (u := upK d) (f := fun t => term3 t.1 t.2) (fun _ => rfl) l

/-- The bytes of a `modarith7` instruction: as many after moving. -/
theorem length_ma7_up (m : MA7) : (m.up d).encode.length = m.encode.length := by
  have h1 := length_flatMap_up (u := List.map (upK d)) length_linBytes_up m.lin
  have h2 := length_flatMap_up (u := fun r : Nat × List (Nat × Nat) => (r.1 + d, r.2.map (upK d)))
    (f := fun r => u16 r.1 ++ linBytes r.2)
    (fun r => by simp only [List.length_append, length_linBytes_up, length_u16]) m.rows
  have h3 := length_flatMap_up (u := fun r : Nat × Nat × List Nat => (r.1 + d, r.2.1 + d, r.2.2))
    (f := fun q => u16 q.1 ++ u16 q.2.1 ++ q.2.2.map UInt8.ofNat) (fun _ => rfl) m.pairs
  have h4 := length_flatMap_up (u := upK d) (f := fun t => term3 t.1 t.2) (fun _ => rfl) m.mems
  have h5 := length_flatMap_up (u := fun t : Nat × Nat × Nat => (t.1, upP d t.2))
    (f := fun t => UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2)) (fun _ => rfl) m.prods
  have h6 : (m.up d).head.length = m.head.length := by
    simp only [MA7.head, MA7.up, List.length_cons, List.length_append]; cases m.cond <;> rfl
  simp only [MA7.encode, List.length_append, h6]
  simp only [MA7.up, h1, h2, h3, h4, h5]

/-- **An instruction has as many bytes after moving**: the format has two bytes for each address. -/
theorem length_encode_up (i : CInstr) : (i.up d).encode.length = i.encode.length := by
  have h1 := length_flatMap_up (u := fun t : Nat × Nat × Nat => (t.1 + d, t.2.1 + d, t.2.2))
    (f := prodItem) fun _ => rfl
  have h2 := length_flatMap_up (u := fun t : Nat × Nat => (t.1 + d, t.2)) (f := itemConstMem)
    fun _ => rfl
  have h3 := length_flatMap_up (u := fun t : Nat × Nat × Nat => (t.1 + d, t.2.1 + d, t.2.2))
    (f := itemProdConst) fun _ => rfl
  cases i with
  | base i =>
    cases i with
    | runProdConst ts =>
      simp only [CInstr.up, QInstr.up, CInstr.encode, QInstr.encode, List.length_cons,
        List.length_append, length_u16, h1]
    | lin7 ts =>
      simp only [CInstr.up, QInstr.up, CInstr.encode, QInstr.encode, List.length_cons,
        length_linBytes_up]
    | modarith7 m =>
      simp only [CInstr.up, QInstr.up, CInstr.encode, QInstr.encode, List.length_cons,
        length_ma7_up]
    | _ => rfl
  | runConstMem ts =>
    simp only [CInstr.up, CInstr.encode, List.length_cons, List.length_append, length_u16, h2]
  | row7 l ts =>
    simp only [CInstr.up, CInstr.encode, List.length_cons, List.length_append, length_u16,
      length_linBytes_up]
  | affineSum ls ps =>
    simp only [CInstr.up, CInstr.encode, List.length_cons, List.length_append, length_u16, h2, h3]
  | _ => rfl

/-- **Moved code has as many bytes.** -/
theorem length_encodeC_up (c : List CInstr) :
    (encodeC (c.map (CInstr.up d))).length = (encodeC c).length :=
  length_flatMap_up length_encode_up c

end

/-! ### The gates -/

/-- **The addresses `L'` are those of `L`, all `d` bytes higher**, the named word included. -/
structure MovedQ (d : Nat) (L L' : QLayout) : Prop where
  /-- Fixed columns. -/
  fixed : ∀ c r, L'.fixed c r = (L.fixed c r).map (· + d)
  /-- Advice columns. -/
  advice : ∀ c r, L'.advice c r = (L.advice c r).map (· + d)
  /-- Committed instance columns. -/
  committed : ∀ c r, L'.committed c r = (L.committed c r).map (· + d)
  /-- Challenges. -/
  challenge : ∀ i, L'.challenge i = (L.challenge i).map (· + d)
  /-- The number of committed columns. -/
  numCommitted : L'.numCommitted = L.numCommitted
  /-- The evaluation of the public instances. -/
  token : L'.token instanceEvalToken = L.token instanceEvalToken + d

section
variable {p : ℕ} {d : Nat} {cs : ConstraintSystem (Fr p)} {L L' : QLayout}

/-- A gate identity, moved. -/
def _root_.Midfall.Gen.Quotient.GateId.up (d : Nat) (g : GateId p) : GateId p :=
  ⟨g.target, g.expr.up d⟩

/-- **A program, moved**: code and gates; everything else is a number that does not change. -/
def _root_.Midfall.Gen.Quotient.Program.up (d : Nat) (P : Program p) : Program p :=
  { P with code := P.code.map (CInstr.up d), gates := P.gates.map (GateId.up d) }

/-- The word of an evaluation in the moved table is the moved word, and it is missing in both or in
    none. -/
theorem evalWord_up (h : MovedQ d L L') (k : ColKind) (c : Nat) (rot : Int) :
    evalWord cs L' k c rot = (evalWord cs L k c rot).map (Option.map (EvalWord.up d)) := by
  cases k with
  | advice => simp only [evalWord, h.advice]; cases L.advice c rot <;> rfl
  | fixed => simp only [evalWord, h.fixed]; split <;> [rfl; (cases L.fixed c rot <;> rfl)]
  | «instance» =>
    simp only [evalWord, h.committed, h.numCommitted, h.token]
    split
    · cases L.committed c rot <;> rfl
    · rfl
  | challenge => simp only [evalWord, h.challenge]; cases L.challenge c <;> rfl

/-- A query with the moved table is the moved query, and it is refused in both or in none. -/
theorem queryN_up (h : MovedQ d L L') (b : Bool) (k : ColKind) (c : Nat) (rot : Int) :
    queryN cs L' b k c rot = (queryN cs L b k c rot).map (NExpr.up d) := by
  unfold queryN
  split
  · rw [evalWord_up h]
    cases evalWord cs L k c rot with
    | error e => rfl
    | ok w => cases w <;> rfl
  · rfl

/-- **A polynomial**, read with the moved table, is the moved polynomial. -/
theorem lowerN_up (h : MovedQ d L L') (e : Expression (Fr p)) :
    lowerN cs L' e = (lowerN cs L e).map (NExpr.up d) := by
  induction e with
  | constant c => rfl
  | selector s => rfl
  | fixed q | advice q | «instance» q => exact queryN_up h _ _ _ _
  | challenge c => exact queryN_up h _ _ _ _
  | negated a ih | scaled a c ih => simp only [lowerN, ih]; cases lowerN cs L a <;> rfl
  | sum a b iha ihb | product a b iha ihb =>
    simp only [lowerN, iha, ihb]; cases lowerN cs L a <;> cases lowerN cs L b <;> rfl

/-- Forgetting the columns and moving commute: the named word is a token, which does not move. -/
theorem toQ_up (n : NExpr) : (n.up d).toQ p = (n.toQ p).up d := by
  induction n with
  | const | selector => rfl
  | col k i rot w => cases w <;> rfl
  | neg a ih => simp only [NExpr.up, NExpr.toQ, QExpr.up, ih]
  | scaled a c ih => simp only [NExpr.up, NExpr.toQ, QExpr.up, ih]
  | sum a b iha ihb | prod a b iha ihb => simp only [NExpr.up, NExpr.toQ, QExpr.up, iha, ihb]

/-- **A polynomial read for the bytecode compiler with the moved table is the moved polynomial**:
    `lowerN_up`, with the columns forgotten. -/
theorem lower_up (h : MovedQ d L L') (e : Expression (Fr p)) :
    lower cs L' e = (lower cs L e).map (QExpr.up d) := by
  simp only [lower, lowerN_up h]
  cases lowerN cs L e <;> simp [Except.map, toQ_up]

/-- A pass over a list whose steps move, moves. -/
theorem mapM_up {ε α β β' : Type} {f : α → Except ε β} {f' : α → Except ε β'} (u : β → β')
    (h : ∀ a, f' a = (f a).map u) (l : List α) : l.mapM f' = (l.mapM f).map (List.map u) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons, List.mapM_cons, h, ih]
    cases f a <;> cases l.mapM f <;> rfl

/-- The gates' identities with the moved table are the moved identities. -/
theorem gateIds_up (h : MovedQ d L L') :
    gateIds cs L' = (gateIds cs L).map (List.map (GateId.up d)) := by
  have h1 : ∀ g, gateIdsOf cs L' g = (gateIdsOf cs L g).map (List.map (GateId.up d)) := fun g => by
    unfold gateIdsOf
    cases targetOf (selectorCols cs) g with
    | error e => rfl
    | ok t =>
      simp only [bind, Except.bind]
      exact mapM_up _ (fun e => by rw [lower_up h]; cases lower cs L e <;> rfl) _
  rw [gateIds, gateIds, mapM_up _ h1]
  cases cs.gates.toList.mapM (gateIdsOf cs L) with
  | error e => rfl
  | ok gs => simp only [Except.map, bind, Except.bind, List.map_flatten]

/-! ### The program -/

/-- Moving does not change the size of an expression, which is the emitter's fuel. -/
theorem size_up {F : Type} (e : QExpr F) : (e.up d).size = e.size := by
  induction e with
  | const | mem => rfl
  | add a b iha ihb | mul a b iha ihb => simp only [QExpr.up, QExpr.size, iha, ihb]
  | neg a ih => simp only [QExpr.up, QExpr.size, ih]

/-- The code of one identity, moved. -/
theorem identityC_up {g : GateId p} (h : g.expr.AllMem (Fits d)) (gap : Option Nat) :
    Up d (identityC g gap) (identityC (g.up d) gap) := by
  refine Up.seq ?_ fun T => ?_
  · change Up d _ (emitC (emitFuel (g.expr.up d)) (g.expr.up d))
    rw [emitFuel, emitFuel, size_up]
    exact emitC_up _ h
  · simp only [GateId.up]
    cases ht : g.target with
    | main => rfl
    | sel s => simp only [foldI]; split <;> [rfl; (split <;> rfl)]

/-- The code of all gates, moved, with the same table of constants. -/
theorem gatesC_up : ∀ {gs : List (Form × GateId p × Option Nat)} (k : Nat),
    (∀ x ∈ gs, x.2.1.expr.AllMem (Fits d)) →
    Up d (gatesC k gs) (gatesC k (gs.map fun x => (x.1, x.2.1.up d, x.2.2))) := by
  intro gs
  induction gs with
  | nil => exact fun _ _ _ => rfl
  | cons x gs ih =>
    intro k H
    have ih := fun k => ih k fun x hx => H x (List.mem_cons_of_mem _ hx)
    obtain ⟨f, g, gap⟩ := x
    cases f with
    | inline => exact ih k
    | native =>
      refine Up.seq (fun T => ?_) (ih (k + 1))
      unfold nativeC; split <;> rfl
    | bytecode => exact (identityC_up (H _ (List.mem_cons_self ..)) gap).seq (ih k)

/-- **The compiler at moved addresses gives the moved program.** `H`: each address of a gate has two
    bytes also after moving. The constants, the distances, the largest power and the largest stack
    are the same. -/
theorem compile_up (h : MovedQ d L L') (deg : Nat) (forms : List Form)
    (H : ∀ gs, gateIds cs L = .ok gs → ∀ g ∈ gs, g.expr.AllMem (Fits d)) :
    compile cs deg L' forms = (compile cs deg L forms).map (Program.up d) := by
  unfold compile
  rw [gateIds_up h]
  cases hg : gateIds cs L with
  | error e => rfl
  | ok gates =>
  simp only [Except.map, bind, Except.bind]
  cases countsOf cs deg with
  | error e => rfl
  | ok counts =>
  have ht : (gates.map (GateId.up d)).map (·.target) = gates.map (·.target) := by
    rw [List.map_map]; rfl
  have hz : ∀ gs : List (Option Nat), forms.zip ((gates.map (GateId.up d)).zip gs) =
      (forms.zip (gates.zip gs)).map fun x => (x.1, x.2.1.up d, x.2.2) := fun gs => by
    rw [List.zip_map_left, List.zip_map_right]; rfl
  simp only [List.length_map, ht, hz]
  split; · rfl
  split; · rfl
  rw [gatesC_up 0 (fun x hx => H gates hg _ (List.of_mem_zip (mem_zip3 hx).1).2) []]
  cases gatesC 0 (forms.zip (gates.zip (gaps (fun _ => none) 0
    (gates.map (·.target) ++ List.replicate counts.total .main)))) [] with
  | error e => rfl
  | ok v =>
  simp only [Except.map, upC]
  have hc : v.1.map (CInstr.up d) ++ tailC counts =
      (v.1 ++ tailC counts).map (CInstr.up d) := by
    rw [List.map_append]; congr 1; unfold tailC; split <;> split <;> rfl
  rw [hc, compact_up]
  cases compact (v.1 ++ tailC counts) with
  | error e => rfl
  | ok c =>
  have hr : (c.map (CInstr.up d)).findSome? refusal = c.findSome? refusal := by
    rw [List.findSome?_map]; congr 1; funext i; exact refusal_up i
  simp only [Except.map, hr, maxDepth_up]
  cases c.findSome? refusal with
  | some e => rfl
  | none => cases maxDepth 0 0 0 c <;> rfl

end

end Midfall.Proofs.Coverage.QuotientPlan
