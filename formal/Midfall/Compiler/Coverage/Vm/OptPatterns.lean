import Midfall.Compiler.Coverage.Vm.OptCatalog

/-! A compact dot pattern reads prefixes of cached contiguous coefficient and limb vectors. Their lengths and operands follow from the recognized matrices. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Optimized
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus)
open Direct (Build Layout num word Slot)
open Direct.Structured (Bindings Output)
open Optimized.Emit (Stats Draft Generated Search)
open Syntax.Access (OptimizerInput)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {b : Build} {k : Bool} {opts : Options} {fs : Block} {cs : Source.Table}
  {st : Stats} {g : Generated} {d n i j p q : Nat} {e x y : Expr}
  {es : List Expr} {z : Formula} {s t u : Draft}

open Formal (form scalar)

variable {a a' : Coeff} {z₁ z₂ : Formula} {xs ys ts : List Formula}
  {l : Slot} {v : FrR}

open Qvm (nodes)

open CompactDirect (ordered)
variable {L R : Limb} {P : PairTerm} {ps : List PairTerm}
  {ls rs : List Limb} {m : Convolution}

open CompactDirect (Piece pieces collect candidates Pattern Catalog Action actions)
variable {us vs ws : List Piece} {cat : Catalog} {pat : Pattern}

theorem View.prefix {as bs : List Coeff} (h : View b p as) (hs : bs <+: as) :
    View b p bs := by
  obtain ⟨suffix,rfl⟩ := hs
  intro i x hx
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hx
  exact h i x (by rw [List.getElem?_append_left hi,hx])

theorem zip_prefix (cs : List FrR) (xs : List Formula) :
    (cs.zip xs).map Prod.fst <+: cs ∧ (cs.zip xs).map Prod.snd <+: xs := by
  induction cs generalizing xs with
  | nil => exact ⟨List.nil_prefix,List.nil_prefix⟩
  | cons c cs ih =>
    cases xs with
    | nil => exact ⟨List.nil_prefix,List.nil_prefix⟩
    | cons x xs =>
      obtain ⟨⟨ys,hy⟩,⟨zs,hz⟩⟩ := ih xs
      exact ⟨⟨ys,congrArg (c :: ·) hy⟩,⟨zs,congrArg (x :: ·) hz⟩⟩

noncomputable def weights (pat : Pattern) := (pat.terms.map Prod.fst).map scalar

noncomputable def readings (b : Build) (pat : Pattern) :=
  (pat.terms.map Prod.snd).map (value b)

noncomputable def pairedValue (b : Build) (pat : Pattern) := inner (weights pat) (readings b pat)

structure PatternOk (b : Build) (pat : Pattern) : Prop where
  left : View b pat.coeffs (weights pat)
  right : View b pat.values (readings b pat)
  lower : 0 < pat.terms.length
  upper : pat.terms.length ≤ 256

theorem Tidy.constants (hs : Tidy b s) {cs : List FrR}
    (hv : s.views.lookup (cs.map Direct.Expr.constant) = some p) :
    View b p (cs.map scalar) := by
  have hh : Original b (cs.map Direct.Expr.constant) := by
    intro z hz
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hz
    exact genuine.constant _ _
  have h := contiguous hh (hs.located _ _ hv)
  rw [List.map_map] at h
  exact h

theorem Tidy.pattern (hs : Tidy b s) {cs : List FrR}
    (hc : s.views.lookup (cs.map Direct.Expr.constant) = some p)
    (hv : s.views.lookup xs = some q) (hg : Original b xs)
    (hn : xs.length ≤ 32)
    (hz : 0 < ((cs.takeWhile (· ≠ 0)).zip xs).length) :
    PatternOk b ⟨(cs.takeWhile (· ≠ 0)).zip xs,p,q⟩ := by
  obtain ⟨hl,hr⟩ := zip_prefix (cs.takeWhile (· ≠ 0)) xs
  refine ⟨(hs.constants hc).prefix (List.IsPrefix.map scalar (hl.trans (List.takeWhile_prefix _))),
    (contiguous hg (hs.located _ _ hv)).prefix (List.IsPrefix.map (value b) hr),hz,?_⟩
  simp only [List.length_zip]
  omega

theorem Tidy.patterns (hs : Tidy b s) (ho : options opts)
    (hp : pat ∈ CompactDirect.patterns opts (candidates b opts) s) :
    PatternOk b pat := by
  unfold CompactDirect.patterns at hp
  split at hp
  · contradiction
  · rw [List.mem_mergeSort] at hp
    obtain ⟨cs,_,hs'⟩ := List.mem_flatMap.mp hp
    obtain ⟨xs,hv,hp⟩ := List.mem_filterMap.mp hs'
    obtain ⟨p,hc,hp⟩ := Option.bind_eq_some_iff.mp hp
    obtain ⟨q,hq,hp⟩ := Option.bind_eq_some_iff.mp hp
    unfold guard at hp
    dsimp only at hp
    split at hp
    · rename_i hsize
      obtain rfl := Option.some.inj hp
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hsize
      have hh : Original b xs ∧ xs.length ≤ 32 := by
        obtain ⟨m,hm,hx⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp hv)
        have h := candidates_ok ho hm
        simp at hx
        rcases hx with rfl|rfl
        · exact ⟨h.left,by rw [List.length_map]; exact h.upper⟩
        · exact ⟨h.right,by rw [List.length_map,h.width]; exact h.upper⟩
      exact hs.pattern hc hq hh.1 hh.2 (lt_of_lt_of_le ho.1 hsize.1)
    · contradiction

structure Prepared (b : Build) (cat : Catalog) : Prop where
  ready : Tidy b cat.draft
  patterns : ∀ p ∈ cat.patterns, PatternOk b p

theorem prepared (h0 : b.layout.stackWords = 0) (ho : options opts)
    (hr : CompactDirect.prepare b opts = some cat) : Prepared b cat := by
  unfold CompactDirect.prepare at hr
  obtain ⟨⟨vs,t⟩,ht,hg⟩ := Option.bind_eq_some_iff.mp hr
  obtain rfl := Option.some.inj hg
  have hs := (Tidy.start b).prepare h0 ht
  exact ⟨hs,fun _ hp => hs.patterns ho hp⟩

#assert_axioms View.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms zip_prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.constants [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.pattern [propext, Classical.choice, Quot.sound] native []
#assert_axioms Tidy.patterns [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned
