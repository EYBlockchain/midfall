import Midfall.Compiler.Spill

/-! Rules for composing phase-local regions and reflecting both generator memory checks. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

variable {x y : MemoryRegion} {xs ys : List MemoryRegion}
  {lo hi mid i j n k : Nat} {m : VerifierMemoryLayout}

def Aligned (x : MemoryRegion) : Prop := x.start % 32 = 0 ∧ x.len % 32 = 0

def Separate (x y : MemoryRegion) : Prop :=
  x.end ≤ y.start ∨ y.end ≤ x.start ∨ x.len = 0 ∨ y.len = 0 ∨
    memoryLifetimeIntersects x.lifetime y.lifetime = false

theorem Separate.ok (h : Separate x y) :
    (x.overlaps y && memoryLifetimeIntersects x.lifetime y.lifetime) = false := by
  rw [MemoryRegion.overlaps]
  rcases h with h|h|h|h|h
  · simp [Nat.not_lt_of_ge h]
  · simp [Nat.not_lt_of_ge h]
  · simp [h]
  · simp [h]
  · simp [h]

theorem Separate.symm (h : Separate x y) : Separate y x := by
  rcases h with h|h|h|h|h
  · exact Or.inr (.inl h)
  · exact .inl h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inl h))
  · right; right; right; right
    cases hx : x.lifetime <;> cases hy : y.lifetime <;>
      simp only [hx,hy,memoryLifetimeIntersects] at h ⊢ <;> try contradiction
    rename_i a b
    cases a <;> cases b <;> first | rfl | contradiction

structure Slice (lo hi : Nat) (xs : List MemoryRegion) : Prop where
  words : ∀ x ∈ xs, Aligned x ∧ lo ≤ x.start ∧ x.end ≤ hi
  pairs : xs.Pairwise Separate

theorem Slice.between (h : Slice lo hi xs) (ha : i ≤ lo) (hb : hi ≤ j) : Slice i j xs :=
  ⟨fun x hx => ⟨(h.words x hx).1,ha.trans (h.words x hx).2.1,(h.words x hx).2.2.trans hb⟩,h.pairs⟩

theorem Slice.single (a : Aligned x) (l : lo ≤ x.start) (h : x.end ≤ hi) :
    Slice lo hi [x] :=
  ⟨by simpa using And.intro a (And.intro l h),by simp⟩

theorem Slice.parallel (u : Slice lo hi xs) (v : Slice lo hi ys)
    (h : ∀ a ∈ xs, ∀ b ∈ ys, Separate a b) : Slice lo hi (xs ++ ys) :=
  ⟨fun a ha => (List.mem_append.mp ha).elim (u.words a) (v.words a),
    List.pairwise_append.mpr ⟨u.pairs,v.pairs,h⟩⟩

theorem Slice.link (u : Slice lo mid xs) (v : Slice mid hi ys)
    (hl : lo ≤ mid) (hh : mid ≤ hi) : Slice lo hi (xs ++ ys) :=
  (u.between le_rfl hh).parallel (v.between hl le_rfl) fun a ha b hb =>
    Or.inl ((u.words a ha).2.2.trans (v.words b hb).2.1)

theorem Slice.perm (h : Slice lo hi xs) (hp : xs.Perm ys) : Slice lo hi ys :=
  ⟨fun a ha => h.words a (hp.mem_iff.mpr ha), (hp.pairwise_iff Separate.symm).mp h.pairs⟩

theorem reserved (h : Slice 4096 hi xs) : memoryMapValidateReserved xs = .ok () := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨⟨ha,hb⟩,hl,_⟩ := h.words x (by simp)
    have hr : ¬ x.start < solidityReservedMemoryBytes := by change ¬ x.start < 128; omega
    simp only [memoryMapValidateReserved,hr,decide_false,Bool.and_false,Bool.false_eq_true,
      ite_false,show Generator.wordBytes = 32 from rfl,ha,hb,bne_self_eq_false]
    exact ih ⟨fun a h' => h.words a (List.mem_cons_of_mem _ h'),h.pairs.tail⟩

theorem against (h : ∀ y ∈ xs, Separate x y) : memoryMapValidateAgainst x xs = .ok () := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [memoryMapValidateAgainst,(h y (by simp)).ok]
    exact ih (fun _ h' => h _ (List.mem_cons_of_mem _ h'))

theorem pairwise (h : xs.Pairwise Separate) :
    memoryMapValidatePairs xs = .ok () ∧ memoryRegionsPairwiseDisjoint xs = true := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp h
    obtain ⟨ha,hb⟩ := ih ht
    constructor
    · rw [memoryMapValidatePairs,against hc,ha]; rfl
    · rw [memoryRegionsPairwiseDisjoint,hb,Bool.and_true,List.all_eq_true]
      exact fun _ h' => by rw [(hc _ h').ok]; rfl

theorem Slice.valid (h : Slice 4096 hi xs) :
    MemoryMap.validate ⟨xs⟩ = .ok () ∧ MemoryMap.wellFormedBool ⟨xs⟩ = true := by
  obtain ⟨hp,hb⟩ := pairwise h.pairs
  constructor
  · simp only [MemoryMap.validate,reserved h,hp]; rfl
  · simp only [MemoryMap.wellFormedBool,hb,Bool.and_true,Bool.and_eq_true,List.all_eq_true]
    constructor
    · intro x hx; simp [show Generator.wordBytes = 32 from rfl,(h.words x hx).1.1]
    · intro x hx
      have he : solidityReservedMemoryBytes ≤ x.start :=
        Nat.le_trans (by decide : solidityReservedMemoryBytes ≤ 4096) (h.words x hx).2.1
      simp [he]

end Arena


#assert_axioms Arena.Separate.ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Separate.symm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Slice.between [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Slice.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Slice.parallel [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Slice.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Slice.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.against [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.pairwise [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Slice.valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
