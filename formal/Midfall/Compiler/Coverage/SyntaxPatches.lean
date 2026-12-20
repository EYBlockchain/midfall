import Midfall.Compiler.Coverage.SyntaxPatch
import Midfall.Compiler.Weights.Source

/-! The three exact source repairs never cross a numeric interpolation. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Patch
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Backend.Text (Prefix matchHead replaceLoop replaceChars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

variable {ds new xs ys rest tail : Chars} {n k m : Nat}


abbrev Pair := String × String

def rules : {r : Pair × Pair × Pair // ∀ s,
    Weights.repair s = (((s.replace r.1.1 r.1.2).replace r.2.1.1 r.2.1.2).replace r.2.2.1 r.2.2.2)} :=
  ⟨((?_,?_),(?_,?_),(?_,?_)),by intro s; unfold Weights.repair; rfl⟩

def first : Pair := rules.val.1
def second : Pair := rules.val.2.1
def third : Pair := rules.val.2.2

def Act (r : Pair) := Swap r.1.toList r.2.toList
def changeAt (r : Pair) := replaceChars r.1.toList r.2.toList
def revise (xs : Chars) := changeAt third (changeAt second (changeAt first xs))
def Ready (xs : Chars) :=
  Safe first.1.toList xs &&
  Safe second.1.toList (changeAt first xs) &&
  Safe third.1.toList (changeAt second (changeAt first xs))

def Chain (xs ys : Chars) := ∃ u v, Act first xs u ∧ Act second u v ∧ Act third v ys

theorem Chain.compose {us vs : Chars} (h : Chain xs ys) (k : Chain us vs) :
    Chain (xs ++ us) (ys ++ vs) := by
  obtain ⟨_,_,a,b,c⟩ := h
  obtain ⟨_,_,d,e,f⟩ := k
  exact ⟨_,_,Swap.compose a d,Swap.compose b e,Swap.compose c f⟩

theorem Chain.apply {s : String} (h : Chain s.toList ys) :
    (Weights.repair s).toList = ys := by
  obtain ⟨u,v,a,b,c⟩ := h
  change Swap _ _ _ _ at a b c
  rw [rules.property]
  change (((s.replace first.1 first.2).replace second.1 second.2).replace third.1 third.2).toList = _
  rw [Text.replace _ third.1 _ (by decide +kernel), Text.replace _ second.1 _ (by decide +kernel),
    Text.replace _ first.1 _ (by decide +kernel),a.apply,b.apply,c.apply]

theorem Chain.closed (h : Ready xs = true) : Chain xs (revise xs) := by
  simp only [Ready,Bool.and_eq_true] at h
  exact ⟨changeAt first xs,changeAt second (changeAt first xs),
    Swap.segment (by decide +kernel) h.1.1,Swap.segment (by decide +kernel) h.1.2,
    Swap.segment (by decide +kernel) h.2⟩

def Far (xs : Chars) := ∀ x ∈ xs, x ≠ 's' ∧ x ≠ '/' ∧ x ≠ 'l' ∧ x ≠ '\n'

theorem Far.digits {base : Nat} (hb : 1 < base) (hl : base ≤ 16) (n : Nat) :
    Far (Nat.toDigits base n) := by
  let p := fun c : Char => decide (c ≠ 's' ∧ c ≠ '/' ∧ c ≠ 'l' ∧ c ≠ '\n')
  have hh : ∀ d, d < base → p d.digitChar = true := by
    intro d hd
    have h : d < 16 := by omega
    interval_cases d <;> rfl
  exact fun _ hx => of_decide_eq_true (ConstText.toDigits_chars hb p hh n _ hx)

theorem Far.hex (n : Nat) : Far (Text.hex n) := by
  have h := Far.digits (by decide : 1 < 16) (by decide) n
  unfold Text.hex
  intro x hx
  dsimp only at hx
  split at hx <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
  · rcases hx with (rfl|rfl|rfl)|hh
    all_goals first | decide | exact h x hh
  · rcases hx with (rfl|rfl)|hh
    all_goals first | decide | exact h x hh

theorem Swap.ignore {d : Char} {tail : Chars}
    (h : Far xs) (hd : d = 's' ∨ d = '/' ∨ d = 'l' ∨ d = '\n') :
    Swap (d :: tail) new xs xs := by
  induction xs with
  | nil => exact .nil _ _
  | cons c xs ih =>
    have hne : d ≠ c := by
      obtain ⟨a,b,t,m⟩ := h c List.mem_cons_self
      rcases hd with rfl|rfl|rfl|rfl <;> exact Ne.symm (by assumption)
    exact (ih fun x hx => h x (List.mem_cons_of_mem c hx)).step
      (by rw [matchHead,ite_eq_right hne])

theorem act_far {r : Pair} (h : Far xs)
    (he : ∃ c cs, r.1.toList = c :: cs ∧ (c = 's' ∨ c = '/' ∨ c = 'l' ∨ c = '\n')) :
    Act r xs xs := by
  obtain ⟨_,_,e,k⟩ := he
  rw [Act,e]
  exact Swap.ignore h k

theorem Chain.far (h : Far xs) : Chain xs xs :=
  ⟨xs,xs,act_far h ⟨'s',first.1.toList.tail,by kernel_rfl,Or.inl rfl⟩,
    act_far h ⟨'/',second.1.toList.tail,by kernel_rfl,Or.inr (Or.inl rfl)⟩,
    act_far h ⟨'/',third.1.toList.tail,by kernel_rfl,Or.inr (Or.inl rfl)⟩⟩

#assert_axioms Chain.compose [propext, Classical.choice, Quot.sound] native []
#assert_axioms Chain.apply [propext, Classical.choice, Quot.sound] native []
#assert_axioms Chain.closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Chain.far [propext, Classical.choice, Quot.sound] native []
#assert_axioms Far.hex [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Patch
