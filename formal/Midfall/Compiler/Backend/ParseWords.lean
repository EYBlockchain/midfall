import Midfall.Compiler.Scope.Grammar
import Midfall.Compiler.Backend.Text

/-!
Lexical facts for the round trip through the original Yul parser.
In particular, every natural literal has exactly its printed value.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Parse

open Midfall Midfall.Lowering YulParse Scope Scope.Grammar
open YulSemantics (Expr Stmt Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table)


private def digitRun (cs : List Char) (initial : Bool) : Bool := Id.run do
  let mut lastWasDigit := initial
  for c in cs do
    if c = '_' then
      if !lastWasDigit then return false
      lastWasDigit := false
    else if c.isDigit then lastWasDigit := true
    else return false
  return lastWasDigit

private theorem digitRun_cons {c : Char} {cs : List Char} {b : Bool} (h : c.isDigit = true) :
    digitRun (c :: cs) b = digitRun cs true := by
  have hu : c ≠ '_' := by rintro rfl; contradiction
  simp [digitRun,hu,h]

private theorem digitRun_tail (cs : List Char) (hc : ∀ c ∈ cs, Char.isDigit c = true) :
    digitRun cs true = true := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [digitRun_cons (hc c List.mem_cons_self),ih (by aesop)]

theorem decimal_valid (n : Nat) : Text.digits (toString n).toList = true := by
  change digitRun n.repr.toList false = true
  have hn : n.repr.toList ≠ [] := fun h => Nat.repr_ne_empty (String.toList_inj.mp (h.trans String.toList_empty.symm))
  have hc : ∀ c ∈ n.repr.toList, Char.isDigit c = true := by
    rw [Nat.toList_repr]
    exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h
  obtain ⟨c,cs,e⟩ := List.exists_cons_of_ne_nil hn
  rw [e] at hc ⊢
  rw [digitRun_cons (hc c List.mem_cons_self),digitRun_tail cs (by aesop)]

private def shift (a : Nat) (c : Char) := if c = '_' then a else a * 10 + (c.toNat - '0'.toNat)

private theorem shift_digit (a d : Nat) (hd : d < 10) : shift a d.digitChar = a * 10 + d := by
  have hu : d.digitChar ≠ '_' := by interval_cases d <;> decide
  rw [shift,ite_eq_right hu]
  change a * 10 + (d.digitChar.toNat - 48) = _
  rw [Nat.toNat_digitChar_sub_48_of_lt_ten hd]

private theorem digits_fold (f n : Nat) (cs : List Char) (h : n < f) :
    (Nat.toDigitsCore 10 f n cs).foldl shift 0 = cs.foldl shift n := by
  induction f generalizing n cs with
  | zero => omega
  | succ f ih =>
    simp only [Nat.toDigitsCore]
    split
    · rw [List.foldl_cons,shift_digit _ _ (by omega)]
      congr
      omega
    · rw [ih _ _ (by omega),List.foldl_cons,shift_digit _ _ (by omega)]
      congr
      omega

theorem decimal_value (n : Nat) : Text.value (toString n).toList = n := by
  change n.repr.toList.foldl shift 0 = n
  rw [Nat.toList_repr,Nat.toDigits,digits_fold _ _ _ (by omega)]
  rfl

theorem decimal_option (n : Nat) : (toString n).toNat? = some n := by
  rw [Text.decimal_eq,Text.decimal,decimal_valid,ite_eq_left rfl,decimal_value]

theorem decimal_bang (n : Nat) : (toString n).toNat! = n := by
  rw [Text.number_eq,Text.number,decimal_valid,ite_eq_left rfl,decimal_value]

theorem decimal_tok (n : Nat) : isNumTok (toString n) = true := by
  rw [Text.num_eq,Text.numTok]
  simp only [Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
  refine ⟨Bool.eq_false_iff.mpr (fun h => Nat.repr_ne_empty (String.isEmpty_iff.mp h)),?_⟩
  change ∀ c ∈ n.repr.toList, Char.isDigit c = true
  rw [Nat.toList_repr]
  exact fun _ h => Nat.isDigit_of_mem_toDigits (by decide) (by decide) h


def ban : Toks := ["{","}","(",")",",",":","=","-","for","let","switch","if","case",
    "default","function","continue","leave","break","true","false",
    ";","[","]","&&","==","\"memory-safe\"","\"invalid vk\""]

def Name (x : String) : Prop := isIdentTok x = true ∧ x ≠ "."

def GoodToken (x : String) : Bool :=
  !([".", ";", "[", "]", "&&", "==", "\"memory-safe\"", "\"invalid vk\""].contains x)

def Clean (ts : Toks) : Prop := ts.all GoodToken = true

@[simp] theorem clean_nil : Clean [] := rfl
@[simp] theorem clean_cons {t : String} {ts : Toks} :
    Clean (t :: ts) ↔ GoodToken t = true ∧ Clean ts := by simp only [Clean,List.all_cons,Bool.and_eq_true]
@[simp] theorem clean_append {xs ys : Toks} : Clean (xs ++ ys) ↔ Clean xs ∧ Clean ys := by
  simp only [Clean,List.all_append,Bool.and_eq_true]

private theorem ban_ok : ∀ t ∈ ban, isIdentTok t = false ∧ isNumTok t = false := by
  rw [Text.ident_eq,Text.num_eq]
  decide +kernel

theorem Name.ne {x k : String} (h : Name x) (hk : k ∈ ban) : x ≠ k := by
  rintro rfl
  exact Bool.false_ne_true ((ban_ok _ hk).1.symm.trans h.1)

theorem Name.safe {x : String} (h : Name x) : GoodToken x = true := by
  simp only [GoodToken,Bool.not_eq_true',Bool.eq_false_iff ]
  intro hx
  rcases List.mem_cons.mp (List.contains_iff_mem.mp hx) with he | ht
  · exact h.2 he
  · exact h.ne (k := x) (by unfold ban; repeat first | exact ht | apply List.mem_cons_of_mem) rfl

theorem Name.noNum {x : String} (h : Name x) : isNumTok x = false := by
  have hh := h.1
  rw [Text.ident_eq] at hh
  simp only [Text.identTok,Bool.and_eq_true,Bool.not_eq_true',String.front_eq,
    String.front?_eq] at hh
  rw [Text.num_eq,Text.numTok]
  cases hx : x.toList with
  | nil =>
    have he := String.toList_inj.mp (hx.trans String.toList_empty.symm)
    subst x
    rfl
  | cons c cs =>
    rw [hx] at hh
    simp only [Option.getD_some,List.head?_cons] at hh
    simp [hh.1.1.2]

theorem Name.noLit {x : String} (h : Name x) : litOf x = none := by
  simp [litOf,h.ne (k := "true") (by decide),h.ne (k := "false") (by decide),h.noNum]

theorem name_of_safe {x : String} (h : SafeName x) : Name x := by
  refine ⟨h.1,?_⟩
  rintro rfl
  have e := (h.2.1 '.' (by decide)).2
  exact (by decide : ¬(Char.isAlphanum '.' = true ∨ '.' = '_')) e

theorem name_of_builtin (op : Op) : Name (opName op) := by
  unfold Name
  rw [Text.ident_eq]
  cases op <;> decide +kernel

theorem name_vk : Name "vk" := by
  unfold Name
  rw [Text.ident_eq]
  decide +kernel

theorem name_evaluator : Name "quotientEvaluator" := by
  unfold Name
  rw [Text.ident_eq]
  decide +kernel

private theorem number_ne {k : String} (n : Nat) (hk : k ∈ ban) : toString n ≠ k := by
  rintro rfl
  exact Bool.false_ne_true ((ban_ok _ hk).2.symm.trans (decimal_tok n))

theorem lit_number (n : Nat) : litOf (toString n) = some (.number n) := by
  simp only [litOf,beq_iff_eq,ite_true,ite_false,number_ne (k := "true") n (by decide),number_ne (k := "false") n (by decide),
    decimal_tok,decimal_bang]

theorem lit_token {l : Literal} (h : LiteralOK l) :
    litOf (literal l) = some l ∧ GoodToken (literal l) = true ∧ literal l ≠ ")" := by
  cases l with
  | string _ => contradiction
  | bool b => cases b <;> decide +kernel
  | number n =>
    rw [literal]
    refine ⟨lit_number n,?_,number_ne n (by decide)⟩
    simp only [GoodToken,Bool.not_eq_true',Bool.eq_false_iff ]
    intro hx
    rcases List.mem_cons.mp (List.contains_iff_mem.mp hx) with he | ht
    · have hd := decimal_tok n
      rw [he] at hd
      exact Bool.false_ne_true ((by rw [Text.num_eq]; decide +kernel : isNumTok "." = false).symm.trans hd)
    · exact number_ne (k := toString n) n
        (by unfold ban; repeat first | exact ht | apply List.mem_cons_of_mem) rfl


structure Bound (γ : Ctx) : Prop where
  mem : ∀ x ∈ γ.vars, Name x
  known : ∀ p ∈ γ.constants, Name p.1
  funcs : ∀ p ∈ γ.functions, Name p.1

variable {γ : Ctx}

theorem lookup {α : Type} {xs : List (String × α)} {x : String} {a : α}
    (h : xs.lookup x = some a) : (x,a) ∈ xs := by
  obtain ⟨l,r,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

theorem Bound.root {cs : Table} {vs : Names} (constants : Constants cs)
    (vars : vs = [] ∨ vs = ["vk"] ∨ vs = ["quotientEvaluator","vk"]) : Bound (.root cs vs) := by
  refine ⟨?_,fun p hp => name_of_safe (constants.2 p hp).1,?_⟩
  · rcases vars with rfl | rfl | rfl <;> simp [Ctx.root,name_vk,name_evaluator]
  · simp [Ctx.root]

theorem Bound.loop (h : Bound γ) (inside initializing : Bool) :
    Bound (γ.loop inside initializing) := ⟨h.mem,h.known,h.funcs⟩

theorem Bound.fn (h : Bound γ) {ps rs : Names} (fresh : γ.Fresh (ps ++ rs)) :
    Bound (γ.fn ps rs) := ⟨fun x hx => name_of_safe (fresh.2 x hx).1,h.known,h.funcs⟩

theorem Bound.enter (h : Bound γ) {a : Body} (fresh : γ.Fresh ((prototypes a).map Prod.fst)) :
    Bound (γ.enter a) := by
  refine ⟨h.mem,h.known,fun p hp => ?_⟩
  rcases List.mem_append.mp hp with hp | hp
  · exact name_of_safe (fresh.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩)).1
  · exact h.funcs _ hp

theorem Bound.after (h : Bound γ) {δ : Ctx} {s t : S} (line : Line δ s t) :
    Bound (γ.after s) := by
  have introNames (xs : Names) (fresh : δ.Fresh xs) (e : Option E) :
      Bound (γ.after (.letDecl xs e)) := by
    refine ⟨fun x hx => ?_,h.known,h.funcs⟩
    rcases List.mem_append.mp hx with hx | hx
    · exact name_of_safe (fresh.2 x hx).1
    · exact h.mem _ hx
  cases line <;> first | exact h | apply introNames _ (by assumption)

theorem Bound.afterAll (h : Bound γ) {δ : Ctx} {a b : Body} (r : Region δ a b) :
    Bound (γ.afterAll a) := by
  cases r with
  | block _ spine =>
    have hs {a b : Body} {δ : Ctx} (sp : Spine δ a b) : Bound (γ.afterAll a) := by
      induction a generalizing γ δ b with
      | nil => exact h
      | cons s a ih =>
        cases sp with
        | cons line tail => exact ih (h.after line) tail
    exact hs spine

#assert_axioms lit_token [propext, Classical.choice, Quot.sound] native []
#assert_axioms name_of_builtin [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bound.after [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Parse
