import Midfall.Compiler.Permissions.Policy

/-! An abstract heap for validating memory permissions of generated assembly. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


/-- Only exact values are used as pointers. The immutable has a
separate marker so a copied key can be recognized for any address. -/
inductive Value where
  | number (v : U256)
  | key
  | unknown
  deriving DecidableEq, Repr

def Fits (address : U256) : Value → U256 → Prop
  | .number x, y => x = y
  | .key, y => address = y
  | .unknown, _ => True

inductive Content where
  | word (v : U256)
  | copied (src len : Nat)
  deriving DecidableEq, Repr

structure Cell where
  pos : Nat
  content : Content
  deriving DecidableEq, Repr

def Cell.size (c : Cell) : Nat := match c.content with
  | .word _ => 32
  | .copied _ n => n

def Cell.value (key : Option (List UInt8)) (c : Cell) (p : Nat) : U256 := match c.content with
  | .word v => v
  | .copied src _ => wordFrom (key.getD []) (src + (p - c.pos))

def Cell.Covers (c : Cell) (p : Nat) : Prop := c.pos ≤ p ∧ p+32 ≤ c.pos+c.size
instance (c : Cell) (p : Nat) : Decidable (c.Covers p) := by unfold Cell.Covers; infer_instance

abbrev Heap := List Cell

def read (key : Option (List UInt8)) (heap : Heap) (p : Nat) : Value :=
  match heap.find? (fun c => decide (c.Covers p)) with
  | none => .unknown
  | some c => .number (c.value key p)

def forget (heap : Heap) (p n : Nat) : Heap :=
  heap.filter fun c => decide (c.pos + c.size ≤ p ∨ p + n ≤ c.pos)

def store (heap : Heap) (p : Nat) (v : Value) : Heap :=
  match v with
  | .number x => ⟨p,.word x⟩ :: forget heap p 32
  | _ => forget heap p 32

def meet (a b : Heap) : Heap := a.filter fun c => decide (c ∈ b)

/-- Tracked cells may be much sparser than the real memory. Each
tracked load, including an unaligned word in the QVM stream, is exact. -/
structure Valid (key : Option (List UInt8)) (address : U256) (heap : Heap)
    (s : EvmState) : Prop where
  linked : ∀ bytes, key = some bytes → s.env.extCodeOf address = bytes
  loaded : ∀ c ∈ heap, ∀ p, c.Covers p → c.value key p = loadWord s.memory p

variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

theorem Valid.subset (h : Valid key address heap s) (sub : a ⊆ heap) : Valid key address a s :=
  ⟨h.linked,fun c hc => h.loaded c (sub hc)⟩

theorem Valid.meet_left (h : Valid key address a s) (b : Heap) : Valid key address (meet a b) s :=
  h.subset (fun _ hc => (List.mem_filter.mp hc).1)

theorem Valid.meet_right (h : Valid key address b s) (a : Heap) : Valid key address (meet a b) s :=
  h.subset (fun _ hc => of_decide_eq_true (List.mem_filter.mp hc).2)

theorem Valid.load (h : Valid key address heap s) (p : Nat) :
    Fits address (read key heap p) (loadWord s.memory p) := by
  unfold read
  split
  · trivial
  · rename_i c hm
    have he := List.find?_some hm
    exact h.loaded c (List.mem_of_find?_eq_some hm) p (of_decide_eq_true he)

def Preserves (s t : EvmState) (p n : Nat) : Prop :=
  t.env = s.env ∧ ∀ i, ¬(p ≤ i ∧ i < p+n) → t.memory i = s.memory i

theorem Valid.forget (h : Valid key address heap s) (hs : Preserves s t p n) :
    Valid key address (Permissions.forget heap p n) t := by
  constructor
  · rw [hs.1]
    exact h.linked
  · intro c hc q hq
    obtain ⟨hc,hd⟩ := List.mem_filter.mp hc
    have hd := of_decide_eq_true hd
    rw [h.loaded c hc q hq]
    exact loadWord_congr _ _ _ fun i hi => (hs.2 _ (by unfold Cell.Covers at hq; omega)).symm

theorem Valid.touch (h : Valid key address heap s) (p n : Nat) :
    Valid key address heap (touchMemory s p n) := ⟨h.linked,h.loaded⟩

def written (s : EvmState) (p : Nat) (v : U256) : EvmState :=
  {touchMemory s p 32 with memory := storeWord s.memory p v}

theorem Valid.store (h : Valid key address heap s) (p : Nat)
    {v : Value} {x : U256} (hx : Fits address v x) :
    Valid key address (Permissions.store heap p v) (written s p x) := by
  have h' := h.forget (show Preserves s (written s p x) p 32 from
    ⟨rfl,fun _ hi => ite_eq_right hi⟩)
  cases v with
  | key | unknown => exact h'
  | number y =>
    change y = x at hx
    subst y
    refine ⟨h'.linked,?_⟩
    intro c hc q hq
    rcases List.mem_cons.mp hc with rfl | found
    · change p ≤ q ∧ q + 32 ≤ p + 32 at hq
      rw [show q = p by omega]
      exact (loadWord_storeWord_same _ _ _).symm
    · exact h'.loaded _ found q hq

def copyKey (heap : Heap) (dst src n : Nat) : Heap :=
  ⟨dst,.copied src n⟩ :: forget heap dst n

def copied (s : EvmState) (address : U256) (dst src n : Nat) : EvmState :=
  {touchMemory s dst n with memory := copyInto s.memory dst src n (s.env.extCodeOf address)}

theorem Valid.copyKey {content : List UInt8} (h : Valid (some content) address heap s)
    (dst src n : Nat) :
    Valid (some content) address (Permissions.copyKey heap dst src n) (copied s address dst src n) := by
  have h' := h.forget (show Preserves s (copied s address dst src n) dst n from
    ⟨rfl, fun _ hi => ite_eq_right hi⟩)
  refine ⟨h'.linked,?_⟩
  intro c hc p hp
  rcases List.mem_cons.mp hc with rfl | found
  · change wordFrom content (src + (p-dst)) =
      loadWord (copyInto s.memory dst src n (s.env.extCodeOf address)) p
    rw [h.linked content rfl]
    exact (loadWord_copyInto _ dst src n p content hp).symm
  · exact h'.loaded _ found p hp


#assert_axioms Valid.meet_left [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.meet_right [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.forget [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Valid.copyKey [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
