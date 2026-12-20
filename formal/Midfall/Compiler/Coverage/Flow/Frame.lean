import Midfall.Compiler.Coverage.Flow.Effects

/-! Cursor bindings and freshness at the parser's loop boundaries. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

def base (acc : Bool) (ps : List Nat) : Vars :=
  let z : Vars := [("success",.flag ps),("r",lit r)]
  if acc then ("acc_precompile_failed",.lit 0)::z else z

def frame (tm p n : Nat) (acc : Bool) (ps : List Nat) (xs : Vars) : Vars :=
  xs ++ ("proof_cptr",lit p)::("buf_len",lit (tm+n))::base acc ps

def available (x : String) : Prop :=
  x ≠ "proof_cptr" ∧ x ≠ "buf_len" ∧ x ≠ "r" ∧ x ≠ "success" ∧ x ≠ "quotientEvaluator"

instance (x : String) : Decidable (available x) := by unfold available; infer_instance

def free (x : String) (xs : Vars) : Prop := ∀ k v, (k,v) ∈ xs → k ≠ x

def Clear (xs : Vars) : Prop := ∀ k v, (k,v) ∈ xs → available k

variable {x y : String} {u v : Atom} {σ τ xs ys : Vars} {tm p n a b : Nat}
  {acc : Bool} {ps : List Nat}

theorem clear_nil : Clear [] := by simp [Clear]

theorem Clear.push (hx : available x) (h : Clear xs) : Clear ((x,u)::xs) := by
  intro k v hm
  rcases List.mem_cons.mp hm with hh|hh
  · cases hh; exact hx
  · exact h _ _ hh

theorem Clear.join (h : Clear xs) (g : Clear ys) : Clear (xs ++ ys) := by
  intro k v hm
  rcases List.mem_append.mp hm with hh|hh
  · exact h _ _ hh
  · exact g _ _ hh

theorem get_pre (hf : free x xs) (σ : Vars) : Parser.get x (xs ++ σ) = Parser.get x σ := by
  induction xs with
  | nil => rfl
  | cons head xs ih =>
    obtain ⟨y,v⟩ := head
    rw [List.cons_append,Parser.get,ite_eq_right (hf y v (.head _))]
    exact ih fun k w hk => hf k w (.tail _ hk)

theorem write.pre (hf : free x xs) (hw : write x σ u τ) : write x (xs ++ σ) u (xs ++ τ) := by
  induction xs with
  | nil => exact hw
  | cons head xs ih =>
    obtain ⟨y,v⟩ := head
    rw [write,List.cons_append,put,ite_eq_right (hf y v (.head _)),
      ih (fun k w hk => hf k w (.tail _ hk))]
    rfl

theorem write.here (hf : free x xs) :
    write x (xs ++ (x,u)::σ) v (xs ++ (x,v)::σ) :=
  pre hf (by simp [write,put])

theorem find.here (hf : free x xs) : find x (xs ++ (x,u)::σ) u := by
  rw [find,get_pre hf,Parser.get,ite_eq_left rfl]

theorem find.front (x : String) (u : Atom) (σ : Vars) : find x ((x,u)::σ) u := by
  simp [find,Parser.get]

theorem find.push (h : find x σ u) (hy : y ≠ x) : find x ((y,v)::σ) u := by
  rw [find,Parser.get,ite_eq_right hy,h]

theorem Clear.proof (h : Clear xs) :
    find "proof_cptr" (frame tm p n acc ps xs) (lit p) :=
  find.here fun k w hk => (h k w hk).1

theorem Clear.buf (h : Clear xs) :
    find "buf_len" (frame tm p n acc ps xs) (lit (tm+n)) := by
  rw [find,frame,get_pre (x := "buf_len") (xs := xs) (fun k w hk => (h k w hk).2.1)]
  rfl

theorem Clear.fr (h : Clear xs) :
    find "r" (frame tm p n acc ps xs) (lit r) := by
  rw [find,frame,get_pre (x := "r") (xs := xs) (fun k w hk => (h k w hk).2.2.1)]
  cases acc <;> rfl

theorem Clear.flag (h : Clear xs) :
    find "success" (frame tm p n acc ps xs) (.flag ps) := by
  rw [find,frame,get_pre (x := "success") (xs := xs) (fun k w hk => (h k w hk).2.2.2.1)]
  cases acc <;> rfl

theorem Clear.no_qe (h : Clear xs) :
    Parser.get "quotientEvaluator" (frame tm p n acc ps xs) = none := by
  rw [frame,get_pre (x := "quotientEvaluator") (xs := xs) (fun k w hk => (h k w hk).2.2.2.2)]
  cases acc <;> rfl

theorem Clear.update_proof (h : Clear xs) :
    write "proof_cptr" (frame tm p n acc ps xs) (lit a) (frame tm a n acc ps xs) :=
  write.here fun k w hk => (h k w hk).1

theorem Clear.update_buf (h : Clear xs) :
    write "buf_len" (frame tm p n acc ps xs) (lit (tm+a)) (frame tm p a acc ps xs) :=
  write.pre (fun k w hk => (h k w hk).2.1) (by rfl)

theorem Clear.inc_buf (h : Clear xs) :
    write "buf_len" (frame tm p n acc ps xs) (lit (tm+n+a)) (frame tm p (n+a) acc ps xs) := by
  rw [Nat.add_assoc]; exact h.update_buf

theorem Clear.inc_proof (h : Clear xs) (a : Nat) :
    Does tm 3 (frame tm p n acc ps xs)
      (yset "proof_cptr" (yop .add [yvar "proof_cptr",ylit a]))
      (frame tm (p+a) n acc ps xs) [] := set_add _ h.proof h.update_proof

theorem Clear.challenge (h : Clear xs) (ht : tm < cap) (hn : n < cap) (ha : a < cap) :
    Does tm 2 (frame tm p n acc ps xs)
      (yset "buf_len" (ycall "squeeze_to" [yvar "buf_len",ylit a]))
      (frame tm p 32 acc ps xs) [.squeeze tm n a] := squeeze h.buf h.update_buf ht hn ha

theorem Clear.point (h : Clear xs) (hn : tm+n < cap) (hp : p+96 < cap) :
    Does tm 2 (frame tm p n acc ps xs)
      (yset "buf_len" (ycall "common_uncompressed_g1" [yvar "buf_len",yvar "proof_cptr"]))
      (frame tm p (n+128) acc ps xs) [.point (tm+n) p] :=
  common_point h.buf h.proof h.inc_buf hn hp

theorem frame_length (tm p n : Nat) (acc : Bool) (ps : List Nat) (xs : Vars) :
    (frame tm p n acc ps xs).length = xs.length + ((base acc ps).length + 2) := by
  simp [frame]

theorem pop_eq (h : τ.length = σ.length) : pop σ τ = τ := by simp [pop,h]

theorem pop_cons (h : τ.length = σ.length) : pop σ ((x,u)::τ) = τ := by
  simp [pop,h]

theorem pop_frame (h : ys.length = xs.length) :
    pop (frame tm p n acc ps xs) (frame tm a b acc ps ys) = frame tm a b acc ps ys := by
  apply pop_eq
  rw [frame_length,frame_length,h]

theorem pop_frame_cons (h : ys.length = xs.length) :
    pop (frame tm p n acc ps xs) (frame tm a b acc ps ((x,u)::ys)) =
    frame tm a b acc ps ys := by
  apply pop_cons
  simp [frame,h]

#assert_axioms Clear.challenge [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
