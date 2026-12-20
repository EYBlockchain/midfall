import Midfall.Compiler.Transcript.Effects

/-! Lexical scope and symbolic variables of the parser. The caller's VK
binding remains opaque. Only the parser can update its success flag. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parser

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.LoweringV3 Midfall.LoweringV3.TranscriptRows
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Midfall.CheckedGenerator.Solidity

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open Midfall.Yul.Bridge (Dialect)
open Midfall.LoweringV3.VkWindow (wordFrom_cdWord)
open Direct (num word number_eval)
open Vm.Execution (Opcode Expr Stmt Block Code)

abbrev Vars := List (String × Atom)
abbrev Concrete := List (String × U256)

def bindings (cd : Bytes) (V : Concrete) (σ : Vars) : Concrete :=
  σ.map (fun (k,a) => (k,a.value cd)) ++ V

def get (x : String) : Vars → Option Atom
  | [] => none
  | (y,a) :: σ => if y = x then some a else get x σ

def put (x : String) (a : Atom) : Vars → Option Vars
  | [] => none
  | (y,v) :: σ => if y = x then some ((x,a) :: σ) else (put x a σ).map ((y,v) :: ·)

def pop (σ τ : Vars) : Vars := τ.drop (τ.length - σ.length)

def initial : Vars := [("success",.flag []),("r",.lit (word r))]

variable {c : ExternalCalls} {gas : ExternalGas} {cd : Bytes} {s t u : EvmState}
  {V : VEnv (Dialect c gas)} {funs : FunEnv (Dialect c gas)}
  {σ τ : Vars} {mem : Ram} {x : String} {a : Atom}

theorem bindings_initial (cd : Bytes) (addr : U256) :
    bindings cd [("vk",addr)] initial = (startLocals (c := c) (g := gas) addr) := by
  simp [bindings, initial, Atom.value, FieldWords, startLocals]

theorem get_sound (h : get x σ = some a) :
    VEnv.get (D := Dialect c gas) (bindings cd V σ) x = some (a.value cd) := by
  induction σ with
  | nil => contradiction
  | cons p σ ih =>
    obtain ⟨y,v⟩ := p
    rw [get] at h
    split at h
    · subst y
      cases h
      simp [VEnv.get,bindings]
    · rename_i hn
      simpa [VEnv.get,bindings,hn] using ih h

theorem put_sound (h : put x a σ = some τ) :
    VEnv.setMany (D := Dialect c gas) (bindings cd V σ) [x] [a.value cd] =
      bindings cd V τ := by
  change VEnv.set (D := Dialect c gas) (bindings cd V σ) x (a.value cd) = _
  induction σ generalizing τ with
  | nil => contradiction
  | cons p σ ih =>
    obtain ⟨y,v⟩ := p
    rw [put] at h
    change VEnv.set (D := Dialect c gas) ((y,v.value cd) :: bindings cd V σ) x (a.value cd) = _
    rw [VEnv.set]
    split at h
    · subst y
      cases h
      rw [ite_eq_left rfl]
      rfl
    · rename_i hn
      obtain ⟨ys,hy,rfl⟩ := Option.map_eq_some_iff.mp h
      rw [ite_eq_right hn,ih hy]
      rfl

theorem pop_sound (σ τ : Vars) :
    YulSemantics.restore (D := Dialect c gas) (bindings cd V σ) (bindings cd V τ) =
      bindings cd V (pop σ τ) := by
  simp only [YulSemantics.restore, bindings, pop, List.length_append,
    List.length_map, Nat.add_sub_add_right, List.map_drop]
  rw [List.drop_append_of_le_length (by rw [List.length_map]; exact Nat.sub_le _ _)]

#assert_axioms bindings_initial [propext, Classical.choice, Quot.sound] native []
#assert_axioms get_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms put_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms pop_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parser
