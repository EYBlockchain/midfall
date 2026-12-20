import Midfall.Compiler.Coverage.SyntaxPcsRegion
import Midfall.Compiler.Opening.Program
import Midfall.Compiler.Opening.Control
import Midfall.Compiler.Coverage.Flow.PcsCodeBlocks

/-! A joint state for PCS symbolic replay and access analysis. Only exact address values must agree. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

inductive Reading where
  | known (n : Nat)
  | free (v : Vm.Execution.Value)

def tag (p : Nat) := BitVec.ofNat 256 p

def Reading.value : Reading → Vm.Execution.Value
  | .known n => .lit (tag n)
  | .free v => v

def Reading.Agrees : Reading → Permissions.Value → Prop
  | .known n, w => w = .number (tag n)
  | .free _, _ => True

def Reading.field (t : Vm.Term) := Reading.free (.field t)
def Reading.literal (n : Nat) := Reading.free (.lit (tag n))

abbrev Locals := List (String × Reading)
abbrev Table := List (Nat × Nat)

def erase (ls : Locals) : Vm.Execution.Locals :=
  ls.map (fun (x,v) => (x,v.value))

structure State where
  vars : Locals
  heap : Opening.Heap
  guards : List Vm.Term := []
  table : Table := []

def State.machine (s : State) : Opening.Machine := ⟨erase s.vars,s.heap⟩

def State.pop (s t : State) : State :=
  {t with vars := t.vars.drop (t.vars.length - s.vars.length)}

def State.push (s : State) (x : String) (v : Reading) : State :=
  {s with vars := (x,v) :: s.vars}

def State.effect (s : State) (heap : Opening.Heap) (table : Table := []) : State :=
  {s with heap,table}

structure Ambient where
  key : Option (List UInt8)
  fs : Permissions.Funs
  base : Names
  external : Access.External key fs
  success : "success" ∈ base
  modulus : "r" ∈ base

def Ambient.push (amb : Ambient) : Ambient :=
  {amb with fs := []::amb.fs, external := amb.external.push}

inductive Aligned (base : Names) : Locals → Permissions.Vars → Prop where
  | nil {xs} (h : Access.keys xs = base) : Aligned base [] xs
  | cons {ls xs x v w} (h : Reading.Agrees v w) (hs : Aligned base ls xs) :
      Aligned base ((x,v)::ls) ((x,w)::xs)

def Tracks (_amb : Ambient) (tab : Table) (h : Permissions.Heap) : Prop :=
  ∀ p v, (p,v) ∈ tab →
    h.find? (fun c => decide (c.Covers p)) = some ⟨p,.word (tag v)⟩

structure Holds (amb : Ambient) (s : State) (xs : Permissions.Vars) (h : Permissions.Heap) : Prop where
  vars : Aligned amb.base s.vars xs
  table : Tracks amb s.table h

variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

theorem State.pop_machine (s t : State) : (s.pop t).machine =
    {t.machine with vars := Vm.Execution.restore s.machine.vars t.machine.vars} := by
  simp only [State.machine,State.pop,erase,Vm.Execution.restore,List.map_drop,List.length_map]

theorem Aligned.keys (ha : Aligned base ls xs) :
    Access.keys xs = ls.map Prod.fst ++ base := by
  induction ha with
  | nil h => exact h
  | cons _ _ ih => exact congrArg (_ :: ·) ih

theorem Aligned.length (ha : Aligned base ls xs) : xs.length = ls.length + base.length := by
  simpa only [Access.keys,List.length_map,List.length_append] using congrArg List.length ha.keys

theorem Aligned.drop (ha : Aligned base ls xs) (hn : n ≤ ls.length) :
    Aligned base (ls.drop n) (xs.drop n) := by
  induction ha generalizing n with
  | nil h => cases Nat.eq_zero_of_le_zero hn; exact .nil h
  | cons h hs ih =>
    cases n with
    | zero => exact .cons h hs
    | succ n => exact ih (Nat.le_of_succ_le_succ hn)

theorem Aligned.restore (ha : Aligned base ls xs) (hb : Aligned base ks ys) :
    Aligned base (ks.drop (ks.length - ls.length)) (Permissions.restore xs ys) := by
  rw [Permissions.restore,ha.length,hb.length,Nat.add_sub_add_right]
  exact hb.drop (Nat.sub_le ..)

theorem Holds.read (ha : Holds amb s xs h) (ht : (p,q) ∈ s.table) :
    Permissions.read amb.key h p = .number (tag q) := by
  rw [Permissions.read,ha.table _ _ ht]
  rfl

theorem Holds.push (ha : Holds amb s xs h) (hv : v.Agrees v₀) :
    Holds amb (s.push x v) ((x,v₀)::xs) h := ⟨.cons hv ha.vars,ha.table⟩

theorem Holds.inner (ha : Holds amb s xs h) : Holds amb.push s xs h := ⟨ha.vars,ha.table⟩

theorem Holds.pop {h' : Permissions.Heap} (ha : Holds amb s xs h)
    (hb : Holds amb.push t ys h') :
    Holds amb (s.pop t) (Permissions.restore xs ys) h' := ⟨ha.vars.restore hb.vars,hb.table⟩

theorem Holds.empty (amb : Ambient) (h : Permissions.Heap) (hk : Access.keys xs = amb.base)
    (heap : Opening.Heap) (gs : List Vm.Term) : Holds amb ⟨[],heap,gs,[]⟩ xs h :=
  ⟨.nil hk,fun _ _ hx => by cases hx⟩

theorem Holds.same (ha : Holds amb s xs h) (hv : s.vars = []) (hk : Access.keys ys = amb.base) :
    Access.Same ys xs h := by rw [Access.Same,ha.vars.keys,hv,hk]; rfl

#assert_axioms Holds.pop [propext, Classical.choice, Quot.sound] native []

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
