import Midfall.Compiler.Coverage.SyntaxKeyTrailer
import Midfall.Compiler.Coverage.SyntaxRawCheck
import Midfall.Compiler.Decider.Program

/-! The complete verifier prefix installs the modulus and exact copied verification key. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Keys
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Midfall Midfall.Generator Midfall.Halo2 Midfall.Assumptions Midfall.Lowering
open Midfall.LoweringV2 (Render)
open Midfall.LoweringV2.Blocks.VkLoading
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV3.VkWindow Midfall.LoweringV3.VkClean
open Source (Table)
open Accumulator (KeyFacts keyBlock keyHeader)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {R : Render r G₁ G₂ Gₜ} {cs : Table} {bytes : List UInt8}

variable {v u w : Permissions.Value}

open Midfall.LoweringV3 (pfxTail)
open Decider (definitions preload memoryGuard)

def live (xs : Vars) := flag (("r",.number Vm.Execution.modulus) :: xs) (.number 1)

def Active (xs : Vars) : Prop :=
  get xs "r" = some (.number Vm.Execution.modulus) ∧ "success" ∈ keys xs

theorem defs_ok (hb : definitions b = true) :
    Runs key boundary fs xs h b (Keep xs) (b.length + 2) := by
  induction b generalizing h with
  | nil => exact (Runs.nil rfl).cost (by decide)
  | cons s b ih =>
    simp only [definitions,List.all_cons,Bool.and_eq_true] at hb
    have hx := hb.1
    cases s <;> try contradiction
    simp only [List.length_cons]
    exact Exec.thenKeep (Exec.funDef (n := b.length+2) (post := Keep xs) rfl (by omega)) (fun k => by
      exact ih hb.2 (h := k))

theorem live_ok : Runs key boundary fs xs h pfxTail (Keep (live xs)) 10 := by
  apply Exec.thenKeep (Exec.fixed (Atom.num _ (by decide)))
  intro k
  apply Exec.thenKeep (Exec.fixed (Atom.lit (.bool true) (by decide)))
  intro m
  exact (Runs.nil rfl).cost (by decide)

theorem load (f : KeyFacts R cs) (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr)
    (env : External (some bytes) fs) (hv : get xs "vk" = some .key) :
    Runs (some bytes) boundary fs (live xs) h (keyBlock R)
      (fun ys k => Active ys ∧ Saved (payload (ptrAddr R.pv.memory.vkMptr) R.pv.vk.len) k) 158 := by
  apply Runs.weaken (key_ok f hp env (xs := ("r",.number Vm.Execution.modulus) :: xs)
    (v := .number 1) (by exact hv)) _ le_rfl
  rintro _ _ ⟨⟨w,rfl⟩,hs⟩
  exact ⟨⟨rfl,List.mem_cons_self⟩,hs⟩

theorem first_line (ht : R.pv.memory.transcriptMptr = boundary) :
    memoryGuard R = [spillGuard] := by
  rw [memoryGuard,ht]
  rfl

theorem preload_ok (f : KeyFacts R cs) (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr)
    (ht : R.pv.memory.transcriptMptr = boundary) (sh : PointCheck.Shape R.pv)
    (hb : definitions b = true) (env : External (some bytes) fs)
    (hv : get xs "vk" = some .key) :
    Runs (some bytes) boundary fs xs h (preload R b)
      (fun ys k => Active ys ∧ Saved (payload (ptrAddr R.pv.memory.vkMptr) R.pv.vk.len) k)
      (b.length+(PointCheck.plan R.pv).prefixG1Count+256) := by
  simp only [preload,first_line ht,List.append_assoc,List.cons_append,List.nil_append]
  apply Exec.thenKeep (spill_ok.cost (by omega))
  intro k
  apply Runs.keeping (defs_ok hb) _ (n := (PointCheck.plan R.pv).prefixG1Count+220)
    (by omega) (by omega)
  intro k
  apply Runs.keeping live_ok _ (n := (PointCheck.plan R.pv).prefixG1Count+210)
    (by omega) (by change 2+_ ≤ _; omega)
  intro k
  exact (raw_points sh hp).keeping (fun _ => load f hp env hv) (by omega)
    (by change 1 + 158 ≤ _; omega)

#assert_axioms defs_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms live_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms load [propext, Classical.choice, Quot.sound] native []
#assert_axioms first_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms preload_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Keys
