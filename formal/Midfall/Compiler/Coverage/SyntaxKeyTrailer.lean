import Midfall.Compiler.Coverage.SyntaxKeyHeader

/-! The complete key block preserves the outer names and installs an exact payload cell. -/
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

theorem compare (ha : Free key boundary fs (flag xs v) h a 8)
    (hc : Free key boundary fs (flag xs v) h c 8) (hd : 16 ≤ d) :
    Free key boundary fs (flag xs v) h
      (.builtin .and [vkSucc,.builtin .eq [a,c]]) d :=
  Free.two (n := 12) rfl (flag_read (by decide)) (Free.two rfl ha hc (by decide) (by decide))
    (by decide) (by omega)

theorem trailer (f : KeyFacts R cs) (env : External key fs) :
    Runs key boundary fs (flag xs v) h (Solidity.checks R) (Keeps xs h) 147 := by
  obtain ⟨hl,hi,hn⟩ := (expectedConsts_lookup_vkWindow R.pv R.model).2
  rw [Solidity.checks,vkS10,vkS11,vkS12]
  simp only [vkSite,Render.consts,f.params.lookup hl,f.params.lookup hi,f.params.lookup hn]
  refine Exec.thenSet (n := 145) (compare (Atom.num _ (by decide)).free
    (Free.one (n := 2) rfl (Atom.num _ (by decide)).free (by decide) (by decide)) (by decide))
    (fun _ => ?_)
  refine Exec.thenSet (n := 144) (compare (Atom.num _ (by decide)).free
    (Free.one (n := 2) rfl (Atom.num _ (by decide)).free (by decide) (by decide)) (by decide))
    (fun _ => ?_)
  have ha (xs : Vars) :
      Atom key boundary fs xs h (.builtin .calldatasize []) .unknown 8 :=
    Atom.builtin (n := 1) (by decide) .nil rfl (by decide)
  refine Exec.thenSet (n := 143) (compare (ha _).free
    (Free.two (n := 2) rfl (Atom.num _ (by decide)).free (Atom.num _ (by decide)).free
      (by decide) (by decide)) (by decide)) (fun w => ?_)
  exact Exec.thenExact (guard_flag env f.errABI)
    ((Runs.nil ⟨⟨w,rfl⟩,rfl⟩).cost (by decide))

theorem body_ok (f : KeyFacts R cs) (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr)
    (env : External (some bytes) fs) (hv : get (flag xs v) "vk" = some .key) :
    Runs (some bytes) boundary fs (flag xs v) h (keyHeader R ++ Solidity.checks R)
      (Keeps xs (copyKey h (ptrAddr R.pv.memory.vkMptr) 1 R.pv.vk.len)) 156 :=
  Exec.thenExact ((guarded f hv env).cost (by decide))
    (Exec.thenExact ((copied f hv hp).cost (by decide))
      (headers f hp env (fun _ => trailer f env)))

theorem key_ok (f : KeyFacts R cs) (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr)
    (env : External (some bytes) fs) (hv : get (flag xs v) "vk" = some .key) :
    Runs (some bytes) boundary fs (flag xs v) h (keyBlock R)
      (fun ys k => (∃ w, ys = flag xs w) ∧ Saved (payload (ptrAddr R.pv.memory.vkMptr)
        R.pv.vk.len) k) 158 := by
  rw [Accumulator.key_block_eq]
  apply Exec.one _ (by decide)
  apply Exec.block (body_ok f hp env.push hv)
  rintro _ _ ⟨⟨w,rfl⟩,rfl⟩
  refine ⟨⟨w,?_⟩,Saved.copy _ _ _⟩
  simp only [restore,flag,List.length_cons,Nat.sub_self,List.drop_zero]

#assert_axioms compare [propext, Classical.choice, Quot.sound] native []
#assert_axioms trailer [propext, Classical.choice, Quot.sound] native []
#assert_axioms body_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Keys
