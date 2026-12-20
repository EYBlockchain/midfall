import Midfall.Compiler.Coverage.SyntaxPureCheck
import Midfall.Compiler.Accumulator.KeyGuard

/-! Successful analysis of key guards and of the exact key-payload copy. -/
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
open Midfall.LoweringV2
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

theorem guard_eval (f : KeyFacts R cs) (hv : get xs "vk" = some .key) :
    Free key boundary fs xs h (vkGuard R.consts) 146 := by
  have hn := f.params.lookup (expectedConsts_lookup_EXPECTED_VK_LENGTH _ _ f.arm)
  have hc := f.params.lookup (expectedConsts_lookup_EXPECTED_VK_CODEHASH_WORD _ _ f.arm)
  rw [vkGuard,vkVk0_var R]
  simp only [vkSite,Render.consts,hn,hc]
  exact Free.one (n := 120) rfl (Free.two (n := 18) rfl
    (Free.two (n := 10) rfl (Free.one (n := 2) rfl (Atom.var hv (by decide)).free
      (by decide) (by decide)) (Atom.num _ (by decide)).free (by decide) (by decide))
    (Free.two (n := 10) rfl (Free.one (n := 2) rfl (Atom.var hv (by decide)).free
      (by decide) (by decide)) (Atom.num _ (by decide)).free (by decide) (by decide))
    (by decide) (by decide)) (by decide) (by decide)

theorem guarded (f : KeyFacts R cs) (hv : get xs "vk" = some .key) (env : External key fs) :
    Exec key boundary fs xs h (vkS1 R.consts) (Exact xs h) 147 := by
  apply env.failIf (guard_eval f hv) _ (by decide)
  simp only [vkSite,f.errVK]
  exact (Atom.num _ (by decide)).free

theorem copy_eval (hv : get xs "vk" = some .key) (hp : boundary ≤ p) (hu : p+n < 2^256) :
    Eval (some bytes) boundary fs xs h (.builtin .extcodecopy [.var "vk",num p,num 1,num n])
      (fun vs k => vs = [] ∧ k = copyKey h p 1 n) 10 := by
  refine Eval.operands (n := 2) (by decide)
    (.cons (Atom.var hv (by decide)) (.cons (Atom.num _ (by decide))
      (.cons (Atom.num _ (by decide)) (.cons (Atom.num _ (by decide)) .nil)))) ?_ (by simp)
  have hr : Range boundary p n := .inr (.inr ⟨hp,hu.le⟩)
  change Finishes (opKey (some bytes) boundary h
    [.key,.number (word p),.number (word 1),.number (word n)]) _
  simp only [opKey,Option.isSome_some,word_nat (show p < 2^256 by omega),
    word_nat (show n < 2^256 by omega),hr,decide_true,Bool.and_self,ite_true]
  exact .inr ⟨_,_,rfl,rfl,rfl⟩

theorem copied (f : KeyFacts R cs) (hv : get xs "vk" = some .key)
    (hp : boundary ≤ ptrAddr R.pv.memory.vkMptr) :
    Exec (some bytes) boundary fs xs h (vkS2 R.consts)
      (Exact xs (copyKey h (ptrAddr R.pv.memory.vkMptr) 1 R.pv.vk.len)) 11 := by
  have hd := f.params.lookup (expectedConsts_lookup_vkWindow _ _).1
  have hn := f.params.lookup (expectedConsts_lookup_payload _ _ f.arm)
  rw [vkS2,vkVk0_var R]
  simp only [vkSite,Render.consts,hd,hn]
  exact Exec.effect (copy_eval hv hp f.layout.2.2.2) (fun _ _ hh => ⟨rfl,hh.2⟩)

#assert_axioms guard_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms guarded [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms copied [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Keys
