import Midfall.Compiler.Coverage.SyntaxKeyText

/-! The whole Yul key constructor is well scoped at constant depth.
Its instruction stream grows only by adding numeric stores. -/
set_option autoImplicit false
set_option maxRecDepth 4096
namespace Midfall.CheckedGenerator.Coverage.Syntax.Key

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Source.Key (addr store stores close ast)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator (Line)

private def localCtx : Ctx := Ctx.root [] ["payload","runtime"]
private def run := regionCheck 63

private theorem no_fun (ws : List Word256) (i len : Nat) :
    prototypes (stores ws i ++ [close len]) = [] := by
  induction ws generalizing i with
  | nil => rfl
  | cons w ws ih => exact ih _

private theorem store_ok (i : Nat) (w : Word256) (h : i < 2^256) :
    Scope.lineCheck run localCtx (store i w) (store i w) = true := by
  have hw : w.toNat < 2^256 := w.isLt
  change readCheck expressionAllowance localCtx 0 _ _ = true
  simp only [addr,Direct.num,readCheck,List.zip_cons_cons,List.zip_nil_left,
    List.all_cons,List.all_nil,LiteralOK,Bool.and_eq_true,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals first | exact trivial | assumption | rfl | decide

private theorem close_ok {len : Nat} (h : len < 2^256) :
    Scope.lineCheck run localCtx (close len) (close len) = true := by
  change readCheck expressionAllowance localCtx 0 _ _ = true
  simp only [Direct.num,readCheck,List.zip_cons_cons,List.zip_nil_left,
    List.all_cons,List.all_nil,LiteralOK,Bool.and_eq_true,decide_eq_true_eq]
  repeat' apply And.intro
  all_goals first | exact trivial | assumption | rfl | decide

private theorem check_tail (ws : List Word256) (i len : Nat) (h : len < 2^256)
    (hi : i+32*ws.length ≤ len) :
    spineCheck run localCtx (stores ws i ++ [close len]) (stores ws i ++ [close len]) = true := by
  induction ws generalizing i with
  | nil => exact Bool.and_eq_true_iff.mpr ⟨close_ok h,rfl⟩
  | cons w ws ih =>
    rw [List.length_cons] at hi
    rw [stores,List.cons_append,spineCheck,Bool.and_eq_true]
    exact ⟨store_ok _ _ (by omega),ih (i+32) (by omega)⟩

theorem scope_ok {vk : Halo2VerifyingKey} (h : vk.runtimeLen < 2^200) :
    checkRegion [] [] (ast vk) (ast vk) = true := by
  let ws := Source.Key.words vk
  have hl : 0 + 32*ws.length ≤ vk.runtimeLen := by
    change 0 + 32*((vk.constants.map (·.2)) ++ vk.fixedComms.flatMap pointWords ++
      vk.permutationComms.flatMap pointWords).length ≤ _
    rw [List.length_append,List.length_append,List.length_map,point_size,point_size,
      Halo2VerifyingKey.runtimeLen,Halo2VerifyingKey.len,vkRuntimePrefixLen]
    omega
  have tail := check_tail ws 0 vk.runtimeLen (by omega) hl
  have hp : prototypes (ast vk) = [] := no_fun ws 0 vk.runtimeLen
  rw [checkRegion,Bool.and_eq_true]
  refine ⟨rfl,?_⟩
  change regionCheck (63+1) _ _ _ = _
  rw [regionCheck,Ctx.enter,hp,Bool.and_eq_true]
  refine ⟨rfl,?_⟩
  rw [ast,spineCheck,spineCheck,spineCheck]
  exact Bool.and_eq_true_iff.mpr ⟨by
    delta Scope.lineCheck Ctx.instDecidableFresh
    rw [Lex.safe_eq]
    decide +kernel,Bool.and_eq_true_iff.mpr
    ⟨by
      delta Scope.lineCheck Ctx.instDecidableFresh
      rw [Lex.safe_eq]
      decide +kernel,Bool.and_eq_true_iff.mpr ⟨by decide +kernel,tail⟩⟩⟩

structure Parsed (vk : Halo2VerifyingKey) (src : Bytes) : Prop where
  parsed : Source.key src = some (ast vk)
  program : Source.Key.check src vk = true
  spelling : Scope.keyCheck src = true

theorem parse {vk : Halo2VerifyingKey} (h : Comments vk) (bound : vk.runtimeLen < 2^200)
    (ptr : vk.constructorPayloadMptr = 128) :
    Parsed vk (renderHalo2VerifyingKey vk).toUTF8 := by
  obtain ⟨p,v⟩ := Lex.key_scoped (scope_ok bound) (source h bound ptr)
  exact ⟨p,Lex.key_checked bound p,v⟩

#assert_axioms parse [propext, Classical.choice, Quot.sound] native []
#assert_axioms scope_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Key
