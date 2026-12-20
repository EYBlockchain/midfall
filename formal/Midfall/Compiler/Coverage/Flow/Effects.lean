import Midfall.Compiler.Parity.Syntax
import Midfall.Compiler.Coverage.Flow.Word

/-! The closed transfer of each memory and transcript primitive. -/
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

variable {σ τ : Vars} {x y : String} {p dst a b n tm : Nat} {e : Expr} {v : Val}
  {ps : List Nat} {u : Atom}

theorem transcript_init (tm : Nat) (σ : Vars) :
    Does tm 1 σ (ylet "buf_len" (ycall "transcript_init" [])) (("buf_len",lit tm)::σ) [] := by
  rintro (_ | f) hf
  · omega
  · rfl

theorem common_point (hb : find "buf_len" σ (lit a)) (hp : find "proof_cptr" σ (lit p))
    (hw : write "buf_len" σ (lit (a+128)) τ) (ha : a < cap) (hc : p+96 < cap) :
    Does tm 2 σ (yset "buf_len" (ycall "common_uncompressed_g1"
      [yvar "buf_len",yvar "proof_cptr"])) τ [.point a p] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yset,one,assign,ycall,rhs]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hb,variable_eq hp]
  have hi : invoke tm "common_uncompressed_g1" [box a,box p] =
      some (lit (a+128),[.point a p]) := by
    change (if "common_uncompressed_g1" = "common_uncompressed_g1" ∧ (word p).toNat + 96 < cap
      then some (Atom.lit (word a + word 128),[Effect.point (word a).toNat (word p).toNat])
      else none) = _
    rw [unpack ha,unpack (show p < cap by omega),word_add,ite_eq_left (by exact ⟨rfl,hc⟩)]
  simp only [hi,Option.bind_some,hw]

theorem squeeze (hb : find "buf_len" σ (lit (tm+n)))
    (hw : write "buf_len" σ (lit (tm+32)) τ) (ht : tm < cap) (hn : n < cap) (hd : dst < cap) :
    Does tm 2 σ (yset "buf_len" (ycall "squeeze_to" [yvar "buf_len",ylit dst]))
      τ [.squeeze tm n dst] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yset,one,assign,ycall,rhs]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hb,literal]
  have hi : invoke tm "squeeze_to" [box (tm+n),box dst] =
      some (lit (tm+32),[.squeeze tm n dst]) := by
    change some (Atom.lit (word tm + word 32),
      [Effect.squeeze (word tm).toNat (word (tm+n) - word tm).toNat (word dst).toNat]) = _
    rw [word_delta,unpack ht,unpack hn,unpack hd,word_add]
  simp only [hi,Option.bind_some,hw]

theorem common_word (hb : find "buf_len" σ (lit a)) (ha : a < cap)
    (hw : write "buf_len" σ (lit (a+32)) τ)
    (he : ∀ f, eval σ (f+2) e = some v) :
    Does tm 3 σ (yset "buf_len" (ycall "common_word" [yvar "buf_len",e])) τ [.store a v] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yset,one,assign,ycall,rhs]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hb,he]
  have hi : invoke tm "common_word" [box a,v] = some (lit (a+32),[.store a v]) := by
    change some (Atom.lit (word a + word 32),[Effect.store (word a).toNat v]) = _
    rw [word_add,unpack ha]
  simp only [hi,Option.bind_some,hw]

theorem mload (σ : Vars) (ha : a < cap) (f : Nat) :
    eval σ (f+2) (yop .mload [ylit a]) = some (.read a) := by
  change some (Val.read (word a).toNat) = _
  rw [unpack ha]

theorem store (tm : Nat) {w : Expr} (hd : dst < cap)
    (he : ∀ f, eval σ (f+3) w = some (box dst))
    (hv : ∀ f, eval σ (f+3) e = some v) :
    Does tm 4 σ (yexpr (yop .mstore [w,e])) σ [.store dst v] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yexpr,yop,one,perform]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,he,hv]
  change some (Result.mk σ [.store (word dst).toNat v]) = _
  rw [unpack hd]

theorem copy (tm : Nat) (hp : find "proof_cptr" σ (lit p)) (hc : p < cap) (hd : dst < cap)
    (he : ∀ f, eval σ (f+1) e = some (box dst)) :
    Does tm 2 σ (yexpr (yop .calldatacopy [e,yvar "proof_cptr",ylit 128])) σ [.copy dst p] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yexpr,yop,one,perform]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,he,variable_eq hp,literal]
  change some (Result.mk σ [.copy (word dst).toNat (word p).toNat]) = _
  rw [unpack hd,unpack hc]

theorem masked (σ : Vars) (ha : a < cap) (f : Nat) :
    eval σ (f+3) (yop .and [yop .mload [ylit a],ylit (2^128-1)]) = some (.masked a) := by
  rw [yop,eval]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,mload σ ha,literal]
  rfl

abbrev zero_guard (e : Expr) := yif (yop .iszero [e]) badScalar
abbrev in_range (x : String) := yop .lt [yvar x,yvar "r"]

theorem range_flag (hx : find x σ (.input p)) (hr : find "r" σ (lit r)) (f : Nat) :
    eval σ (f+2) (in_range x) = some (.atom (.flag [p])) := by
  rw [in_range,yop,eval]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hx,variable_eq hr]
  rfl

theorem guard_range (tm : Nat) (hx : find x σ (.input p)) (hr : find "r" σ (lit r)) :
    Does tm 3 σ (zero_guard (in_range x)) σ [.check [p]] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,zero_guard,yif,yop,one,guardStep,range_flag hx hr]
  simp only [Option.bind_eq_bind,Option.bind_some,guardAt,Parity.body_self,↓reduceIte]

theorem guard_flag (tm : Nat) (hs : find "success" σ (.flag ps)) :
    Does tm 2 σ (zero_guard (yvar "success")) σ [.check ps] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,zero_guard,yif,yop,one,guardStep,variable_eq hs]
  simp only [Option.bind_eq_bind,Option.bind_some,guardAt,Parity.body_self,↓reduceIte]

theorem guard_eq (tm : Nat) (hp : find "proof_cptr" σ (lit p)) (b : Block) :
    Does tm 3 σ (yif (yop .iszero [yop .eq [yvar "proof_cptr",ylit p]]) b) σ [] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yif,yop,one,guardStep,yop,eval]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hp,literal]
  change guardAt σ b (.atom (.lit (b2w (word p = word p)))) = _
  simp [guardAt,b2w,plain]

theorem set_flag (tm : Nat) (hs : find "success" σ (.flag ps))
    (hx : find x σ (.input p)) (hr : find "r" σ (lit r))
    (hw : write "success" σ (.flag (ps ++ [p])) τ) :
    Does tm 4 σ (yset "success" (yop .and [yvar "success",in_range x])) τ [] := by
  intro fuel hf
  obtain ⟨f,rfl⟩ := Nat.exists_eq_add_of_le' hf
  rw [execute,step,yset,one,assign,rhs_builtin,plainArg,yop,eval]
  simp only [args,Option.bind_eq_bind,Option.bind_some,Option.pure_def,variable_eq hs,
    range_flag hx hr]
  change (put "success" (.flag (ps ++ [p])) σ >>= fun ν => some (Result.mk ν [])) = _
  rw [hw]
  rfl

#assert_axioms set_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms common_point [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
