import Midfall.Compiler.Decider.DeployAbi

/-! Actual constructor-memory addresses of both decoded words. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul.Bridge (Dialect Obs)
open Midfall.Yul (PairingProduct)
open Midfall.LoweringV2 (callsOf wordToBytesBE_size)
open YulSemantics.EVM
open Source (Verifier)
open Shell (Pin)

namespace Deploy

variable {pin : Pin} {v : Verifier} {p : Evaluator.Pin} {W : ExecEnv}
  {src args : Bytes} {addr q : U256} {qe : Option U256}

private theorem load_after (W : ExecEnv) (pre suf : Bytes) (a : U256) :
    loadWord (Constructor.entry W (pre ++ (wordToBytesBE a ++ suf))).memory (160 + pre.size) = a := by
  have hsize : pre.size + 32 ≤ (pre ++ (wordToBytesBE a ++ suf)).size := by
    rw [ByteArray.size_append, ByteArray.size_append,wordToBytesBE_size]
    omega
  unfold Constructor.entry
  dsimp only
  rw [Yul.Word.loadWord_copyInto _ _ _ _ _ _ (by omega),Nat.add_sub_cancel_left,Nat.zero_add,
    LoweringV3.VkWindow.wordFrom_cdWord,cdWord_eq_bytesToNatBE_of_take hsize,
    Lowering.bytesTake_append_right (le_refl _),Nat.sub_self,
    Lowering.bytesTake_append_left (by rw [wordToBytesBE_size]),
    bytesTake_whole_of_size (wordToBytesBE_size a),Option.getD_some,wordToBytesBE,
    bytesToNatBE_natToBytesBE,Midfall.pow_256_32,Nat.mod_eq_of_lt a.isLt]
  simp

def base : Pin → Nat
  | none => 160
  | some _ => 192

/-- Both accepted words are present at the offsets used by the ABI.
The second address lives strictly after the additional immutable. -/
theorem address_loads (W : ExecEnv) (h : decode pin args = some (addr,qe)) :
    loadWord (entry pin W args).memory (base pin) = addr ∧
    ∀ q, qe = some q → loadWord (entry pin W args).memory (base pin + 32) = q := by
  obtain ⟨ha,_hq,shape,s,rfl⟩ := decode_iff.mp h
  cases pin <;> cases qe
  · exact ⟨Constructor.address_load (by rw [reserve,encode,Constructor.decode_suffix,ite_eq_left ha]) W,by simp⟩
  · cases shape
  · cases shape
  · rename_i p q
    rw [entry,reserve,encode,ByteArray.append_assoc,base]
    have hv := load_after W (wordToBytesBE 0) (wordToBytesBE q ++ s) addr
    rw [wordToBytesBE_size] at hv
    refine ⟨hv,?_⟩
    intro y he
    cases he
    have hq := load_after W (wordToBytesBE 0 ++ wordToBytesBE addr) s q
    rw [ByteArray.size_append,wordToBytesBE_size,wordToBytesBE_size,
      ByteArray.append_assoc] at hq
    exact hq

#assert_axioms address_loads [propext, Classical.choice, Quot.sound] native []

end Deploy

end Midfall.CheckedGenerator.Decider

