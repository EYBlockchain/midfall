import Midfall.Compiler.Decider.Detect

/-! The two-address scanner extends every successful scan of the earlier Solidity grammar. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions


open Source (Verifier)
open Parity (Token)
namespace Shell

private theorem read_old {cs : List Char} {comment : Bool} {word : List Char}
    {acc ts : List Token} (h : Parity.scan cs comment word acc = some ts) :
    readTokens cs comment word acc = some ts := by
  induction cs,comment,word,acc using Parity.scan.induct with
  | case1 | case2 =>
    rw [Parity.scan] at h
    rw [readTokens]
    exact h
  | case3 _ _ _ _ hn ih =>
    rw [Parity.scan,ite_eq_left hn] at h
    rw [readTokens,ite_eq_left hn]
    exact ih h
  | case4 _ _ _ _ hn hc ih =>
    rw [Parity.scan,ite_eq_right hn,ite_eq_left hc] at h
    rw [readTokens,ite_eq_right hn,ite_eq_left hc]
    exact ih h
  | case5 _ _ _ _ hn hc =>
    rw [Parity.scan,ite_eq_right hn,ite_eq_right hc] at h
    cases h
  | case6 _ _ _ ih | case7 _ _ _ ih | case8 _ _ _ ih | case9 _ _ _ ih | case10 _ _ _ ih =>
    rw [Parity.scan] at h
    rw [readTokens]
    obtain ⟨xs,hw,hr⟩ := Option.bind_eq_some_iff.mp h
    exact Option.bind_eq_some_iff.mpr ⟨xs,hw,ih xs hr⟩
  | case11 _ _ _ hm hv =>
    rw [Parity.scan] at h
    rw [readTokens]
    obtain ⟨xs,hw,hr⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨xs,hw,?_⟩
    split at hr
    · rename_i e
      rw [ite_eq_left e]
      exact hm xs hr
    · rename_i e
      rw [ite_eq_right e]
      split at hr
      · rename_i e'
        rw [ite_eq_left e']
        exact hv xs hr
      · cases hr
  | case12 _ _ _ _ a b c d e f hw ih =>
    rw [Parity.scan.eq_10 _ _ _ _ a b c d e f,ite_eq_left hw] at h
    rw [readTokens.eq_10 _ _ _ _ a b c d e f,ite_eq_left hw]
    exact ih h
  | case13 _ _ _ _ a b c d e f hw hs hp =>
    rw [Parity.scan.eq_10 _ _ _ _ a b c d e f,ite_eq_right hw] at h
    rw [readTokens.eq_10 _ _ _ _ a b c d e f,ite_eq_right hw]
    obtain ⟨xs,hw,hr⟩ := Option.bind_eq_some_iff.mp h
    refine Option.bind_eq_some_iff.mpr ⟨xs,hw,?_⟩
    split at hr
    · rename_i h
      rw [ite_eq_left h]
      exact hs xs hr
    · rename_i h
      rw [ite_eq_right h]
      split at hr
      · rename_i h'
        rw [ite_eq_left h']
        exact hp xs hr
      · cases hr

variable {src : Bytes} {ts : List Token} {v : Verifier} {files : Scope.Files}

theorem scan_old (h : Parity.Scanned src ts) : scan src = some ts := by
  obtain ⟨s,hs,hr⟩ := h.original
  rw [scan,hs]
  exact read_old hr

theorem verifier_old (h : Parity.Scanned src ts) :
    verifier none src = Source.verifier src := by
  rw [verifier,scan_old h,Source.verifier,h.normalized]
  rfl

theorem checked_old (f : Scope.Checked files) :
    ∃ v, Source.verifier files.1 = some v ∧ Checked none files.1 v := by
  obtain ⟨v,ts,hp,hs,hh,hv⟩ := f.verifier
  refine ⟨v,hp,⟨hv.probe,hv.first,hv.second⟩,(verifier_old hs.scanned).trans hp,
    ts,scan_old hs.scanned,?_,hh,hs.exact⟩
  exact ⟨fun t ht => Or.inl (hs.stream.1 t ht),hs.stream.2.1,hs.stream.2.2.1,
    hs.scanned.pragma,hs.stream.2.2.2.2⟩

theorem detect_old (f : Scope.Checked files) : detect files.1 = none := by
  obtain ⟨_,_,h⟩ := checked_old f
  exact h.detected

end Shell

#assert_axioms Shell.scan_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.verifier_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.checked_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shell.detect_old [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider

