import Midfall.Compiler.Production.Report
import Midfall.Compiler.Ceremony.Complete

/-! Location of the exact public point, image membership and measured
agreement with the instantiated mathematical pairing. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Production

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.Yul
local instance queryG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance queryG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Release (Pinned.Request)
variable {p : PairingProduct} {origin : Origin} {name : String}
  {entry : Option Report} {f : Option Bytes} {query : Bytes}

private theorem last_frame {a b c d : Bytes}
    (h₁ : a.size = 128) (h₂ : b.size = 256)
    (h₃ : c.size = 128) (h₄ : d.size = 256) :
    bytesSlice (pairingFrame [(a,b),(c,d)]) 512 256 = d := by
  have flat : pairingFrame [(a,b),(c,d)] = bytesAppend (bytesAppend (bytesAppend a b) c) d := by
    change bytesAppend (bytesAppend Bytes.empty (bytesAppend a b)) (bytesAppend c d) = _
    apply ByteArray.ext
    simp only [bytesAppend,Array.append_assoc,show Bytes.empty.data = #[] from rfl,Array.empty_append]
  have len (x y : Bytes) : (bytesAppend x y).size = x.size + y.size := by
    change (x.data ++ y.data).size = _
    simp
  rw [flat,bytesSlice_window_after _ _ (by rw [len,len,h₁,h₂,h₃]) h₄.ge,
    ← h₄,bytesSlice_full]

theorem point_at (q : Ceremony.Input) : bytesSlice q.frame 512 256 = q.point.bytes :=
  last_frame (Backend.codec.eipWidth _) (g2foldToEip_size _)
    (Backend.codec.eipWidth _) (g2PointBytes_size q.point.raw)

/-- Facts about a *particular* recorded query. The caller proves
`Law p`, `Observed p entry` and `Represented entry` separately. -/
structure Measured (p : PairingProduct) (q : Bytes) : Prop where
  law : Law p
  size : q.size = 768
  reply : pairingOutput p q = some Ceremony.success
  image : ∃! s : G2fold, bytesSlice q 512 256 = g2foldToEip s

theorem measured (h : matchesReply origin name f entry = true)
    (law : Law p) (ho : Observed p entry) (hr : Represented entry) :
    ∃ q, f = some q ∧ Measured p q := by
  obtain ⟨q,hq,hs,hp,_,hi⟩ := exact_reply h ho hr
  exact ⟨q,hq,law,hs,hp,hi⟩

variable {bs : Bytes} {q : Ceremony.Input}

theorem Measured.typed (h : Measured p query) (hf : Ceremony.frameOf bs = some query) :
    ∃! x, Ceremony.Denotes bs x := by
  obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hf
  obtain ⟨s,hs,_⟩ := h.image
  rw [point_at] at hs
  have hd : Ceremony.Denotes bs (v.typed s) := ⟨v,s,hv,hs,rfl⟩
  exact ⟨_,hd,fun _ he => he.functional hd⟩

/-- The witness of encoding membership is independent of the pairing
operation's behavior on non-encoded points. -/
theorem Measured.attested (h : Measured p query) (hf : Ceremony.frameOf bs = some query) :
    Ceremony.Attested bs := by
  apply (Ceremony.oracle_iff h.law).mpr
  exact ⟨(h.typed hf).exists,query,hf,h.reply⟩

theorem Measured.mathematical (h : Measured p query) (hf : Ceremony.frameOf bs = some query) :
    Backend.product query = true := by
  obtain ⟨q,hq,hp⟩ := h.attested hf
  cases Option.some.inj (hq.symm.trans hf)
  exact hp

theorem Measured.consistent (h : Measured p q.frame) :
    ∃! s, q.Represents s ∧
      srsTauIsConsistent (P := pairingC) q.basis q.key.domain.getOmega s = true :=
  Ceremony.Input.attestation (h.mathematical (Ceremony.frame_encode (q := q)))

/-- Under the mathematical implementation the encoding membership and
the response both follow from the exact public pairing equation. -/
theorem of_mathematical (hq : q.Attested) : Measured Backend.product q.frame := by
  have f := Ceremony.frame_encode (q := q)
  refine ⟨concrete,q.frame_size,(Ceremony.response_iff f).mpr hq,?_⟩
  rw [point_at]
  exact Ceremony.Input.membership hq

/-- A genuine, checked reply exists on every represented consistent input.
This converse does not assume a recorded reply. -/
theorem of_consistent {s : G2fold} (law : Law p) (hs : q.Represents s)
    (hc : srsTauIsConsistent (P := pairingC) q.basis q.key.domain.getOmega s = true) :
    Measured p q.frame := by
  have h := (Ceremony.Input.attested_iff hs).mpr hc
  have reply := (Ceremony.Input.oracle_iff hs law).mpr h
  exact ⟨law,q.frame_size,(Ceremony.response_iff (Ceremony.frame_encode (q := q))).mpr reply,
    (of_mathematical h).image⟩

#assert_axioms point_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Measured.typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Measured.attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms Measured.mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Measured.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms of_mathematical [propext, Classical.choice, Quot.sound] native []
#assert_axioms of_consistent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Production

