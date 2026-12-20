import Midfall.Compiler.Ceremony.Oracle

/-! Completeness on the image of the typed compiler. Every successful
typed compilation has one canonical public-point input. The public
pairing check holds for that input and the same artifact results. This
argument is mathematical and never invokes the public-test file codec. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release
open Solidity (Mode)

variable {x : Pinned.Request} {bs other : Bytes} {q : Input} {s : G2fold}
  {fuel : Nat} {m : Mode} {a : Artifact} {opts : Optimized.Options}

/-- Erase the semantic representative from the mathematical input.
Used only in proofs of existence and uniqueness. -/
private noncomputable def image (x : Pinned.Request) : Input :=
  ⟨x.key,x.basis,⟨(g2foldFrame x.sG2).1,readG2_point x.sG2⟩,x.instances,x.tag⟩

private theorem image_decodes (x : Pinned.Request) : Denotes (encode (image x)) x :=
  ⟨image x,x.sG2,decode_encode _,rfl,rfl⟩

private theorem image_typed (hs : q.Represents s) : image (q.typed s) = q := by
  let p : Point := ⟨(g2foldFrame s).1,readG2_point s⟩
  have a : Point.parse (g2foldToEip s) = some p := Point.parse_bytes p
  have b : Point.parse (g2foldToEip s) = some q.point := Point.parse_iff.mpr hs
  have e := Option.some.inj (a.symm.trans b)
  change Input.mk q.key q.basis p q.instances q.tag = q
  rw [e]

private theorem image_eq (hx : Denotes bs x) : encode (image x) = bs := by
  obtain ⟨q,s,hd,hs,rfl⟩ := hx
  rw [image_typed hs]
  exact decode_iff.mp hd

theorem Denotes.injective (hx : Denotes bs x) (hy : Denotes other x) : bs = other :=
  (image_eq hx).symm.trans (image_eq hy)

theorem encodable (x : Pinned.Request) : ∃! bs, Denotes bs x :=
  ⟨_,image_decodes x,fun _ h => h.injective (image_decodes x)⟩

theorem Input.attested_of_success (hs : q.Represents s)
    (h : Release.compile fuel (q.model s) m = some a) : q.Attested := by
  apply (Input.attested_iff hs).mpr
  unfold srsTauIsConsistent
  dsimp only
  apply (decideBool_eq_true_iff _).mpr
  exact congrArg Additive.toMul (Release.coherent h).pairing

theorem attested_of_success (hx : Denotes bs x) (h : Pinned.generate fuel x m = some a) :
    Attested bs := by
  obtain ⟨q,s,hd,hs,rfl⟩ := hx
  exact (attested_iff hd).mpr (Input.attested_of_success hs (fuel := fuel) (m := m) (a := a) h)

theorem complete (hx : Denotes bs x) :
    Pinned.generate fuel x m = some a ↔ Attested bs ∧ generate fuel bs m = some a := by
  constructor
  · intro h
    have hτ := attested_of_success hx h
    exact ⟨hτ,(generate_eq hτ hx).trans h⟩
  · rintro ⟨hτ,h⟩
    exact (generate_eq hτ hx).symm.trans h

theorem optimized_complete (hx : Denotes bs x) :
    Optimized.compile fuel x.input opts = some a ↔
      Attested bs ∧ generateOptimized fuel bs opts = some a := by
  constructor
  · intro h
    obtain ⟨ref,hr,_⟩ := Optimized.base h
    have hτ := attested_of_success hx (fuel := fuel) (m := .direct) (a := ref) hr
    exact ⟨hτ,(generateOptimized_eq hτ hx).trans h⟩
  · rintro ⟨hτ,h⟩
    exact (generateOptimized_eq hτ hx).symm.trans h

/-- No restriction on the image of the typed compiler beyond its own
success. The same public input works for every mode and budget. -/
theorem full_domain (x : Pinned.Request) :
    ∃! bs, Denotes bs x ∧
      (∀ fuel m a, Pinned.generate fuel x m = some a ↔
        Attested bs ∧ generate fuel bs m = some a) ∧
      (∀ fuel opts a, Optimized.compile fuel x.input opts = some a ↔
        Attested bs ∧ generateOptimized fuel bs opts = some a) := by
  obtain ⟨b,hb,hu⟩ := encodable x
  exact ⟨b,⟨hb,fun _ _ _ => complete hb,fun _ _ _ => optimized_complete hb⟩,
    fun _ hi => hu _ hi.1⟩

#assert_axioms Denotes.injective [propext, Classical.choice, Quot.sound] native []
#assert_axioms encodable [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.attested_of_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms attested_of_success [propext, Classical.choice, Quot.sound] native []
#assert_axioms complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_complete [propext, Classical.choice, Quot.sound] native []
#assert_axioms full_domain [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

