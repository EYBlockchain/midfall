import Midfall.Compiler.Request.Format

/-! Small executable checks independent of a particular circuit. These
exercise byte layout and malformed fields. They supplement the generic
kernel proofs in `Request.Format`. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Request

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

namespace Regression

private def round {α : Type} (c : Codec α) (x : α) : Bool :=
  let bs := c.encode x
  match c.decode bs with
  | some y => decide (c.encode y = bs)
  | none => false

private def expression : Expression (Fr r) :=
  .scaled
    (.sum
      (.negated (.product (.constant 17) (.selector ⟨32,true⟩)))
      (.product
        (.sum (.fixed ⟨none,2,.cur⟩) (.instance ⟨some 11,0,.prev⟩))
        (.sum (.advice ⟨some 93,7,.value (-4),⟨2⟩⟩) (.challenge ⟨3,⟨2⟩⟩))))
    (-1)

def check : Bool :=
  Codec.natural.put 0 == [0] &&
  Codec.natural.put 127 == [127] &&
  Codec.natural.put 128 == [128,1] &&
  Codec.natural.put 16384 == [128,128,1] &&
  Codec.integer.put (-1) == [1] && Codec.integer.put 1 == [2] &&
  round Codec.integer (-(2^137 : Int)) &&
  Codec.rotation.put .next == [1] &&
  Codec.rotation.put (.value 1) == [3,2] &&
  round Codec.expression expression &&
  round Codec.utf8 "phase λ 💠" &&
  round Codec.scalar (-1) &&
  (Codec.scalar.decode (natToBytesBE r 32)).isNone &&
  (Codec.natural.decode (pack [128])).isNone &&
  (Codec.natural.decode (pack [128,0])).isNone &&
  (Codec.natural.array.decode (pack [128,128,128,1])).isNone &&
  (Codec.boolean.decode (pack [2])).isNone &&
  (Codec.natural.option.decode (pack [2])).isNone &&
  (Codec.rotation.decode (pack [4])).isNone &&
  (Codec.kind.decode (pack [3])).isNone &&
  (Codec.expression.decode (pack [1,10])).isNone &&
  (Codec.expression.decode (pack [1,7])).isNone &&
  (Codec.utf8.decode (pack [2,192,128])).isNone &&
  (decode (pack (unpack magic ++ [0]))).isNone &&
  (decode (pack (unpack magic ++ [2]))).isNone

end Regression



end Midfall.CheckedGenerator.Request

