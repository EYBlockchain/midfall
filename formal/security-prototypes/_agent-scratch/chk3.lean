import Midfall.Spec.Assumptions.Codec
import Midfall.Reference.Exec.Arith
open Midfall Midfall.Halo2
#check @Midfall.Assumptions.G1CodecLaws
#check @Midfall.Assumptions.lowDigits_go
#check @truncate
#check @ZMod.val_natCast
#check @ZMod.natCast_val
#check @ZMod.val_injective
#check @BitVec.toNat_inj
#check @BitVec.eq_of_toNat_eq
#check @ZMod.natCast_self_eq_zero
#check @ZMod.natCast_eq_natCast_iff'
#check @ZMod.val_cast_of_lt
