/- Models of the library functions that are not translated. -/
import Aeneas
import Proto.Types
open Aeneas Aeneas.Std Result ControlFlow Error
open Extracted

@[rust_fun "core::num::{i64}::unsigned_abs"]
def core.num.I64.unsigned_abs (x : Std.I64) : Result Std.U64 :=
  if x.val.natAbs < 2 ^ 64 then ok ⟨BitVec.ofNat 64 x.val.natAbs⟩ else fail .panic
@[rust_fun "alloc::string::{core::clone::Clone<alloc::string::String>}::clone"]
def alloc.string.String.Insts.CoreCloneClone.clone (s : String) : Result String := ok s
/-- Not used by a proof of the prototype: each element by itself. -/
def extract.batch_invert_in_place {F : Type} (_ : ff.Field F) (s : Slice F) : Result (Slice F) := ok s
