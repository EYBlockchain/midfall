/- Models of the library types that are not translated. -/
import Aeneas
open Aeneas Aeneas.Std Result ControlFlow Error

@[rust_type "core::io::error::Error"]
def core.io.error.Error : Type := Unit
@[rust_type "subtle::CtOption"]
def subtle.CtOption (T : Type) : Type := Option T
@[rust_type "subtle::Choice"]
def subtle.Choice : Type := Bool
@[rust_type "rand_core::error::Error"]
def rand_core.error.Error : Type := Unit
