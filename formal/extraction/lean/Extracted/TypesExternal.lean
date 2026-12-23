/-
# The types Aeneas leaves abstract, as models

Aeneas translates the verifier's own types into `Types.lean`. A type that comes from the standard
library or from a dependency that Charon did not read is only named: Aeneas writes it into
`TypesExternal_Template.lean` (kept in `templates/`) as an `axiom … : Type`, and asks for this file.
This file gives each one a definition, so that no theorem of `Equivalence` rests on an axiom of the
extraction (`#print axioms` shows Lean's three only).

Each definition is a **model**, not Rust's layout. What a model must get right is only what the
proofs use: none of these types is inspected by the verifier's translated code, which passes values
of them along (`core.io.error.Error` inside `plonk.error.Error::Transcript`) or receives them from
functions that stay abstract (`FunsExternal.lean`). The theorems of `Equivalence` quantify over the
relation between `core.io.error.Error` and the Reference's `IoErrorKind` (`RelIo`), so they hold for
any model of it.

The names, the parameters and their order are the template's, so that `Types.lean` and `Funs.lean`
compile against this file as they would against the template. A new extraction whose template
differs from `templates/TypesExternal_Template.lean` needs this file to be checked again
(`extract.sh` prints the template's axioms; compare them with the list below).
-/
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

universe u v w x

/-- [core::io::cursor::Cursor]: a value and a position in it, as in Rust (`inner: T, pos: u64`). The
    transcript keeps its proof bytes in one; the functions on it (`new`, `get_ref`, `position`) stay
    abstract in `FunsExternal.lean`. -/
@[rust_type "core::io::cursor::Cursor"]
structure core.io.cursor.Cursor (T : Type u) where
  inner : T
  pos : Std.U64

/-- [core::io::error::Error], modelled by its kind, kept as the kind's place in Rust's `ErrorKind` (`Types.lean`
    translates `ErrorKind` itself, after this file). Rust's value also carries an OS code or a message; the
    verifier never reads either. `io::Error::from(ErrorKind)` stays abstract in `FunsExternal.lean`. -/
@[rust_type "core::io::error::Error"]
structure core.io.error.Error where
  kind : Nat
deriving Inhabited

/-- [core::mem::maybe_uninit::MaybeUninit]: a value that may not be written yet, modelled as an
    option. No translated function uses it; the template names it because a signature mentions it. -/
@[rust_type "core::mem::maybe_uninit::MaybeUninit"]
def core.mem.maybe_uninit.MaybeUninit (T : Type u) : Type u := Option T

/-- [std::collections::hash::map::HashMap], modelled as a list of entries. Its only use is the
    circuit's column annotations (`general_column_annotations` of the constraint system), which the
    verifier carries and never reads. The hasher `S` and the allocator `A` are not modelled. -/
@[rust_type "std::collections::hash::map::HashMap"]
structure std.collections.hash.map.HashMap (K : Type u) (V : Type v) (S : Type w) (A : Type x) where
  entries : List (K × V)

/-- [std::hash::random::RandomState]: the hasher's state, two 64-bit keys as in Rust. -/
@[rust_type "std::hash::random::RandomState"]
structure std.hash.random.RandomState where
  k0 : Std.U64
  k1 : Std.U64

/-- [subtle::Choice]: a constant-time boolean, a byte that is 0 or 1, as in `subtle`. -/
@[rust_type "subtle::Choice"]
structure subtle.Choice where
  val : Std.U8

/-- [subtle::CtOption]: a value and a `Choice` saying whether it is there, as in `subtle`. -/
@[rust_type "subtle::CtOption"]
structure subtle.CtOption (T : Type u) where
  value : T
  is_some : subtle.Choice

/-- [rand_core::error::Error], modelled by an error code (`rand_core`'s value without `std`). The
    verifier never builds or reads one: it is in the signature of `RngCore::try_fill_bytes`. -/
@[rust_type "rand_core::error::Error"]
structure rand_core.error.Error where
  code : Std.U32

/-- [midnight_proofs::dev::metadata::Column], a column named in an annotation: Rust's has the
    column's kind (`plonk::circuit::Any`) and its index. `Any` is declared in `Types.lean`, which
    imports this file, so the model keeps the kind as a number. Charon reads `crate::dev` as opaque;
    the verifier only carries these values (see `HashMap` above). -/
structure dev.metadata.Column where
  column_type : Nat
  index : Std.Usize
