import MidfallSecurity.Core.Key

/-!
# Core.Planner: the planner's query checks needed by the verifier

These are the three C24 conditions.  They live outside `Core.Key` so that the corrected T10 can be
stated and proved without changing the frozen `KeyOf` declaration.  The exact one-hypothesis patch
for `Statements.NoPanic` is documented in `formal/docs/security/C24-T10.md`.
-/

set_option autoImplicit false

namespace Midfall.Security

open Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The planner's three query checks which are not fields of the frozen `KeyOf`. -/
structure KeyGaps {G : Type} (vk : VerifyingKey (Fr p) G) : Prop where
  /-- Every advice query reads an allocated advice column. -/
  advice : ∀ q ∈ vk.cs.adviceQueries.toList, q.1.index < vk.cs.numAdviceColumns
  /-- Every fixed query reads an allocated fixed column. -/
  fixed : ∀ q ∈ vk.cs.fixedQueries.toList, q.1.index < vk.cs.numFixedColumns
  /-- Every permutation column has a current-row query. -/
  perm : Midfall.Gen.permQueried vk.cs = true

end Midfall.Security
