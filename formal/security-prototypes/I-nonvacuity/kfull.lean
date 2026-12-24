import MidfallSecurity.Witness.GateLit
import MidfallSecurity.Witness.Full
open Midfall Midfall.Halo2 Midfall.Security.Witness
theorem perm_accepts_k : verdictOf true false false = .ok () := ok_of_isOk (by decide +kernel)
