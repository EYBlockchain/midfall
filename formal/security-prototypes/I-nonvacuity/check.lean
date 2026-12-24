import MidfallSecurity.Witness.Full
open Midfall Midfall.Halo2 Midfall.Security.Witness
#eval [verdictOf true false false, verdictOf false true false, verdictOf false false true,
  verdictOf true true true].map showR
#eval [verdictOf true false false 6, verdictOf false true false 6, verdictOf false false true 6,
  verdictOf true true true 6].map showR
#eval [verdictOf false false false 6 true, verdictOf true true true 6 true].map showR
#eval (List.range 7681).all (fun a => ((a : F) * a) != 7)
#eval (List.range 7681).any (fun a => ((a : F) * a) == 9)
