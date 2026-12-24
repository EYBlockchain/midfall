import MidfallSecurity.Witness.Full
open Midfall Midfall.Halo2 Midfall.Security.Witness
#eval showR (verifyMsgs (Gₜ := G) env toyHash Features.solidity params (setupOf true true true).vk instFalse msgsForged)
#eval msgsForged.length
#eval (List.range 7681).all (fun a => ((a : F) * a) != 17)
