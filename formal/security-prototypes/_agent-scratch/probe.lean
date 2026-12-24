import Midfall.Reference.Verdict
open Midfall Midfall.Halo2
#print axioms Midfall.Reference.verify
#check @Midfall.Reference.verify
#check @Midfall.Halo2.Logup.Committed
#print Midfall.Halo2.Transcript.readN.go
def pw (p : Nat) (x e : Nat) : Nat := (List.range e).foldl (fun a _ => a * x % p) 1
#eval (List.range 30).filter fun g => g > 1 && pw 7681 g 3840 != 1 && pw 7681 g 2560 != 1 && pw 7681 g 1536 != 1
