import DirectProgram

/-- Only the direct quotient: `midfall-direct corpus/direct-outputs corpus/pin-outputs [name …]`. -/
def main : List String → IO UInt32
  | root :: keys :: only => Midfall.Corpus.directMain root keys only
  | _ => do IO.eprintln "usage: midfall-direct <direct-outputs> <pin-outputs> [name …]"; return 2
