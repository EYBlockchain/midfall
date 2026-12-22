import EarlyStage
import TranscriptWords
import TranscriptStage
import QuotientStage
import StageOpening
import StageOpeningCode
import StageOpeningTrace

/-!
# StagesMain: the tests of the algebra's groups, as one program

## Purpose
The seven programs that evaluate the statements of the algebra's groups on recorded circuits
(docs/STAGES.md §6, the last column of the table), compiled into one executable, so that
`tools/gates.py` runs them with the other tests. Each test is chosen by its name; the other
arguments are its own, as its file says.

    .lake/build/bin/midfall-stages <test> <arguments>

## Main definitions
* `tests`: the name of each test and its entry point.
* `main`: the program.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
Those of each test.

## References
docs/STAGES.md §6; `tools/gates.py`.
-/

/-- The tests, by name, in the order of docs/STAGES.md §6. -/
def tests : List (String × (List String → IO UInt32)) :=
  [("early", Midfall.Corpus.EarlyStage.main),
   ("transcript-words", Midfall.Corpus.TranscriptWords.main),
   ("transcript", Midfall.Corpus.TranscriptStage.main),
   ("quotient", Midfall.Corpus.QuotientStage.main),
   ("opening", Midfall.Corpus.StageOpening.main),
   ("opening-code", Midfall.Corpus.OpeningCode.main),
   ("opening-trace", Midfall.Corpus.OpeningTrace.main)]

/-- Run the test named by the first argument on the others. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | name :: rest =>
      match tests.lookup name with
      | some run => run rest
      | none => IO.eprintln s!"no test {name}; the tests: {tests.map (·.1)}"; return 2
  | [] => IO.eprintln s!"usage: midfall-stages <test> <arguments>; the tests: {tests.map (·.1)}"
          return 2
