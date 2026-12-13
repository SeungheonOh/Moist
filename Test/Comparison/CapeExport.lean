import Test.Comparison.Cape.ECD
import Test.Comparison.Cape.FactorialNaive
import Test.Comparison.Cape.Factorial
import Test.Comparison.Cape.FibonacciNaive
import Test.Comparison.Cape.Fibonacci
import Test.Comparison.Cape.HTLC
import Test.Comparison.Cape.LinearVesting
import Test.Comparison.Cape.TwoPartyEscrow
import Moist.Plutus.Encode
import Moist.Plutus.Pretty

/-! Exports all 8 UPLC-CAPE benchmark scripts (default and size profiles) as
`.flat.hex` and textual `.uplc` programs. -/

namespace Test.Comparison.CapeExport

open Moist.Plutus.Term
open Test.Comparison.Cape

def writeScript (directory name : String) (term : Term) : IO Unit := do
  let prog := Program.Program (.Version 1 1 0) term
  let hex := (Moist.Plutus.Encode.encode_program prog).toHexString
  let uplc := Moist.Plutus.Pretty.prettyProgram prog
  IO.FS.writeFile s!"{directory}/{name}.flat.hex" (hex ++ "\n")
  IO.FS.writeFile s!"{directory}/{name}.uplc" (uplc ++ "\n")
  IO.println s!"Wrote {name}"

def registry : List (String × Term) := [
  ("ecd_default", script),
  ("ecd_size", scriptSize),
  ("factorial_naive_default", factorialNaiveScript),
  ("factorial_naive_size", factorialNaiveScriptSize),
  ("factorial_tailrec_default", factorialTailrecScript),
  ("factorial_tailrec_size", factorialTailrecScriptSize),
  ("factorial_unrolled_default", factorialUnrolledScript),
  ("factorial_unrolled_size", factorialUnrolledScriptSize),
  ("fibonacci_naive_default", fibonacciNaiveScript),
  ("fibonacci_naive_size", fibonacciNaiveScriptSize),
  ("fibonacci_tailrec_default", fibonacciTailrecScript),
  ("fibonacci_tailrec_size", fibonacciTailrecScriptSize),
  ("fibonacci_table_default", fibonacciTableScript),
  ("fibonacci_table_size", fibonacciTableScriptSize),
  ("htlc_default", htlcScript),
  ("htlc_size", htlcScriptSize),
  ("linear_vesting_default", linearVestingScript),
  ("linear_vesting_size", linearVestingScriptSize),
  ("two_party_escrow_default", twoPartyEscrowScript),
  ("two_party_escrow_size", twoPartyEscrowScriptSize)]

def main (arguments : List String) : IO Unit := do
  let directory := arguments.headD
    "/home/sho/.gemini/antigravity/brain/fd35dc6d-a854-40bf-baf5-431ec514189c/scratch/uplc_cape/moist_out"
  IO.FS.createDirAll directory
  for (name, term) in registry do
    writeScript directory name term

end Test.Comparison.CapeExport

def main (arguments : List String) : IO Unit := Test.Comparison.CapeExport.main arguments
