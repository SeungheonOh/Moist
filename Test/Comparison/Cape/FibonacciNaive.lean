import Moist.Onchain
import Moist.Onchain.Prelude

namespace Test.Comparison.Cape

open Moist.Onchain.Prelude

@[onchain] def fibonacciNaive (n : Int) : Int :=
  if lessThanEqInteger n 1 then n
  else addInteger (fibonacciNaive (subtractInteger n 1)) (fibonacciNaive (subtractInteger n 2))
termination_by n.toNat
decreasing_by
  all_goals simp [lessThanEqInteger, subtractInteger] at *; omega

set_option maxRecDepth 10000 in
def fibonacciNaiveScript : Moist.Plutus.Term.Term := compile! fibonacciNaive

set_option moist.optimize.shareBuiltinStates true in
set_option moist.optimize.poolConstants true in
set_option maxRecDepth 10000 in
def fibonacciNaiveScriptSize : Moist.Plutus.Term.Term := compile! fibonacciNaive

end Test.Comparison.Cape
