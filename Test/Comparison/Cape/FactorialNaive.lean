import Moist.Onchain
import Moist.Onchain.Prelude

namespace Test.Comparison.Cape

open Moist.Onchain.Prelude

@[onchain] def factorialNaive (n : Int) : Int :=
  if lessThanEqInteger n 0 then 1
  else multiplyInteger n (factorialNaive (subtractInteger n 1))
termination_by n.toNat
decreasing_by
  simp [lessThanEqInteger, subtractInteger] at *
  omega

set_option maxRecDepth 10000 in
def factorialNaiveScript : Moist.Plutus.Term.Term := compile! factorialNaive

set_option moist.optimize.shareBuiltinStates true in
set_option moist.optimize.poolConstants true in
set_option maxRecDepth 10000 in
def factorialNaiveScriptSize : Moist.Plutus.Term.Term := compile! factorialNaive

end Test.Comparison.Cape
