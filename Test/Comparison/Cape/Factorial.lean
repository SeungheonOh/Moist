import Moist.Onchain
import Moist.Onchain.Prelude

namespace Test.Comparison.Cape

open Moist.Onchain.Prelude

@[onchain] def factorialGo (acc n : Int) : Int :=
  if lessThanEqInteger n 1 then acc
  else factorialGo (multiplyInteger acc n) (subtractInteger n 1)
termination_by n.toNat
decreasing_by
  simp [lessThanEqInteger, subtractInteger] at *
  omega

@[onchain] def factorialTailrec (n : Int) : Int :=
  factorialGo 1 n

@[onchain] def factorialLoop (n : Int) : Int :=
  if lessThanInteger 5 n then
    multiplyInteger
      (multiplyInteger
        (multiplyInteger
          (multiplyInteger n (subtractInteger n 1))
          (subtractInteger n 2))
        (subtractInteger n 3))
      (factorialLoop (subtractInteger n 4))
  else if lessThanEqInteger n 3 then
    if lessThanEqInteger n 1 then 1
    else multiplyInteger n (subtractInteger n 1)
  else
    multiplyInteger
      (multiplyInteger
        (multiplyInteger n (subtractInteger n 1))
        (subtractInteger n 2))
      (subtractInteger n 3)
termination_by n.toNat
decreasing_by
  simp [lessThanInteger, subtractInteger] at *
  omega

@[onchain] def factorialUnrolled (n : Int) : Int :=
  if lessThanInteger 3 n then
    if lessThanInteger 5 n then
      factorialLoop n
    else
      multiplyInteger
        (multiplyInteger
          (multiplyInteger n (subtractInteger n 1))
          (subtractInteger n 2))
        (subtractInteger n 3)
  else if lessThanEqInteger n 1 then 1
  else multiplyInteger n (subtractInteger n 1)

set_option maxRecDepth 10000 in
def factorialTailrecScript : Moist.Plutus.Term.Term := compile! factorialTailrec

set_option maxRecDepth 10000 in
def factorialUnrolledScript : Moist.Plutus.Term.Term := compile! factorialUnrolled

section SizeOpts
set_option moist.optimize.shareBuiltinStates true
set_option moist.optimize.poolConstants true
set_option maxRecDepth 10000

def factorialTailrecScriptSize : Moist.Plutus.Term.Term := compile! factorialTailrec
def factorialUnrolledScriptSize : Moist.Plutus.Term.Term := compile! factorialUnrolled
end SizeOpts

end Test.Comparison.Cape
