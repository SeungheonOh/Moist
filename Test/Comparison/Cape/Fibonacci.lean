import Moist.Onchain
import Moist.Onchain.Prelude

namespace Test.Comparison.Cape

open Moist.Onchain.Prelude

@[onchain] def fibTailGo (n a b : Int) : Int :=
  if lessThanEqInteger n 0 then a
  else fibTailGo (subtractInteger n 1) b (addInteger a b)
termination_by n.toNat
decreasing_by
  simp [lessThanEqInteger, subtractInteger] at *
  omega

@[onchain] def fibonacciTailrec (n : Int) : Int :=
  if lessThanInteger n 0 then n
  else fibTailGo n 0 1

@[onchain] def fibonacciTable (n : Int) : Int :=
  if lessThanInteger n 0 then n
  else if equalsInteger n 0 then 0
  else if equalsInteger n 1 then 1
  else if equalsInteger n 2 then 1
  else if equalsInteger n 3 then 2
  else if equalsInteger n 4 then 3
  else if equalsInteger n 5 then 5
  else if equalsInteger n 6 then 8
  else if equalsInteger n 7 then 13
  else if equalsInteger n 8 then 21
  else if equalsInteger n 9 then 34
  else if equalsInteger n 10 then 55
  else if equalsInteger n 11 then 89
  else if equalsInteger n 12 then 144
  else if equalsInteger n 13 then 233
  else if equalsInteger n 14 then 377
  else if equalsInteger n 15 then 610
  else if equalsInteger n 16 then 987
  else if equalsInteger n 17 then 1597
  else if equalsInteger n 18 then 2584
  else if equalsInteger n 19 then 4181
  else if equalsInteger n 20 then 6765
  else if equalsInteger n 21 then 10946
  else if equalsInteger n 22 then 17711
  else if equalsInteger n 23 then 28657
  else if equalsInteger n 24 then 46368
  else if equalsInteger n 25 then 75025
  else fibTailGo (subtractInteger n 25) 75025 121393

set_option maxRecDepth 20000 in
def fibonacciTailrecScript : Moist.Plutus.Term.Term := compile! fibonacciTailrec

set_option maxRecDepth 20000 in
def fibonacciTableScript : Moist.Plutus.Term.Term := compile! fibonacciTable

section SizeOpts
set_option moist.optimize.shareBuiltinStates true
set_option moist.optimize.poolConstants true
set_option maxRecDepth 20000

def fibonacciTailrecScriptSize : Moist.Plutus.Term.Term := compile! fibonacciTailrec
def fibonacciTableScriptSize : Moist.Plutus.Term.Term := compile! fibonacciTable
end SizeOpts

end Test.Comparison.Cape
