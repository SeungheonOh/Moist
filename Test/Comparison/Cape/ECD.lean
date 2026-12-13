import Moist.Onchain
import Moist.Onchain.Prelude

namespace Test.Comparison.Cape

open Moist.Onchain.Prelude

@[onchain] def ecd (a b : Int) : Int :=
  if equalsInteger b 0 then
    if lessThanInteger a 0 then subtractInteger 0 a else a
  else
    ecd b (modInteger a b)
termination_by b.natAbs
decreasing_by
  have hb : b ≠ 0 := by
    intro h
    simp [equalsInteger, h] at *
  have h1 := Int.emod_lt a hb
  have h2 := Int.emod_nonneg a hb
  simp [modInteger]
  omega

set_option maxRecDepth 10000 in
def script : Moist.Plutus.Term.Term := compile! ecd

set_option moist.optimize.shareBuiltinStates true in
set_option moist.optimize.poolConstants true in
set_option maxRecDepth 10000 in
def scriptSize : Moist.Plutus.Term.Term := compile! ecd

end Test.Comparison.Cape
