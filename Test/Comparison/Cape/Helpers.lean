import Moist.Onchain
import Moist.Onchain.Prelude

namespace Test.Comparison.Cape

open Moist.Plutus (Data)
open Moist.Onchain.Prelude

@[onchain] def nth1 (xs : List Data) : Data := headList xs
@[onchain] def nth2 (xs : List Data) : Data := headList (tailList xs)
@[onchain] def nth3 (xs : List Data) : Data := headList (tailList (tailList xs))
@[onchain] def nth4 (xs : List Data) : Data := headList (tailList (tailList (tailList xs)))

@[onchain] def addrPkh (addr : Data) : Moist.Plutus.ByteString :=
  unBData (headList (sndPair (unConstrData (headList (sndPair (unConstrData addr))))))

@[onchain] def addrPkhData (addr : Data) : Data :=
  headList (sndPair (unConstrData (headList (sndPair (unConstrData addr)))))

@[onchain] def signedByPkh (pkh : Moist.Plutus.ByteString) : List Data → Bool
  | [] => false
  | s :: rest => if equalsByteString (unBData s) pkh then true else signedByPkh pkh rest

@[onchain] def signedByPkhData (pkhData : Data) : List Data → Bool
  | [] => false
  | s :: rest => if equalsData s pkhData then true else signedByPkhData pkhData rest

@[onchain] def checkNoneAtAddr (addr : Data) : List Data → Bool
  | [] => true
  | o2 :: r2 =>
    if equalsData (headList (sndPair (unConstrData o2))) addr then false
    else checkNoneAtAddr addr r2

@[onchain] def checkNoneInputAtAddr (addr : Data) : List Data → Bool
  | [] => true
  | inp :: rest =>
    let resolvedAddr := headList (sndPair (unConstrData (nth2 (sndPair (unConstrData inp)))))
    if equalsData resolvedAddr addr then false
    else checkNoneInputAtAddr addr rest

@[onchain] noncomputable def findUniqueOwnAddr (ref : Data) (seen : List Data) : List Data → Data
  | [] => pError
  | inp :: rest =>
    let fs := sndPair (unConstrData inp)
    if equalsData (headList fs) ref then
      let ownAddr := headList (sndPair (unConstrData (nth2 fs)))
      if checkNoneInputAtAddr ownAddr rest && checkNoneAtAddr ownAddr seen then ownAddr else pError
    else findUniqueOwnAddr ref (nth2 fs :: seen) rest

@[onchain] noncomputable def findUniqueOwnInputFields (ref : Data) (seen : List Data) : List Data → List Data
  | [] => pError
  | inp :: rest =>
    let fs := sndPair (unConstrData inp)
    if equalsData (headList fs) ref then
      let ownOutFields := sndPair (unConstrData (nth2 fs))
      let ownAddr := headList ownOutFields
      if checkNoneInputAtAddr ownAddr rest && checkNoneAtAddr ownAddr seen then ownOutFields else pError
    else findUniqueOwnInputFields ref (nth2 fs :: seen) rest

@[onchain] noncomputable def findOwnAddr (ref : Data) : List Data → Data
  | [] => pError
  | inp :: rest =>
    let p := unConstrData inp
    let fs := sndPair p
    if equalsData (headList fs) ref then headList (sndPair (unConstrData (nth2 fs)))
    else findOwnAddr ref rest

@[onchain] def countInputsAtAddr (addr : Data) (acc : Int) : List Data → Int
  | [] => acc
  | inp :: rest =>
    let resolvedAddr := headList (sndPair (unConstrData (nth2 (sndPair (unConstrData inp)))))
    if equalsData resolvedAddr addr then countInputsAtAddr addr (addInteger acc 1) rest
    else countInputsAtAddr addr acc rest

@[onchain] def lookupTokenInner (tn : Data) : List (Data × Data) → Int
  | [] => 0
  | e2 :: r2 => if equalsData e2.1 tn then unIData e2.2 else lookupTokenInner tn r2

@[onchain] def lookupTokenQty (cs tn : Data) : List (Data × Data) → Int
  | [] => 0
  | entry :: rest =>
    if equalsData entry.1 cs then lookupTokenInner tn (unMapData entry.2)
    else lookupTokenQty cs tn rest

@[onchain] noncomputable def findOwnInput (ref : Data) : List Data → Data
  | [] => pError
  | inp :: rest =>
    let fs := sndPair (unConstrData inp)
    if equalsData (headList fs) ref then nth2 fs
    else findOwnInput ref rest

@[onchain] noncomputable def findSingleContinuingOutput (addr : Data) : List Data → Data
  | [] => pError
  | out :: rest =>
    let fs := sndPair (unConstrData out)
    if equalsData (headList fs) addr then
      if checkNoneAtAddr addr rest then out else pError
    else findSingleContinuingOutput addr rest

@[onchain] noncomputable def findSingleContinuingOutputFields (addr : Data) : List Data → List Data
  | [] => pError
  | out :: rest =>
    let fs := sndPair (unConstrData out)
    if equalsData (headList fs) addr then
      if checkNoneAtAddr addr rest then fs else pError
    else findSingleContinuingOutputFields addr rest

end Test.Comparison.Cape
