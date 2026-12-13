import Test.Comparison.Cape.Helpers

namespace Test.Comparison.Cape

open Moist.Plutus (Data)
open Moist.Onchain.Prelude

@[onchain] noncomputable def htlc (context : Data) : Unit :=
  let ctxFields := sndPair (unConstrData context)
  let txInfoFields := sndPair (unConstrData (headList ctxFields))
  let redPair := unConstrData (nth2 ctxFields)
  let redTag := fstPair redPair
  let redFields := sndPair redPair
  let scriptInfoPair := unConstrData (nth3 ctxFields)
  if equalsInteger (fstPair scriptInfoPair) 1 then
    let siFields := sndPair scriptInfoPair
    let ref := headList siFields
    let maybeDatumPair := unConstrData (nth2 siFields)
    if equalsInteger (fstPair maybeDatumPair) 0 then
      let datumFields := sndPair (unConstrData (headList (sndPair maybeDatumPair)))
      let inputs := unListData (headList txInfoFields)
      let _ownAddr := findUniqueOwnAddr ref [] inputs
      let afterValidRange := tailList (tailList (tailList (tailList (tailList (tailList (tailList txInfoFields))))))
      let validRangeFields := sndPair (unConstrData (headList afterValidRange))
      let signatories := unListData (nth2 afterValidRange)
      if equalsInteger redTag 0 then
        if nullList redFields then pError
        else if nullList (tailList redFields) then
          let preimage := unBData (headList redFields)
          let recipientPkhData := addrPkhData (nth2 datumFields)
          let secretHash := unBData (nth3 datumFields)
          let timeout := unIData (nth4 datumFields)
          let ubPair := unConstrData (headList (sndPair (unConstrData (nth2 validRangeFields))))
          if equalsInteger (fstPair ubPair) 1 then
            let ubTime := unIData (headList (sndPair ubPair))
            if lessThanEqInteger ubTime timeout then
              if equalsByteString (sha2_256 preimage) secretHash then
                if signedByPkhData recipientPkhData signatories then () else pError
              else pError
            else pError
          else pError
        else pError
      else if equalsInteger redTag 1 then
        if nullList redFields then
          let payerPkhData := addrPkhData (headList datumFields)
          let timeout := unIData (nth4 datumFields)
          let lbPair := unConstrData (headList (sndPair (unConstrData (headList validRangeFields))))
          if equalsInteger (fstPair lbPair) 1 then
            let lbTime := unIData (headList (sndPair lbPair))
            if lessThanInteger timeout lbTime then
              if signedByPkhData payerPkhData signatories then () else pError
            else pError
          else pError
        else pError
      else pError
    else pError
  else pError

set_option maxRecDepth 20000 in
def htlcScript : Moist.Plutus.Term.Term := compile! htlc

set_option moist.optimize.shareBuiltinStates true in
set_option moist.optimize.poolConstants true in
set_option maxRecDepth 20000 in
def htlcScriptSize : Moist.Plutus.Term.Term := compile! htlc

end Test.Comparison.Cape
