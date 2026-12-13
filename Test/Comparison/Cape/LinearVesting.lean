import Test.Comparison.Cape.Helpers

namespace Test.Comparison.Cape

open Moist.Plutus (Data)
open Moist.Onchain.Prelude

@[onchain] def divCeil (x y : Int) : Int :=
  addInteger 1 (divideInteger (subtractInteger x 1) y)

@[onchain] noncomputable def linearVesting (context : Data) : Unit :=
  let ctxFields := sndPair (unConstrData context)
  let txInfoFields := sndPair (unConstrData (headList ctxFields))
  let redPair := unConstrData (nth2 ctxFields)
  let redTag := fstPair redPair
  let redFields := sndPair redPair
  if nullList redFields then
    let scriptInfoPair := unConstrData (nth3 ctxFields)
    if equalsInteger (fstPair scriptInfoPair) 1 then
      let siFields := sndPair scriptInfoPair
      let ref := headList siFields
      let maybeDatumPair := unConstrData (nth2 siFields)
      if equalsInteger (fstPair maybeDatumPair) 0 then
        let datum := headList (sndPair maybeDatumPair)
        let datumFields := sndPair (unConstrData datum)
        let beneficiaryPkhData := addrPkhData (headList datumFields)
        let afterValidRange := tailList (tailList (tailList (tailList (tailList (tailList (tailList txInfoFields))))))
        let validRangeFields := sndPair (unConstrData (headList afterValidRange))
        let signatories := unListData (nth2 afterValidRange)
        if signedByPkhData beneficiaryPkhData signatories then
          let lbPair := unConstrData (headList (sndPair (unConstrData (headList validRangeFields))))
          if equalsInteger (fstPair lbPair) 1 then
            let currentTime := unIData (headList (sndPair lbPair))
            let tailDatum := tailList datumFields
            if equalsInteger redTag 0 then
              let assetFields := sndPair (unConstrData (headList tailDatum))
              let d2 := tailList tailDatum
              let totalQty := unIData (headList d2)
              let d3 := tailList d2
              let startTime := unIData (headList d3)
              let d4 := tailList d3
              let endTime := unIData (headList d4)
              let d5 := tailList d4
              let firstUnlock := unIData (headList d5)
              let totalInst := unIData (nth2 d5)
              if lessThanInteger firstUnlock currentTime then
                let inputs := unListData (headList txInfoFields)
                let ownOutFields := findUniqueOwnInputFields ref [] inputs
                let ownAddr := headList ownOutFields
                let cs := headList assetFields
                let tn := nth2 assetFields
                let oldRem := lookupTokenQty cs tn (unMapData (nth2 ownOutFields))
                let outputs := unListData (nth3 txInfoFields)
                let contFields := findSingleContinuingOutputFields ownAddr outputs
                let contDatumPair := unConstrData (nth3 contFields)
                if equalsInteger (fstPair contDatumPair) 2 then
                  if equalsData (headList (sndPair contDatumPair)) datum then
                    let newRem := lookupTokenQty cs tn (unMapData (nth2 contFields))
                    if lessThanInteger 0 newRem then
                      if lessThanInteger newRem oldRem then
                        let periodLen := subtractInteger endTime startTime
                        let timeRem := subtractInteger endTime currentTime
                        let timeBetween := divCeil periodLen totalInst
                        let futureInst := divCeil timeRem timeBetween
                        let expectedRem := divCeil (multiplyInteger futureInst totalQty) totalInst
                        if equalsInteger newRem expectedRem then () else pError
                      else pError
                    else pError
                  else pError
                else pError
              else pError
            else if equalsInteger redTag 1 then
              let endTime := unIData (headList (tailList (tailList (tailList tailDatum))))
              if lessThanInteger endTime currentTime then () else pError
            else pError
          else pError
        else pError
      else pError
    else pError
  else pError

set_option maxRecDepth 20000 in
def linearVestingScript : Moist.Plutus.Term.Term := compile! linearVesting

set_option moist.optimize.shareBuiltinStates true in
set_option moist.optimize.poolConstants true in
set_option maxRecDepth 20000 in
def linearVestingScriptSize : Moist.Plutus.Term.Term := compile! linearVesting

end Test.Comparison.Cape
