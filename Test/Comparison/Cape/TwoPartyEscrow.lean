import Test.Comparison.Cape.Helpers

namespace Test.Comparison.Cape

open Moist.Plutus (Data ByteString)
open Moist.Onchain.Prelude

def buyerPkhBytes : ByteString := ByteArray.mk #[
  0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa,
  0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa, 0xaa
]

def sellerPkhBytes : ByteString := ByteArray.mk #[
  0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb,
  0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb, 0xbb
]

def escrowTokenBytes : ByteString := ByteArray.mk #[
  0x65, 0x73, 0x63, 0x72, 0x6f, 0x77
]

@[onchain] def adaLovelace (valData : Data) : Int :=
  match unMapData valData with
  | [] => 0
  | entry :: _ =>
    if equalsByteString (unBData entry.1) ByteArray.empty then
      match unMapData entry.2 with
      | [] => 0
      | tEntry :: _ =>
        if equalsByteString (unBData tEntry.1) ByteArray.empty then unIData tEntry.2 else 0
    else 0

@[onchain] def checkExactMint (policyData tokenData : Data) (expectedQty : Int) : List (Data × Data) → Bool
  | [] => false
  | entry :: rest =>
    if equalsData entry.1 policyData then
      match unMapData entry.2 with
      | [t] => equalsData t.1 tokenData && equalsInteger (unIData t.2) expectedQty
      | _ => false
    else checkExactMint policyData tokenData expectedQty rest

@[onchain] def countOutputsWithPayCred (payCred : Data) (acc : Int) : List Data → Int
  | [] => acc
  | out :: rest =>
    let outPayCred := headList (sndPair (unConstrData (headList (sndPair (unConstrData out)))))
    if equalsData outPayCred payCred then countOutputsWithPayCred payCred (addInteger acc 1) rest
    else countOutputsWithPayCred payCred acc rest

@[onchain] noncomputable def findUniqueOutputWithPayCred (payCred : Data) : List Data → Data
  | [] => pError
  | out :: rest =>
    let outPayCred := headList (sndPair (unConstrData (headList (sndPair (unConstrData out)))))
    if equalsData outPayCred payCred then
      if equalsInteger (countOutputsWithPayCred payCred 0 rest) 0 then out else pError
    else findUniqueOutputWithPayCred payCred rest

@[onchain] def countInputsWithPayCred (payCred : Data) (acc : Int) : List Data → Int
  | [] => acc
  | inp :: rest =>
    let inpPayCred := headList (sndPair (unConstrData (headList (sndPair (unConstrData (nth2 (sndPair (unConstrData inp))))))))
    if equalsData inpPayCred payCred then countInputsWithPayCred payCred (addInteger acc 1) rest
    else countInputsWithPayCred payCred acc rest

@[onchain] def sumLovelaceToPayCred (payCred : Data) (acc : Int) : List Data → Int
  | [] => acc
  | out :: rest =>
    let fs := sndPair (unConstrData out)
    let outPayCred := headList (sndPair (unConstrData (headList fs)))
    if equalsData outPayCred payCred then
      sumLovelaceToPayCred payCred (addInteger acc (adaLovelace (nth2 fs))) rest
    else sumLovelaceToPayCred payCred acc rest

@[onchain] noncomputable def twoPartyEscrow (context : Data) : Unit :=
  let ctxFields := sndPair (unConstrData context)
  let txInfoFields := sndPair (unConstrData (headList ctxFields))
  let r := unIData (nth2 ctxFields)
  let scriptInfoPair := unConstrData (nth3 ctxFields)
  let siTag := fstPair scriptInfoPair
  let siFields := sndPair scriptInfoPair
  let afterInputs := tailList txInfoFields
  let afterRefInputs := tailList afterInputs
  let outputs := unListData (headList afterRefInputs)
  let afterOutputs := tailList afterRefInputs
  let mintEntries := unMapData (nth2 afterOutputs)
  let afterValidRange := tailList (tailList (tailList (tailList afterOutputs)))
  let validRangeFields := sndPair (unConstrData (headList afterValidRange))
  let signatories := unListData (nth2 afterValidRange)
  let tokenData := bData escrowTokenBytes
  if equalsInteger siTag 0 then
    let policyIdData := headList siFields
    if equalsInteger r 0 then
      if signedByPkh buyerPkhBytes signatories then
        let ubPair := unConstrData (headList (sndPair (unConstrData (nth2 validRangeFields))))
        if equalsInteger (fstPair ubPair) 1 then
          let depositTime := subtractInteger (unIData (headList (sndPair ubPair))) 1
          if checkExactMint policyIdData tokenData 1 mintEntries then
            let scriptPayCred := constrData 1 [policyIdData]
            let escrowOut := findUniqueOutputWithPayCred scriptPayCred outputs
            let outFields := sndPair (unConstrData escrowOut)
            let outVal := nth2 outFields
            if equalsInteger (adaLovelace outVal) 75000000 then
              if equalsInteger (lookupTokenQty policyIdData tokenData (unMapData outVal)) 1 then
                let outDatumPair := unConstrData (nth3 outFields)
                if equalsInteger (fstPair outDatumPair) 2 then
                  let innerDatum := headList (sndPair outDatumPair)
                  if equalsData innerDatum (constrData 0 [iData depositTime]) then () else pError
                else pError
              else pError
            else pError
          else pError
        else pError
      else pError
    else if equalsInteger r 1 || equalsInteger r 2 then
      if checkExactMint policyIdData tokenData (-1) mintEntries then () else pError
    else pError
  else if equalsInteger siTag 1 then
    let ref := headList siFields
    let inputs := unListData (headList txInfoFields)
    let ownOut := findOwnInput ref inputs
    let ownPayCred := headList (sndPair (unConstrData (headList (sndPair (unConstrData ownOut)))))
    let ownPayPair := unConstrData ownPayCred
    if equalsInteger (fstPair ownPayPair) 1 then
      let policyIdData := headList (sndPair ownPayPair)
      if equalsInteger (countInputsWithPayCred ownPayCred 0 inputs) 1 then
        if equalsInteger (lookupTokenQty policyIdData tokenData mintEntries) (-1) then
          if equalsInteger r 1 then
            if signedByPkh sellerPkhBytes signatories then
              let sellerPayCred := constrData 0 [bData sellerPkhBytes]
              if lessThanEqInteger 75000000 (sumLovelaceToPayCred sellerPayCred 0 outputs) then () else pError
            else pError
          else if equalsInteger r 2 then
            if signedByPkh buyerPkhBytes signatories then
              let maybeDatumPair := unConstrData (nth2 siFields)
              if equalsInteger (fstPair maybeDatumPair) 0 then
                let datum := headList (sndPair maybeDatumPair)
                let depositTime := unIData (headList (sndPair (unConstrData datum)))
                let lbPair := unConstrData (headList (sndPair (unConstrData (headList validRangeFields))))
                if equalsInteger (fstPair lbPair) 1 then
                  let lbTime := unIData (headList (sndPair lbPair))
                  if lessThanInteger (addInteger depositTime 1800000) lbTime then
                    let buyerPayCred := constrData 0 [bData buyerPkhBytes]
                    if lessThanEqInteger 75000000 (sumLovelaceToPayCred buyerPayCred 0 outputs) then () else pError
                  else pError
                else pError
              else pError
            else pError
          else pError
        else pError
      else pError
    else pError
  else pError

set_option maxRecDepth 20000 in
def twoPartyEscrowScript : Moist.Plutus.Term.Term := compile! twoPartyEscrow

set_option moist.optimize.shareBuiltinStates true in
set_option moist.optimize.poolConstants true in
set_option maxRecDepth 20000 in
def twoPartyEscrowScriptSize : Moist.Plutus.Term.Term := compile! twoPartyEscrow

end Test.Comparison.Cape
