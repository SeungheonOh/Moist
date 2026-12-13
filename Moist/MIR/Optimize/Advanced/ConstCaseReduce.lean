import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Advanced.Traversal
import Moist.MIR.Optimize.CaseMerge
import Moist.CEK.Machine

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Constant & Constructor Case Reduction + Post-Structural Cleanup

Bottom-up local reduction pass (`constCaseReduce`) that reduces `.Case` on
known constructors, constants (`Bool`, `Unit`, `Integer`, `ConstList`, `Pair`,
plus invalid scrutinee constants), dead `.Case` scrutinees (`.Error`, `.Lam`,
`.Delay`, `.Builtin`), and pure-scrutinee empty/all-`.Error` cases, along with
`.Force (.Delay body) ⟶ body` and `.Let [] body ⟶ body`.
-/

def isConstList : Const → Bool
  | .ConstList _ _ => true
  | _ => false

def constCaseRoot (expression : Expr) : Expr :=
  match expression with
  | .Case (.Constr tag fields) alternatives =>
    reduceConstructorCase tag fields alternatives
  | .Case (.Lit (constant, annotation)) alternatives =>
    if alternatives.isEmpty || alternatives.all (· == .Error) then
      .Error
    else
      match Moist.CEK.constToTagAndFields constant with
      | none => .Error
      | some (tag, constructorCount, values) =>
        if isConstList constant && alternatives.length > 2 then
          expression
        else if constructorCount > 0 && alternatives.length > constructorCount then
          .Error
        else
          match values, annotation, isConstList constant with
          | [], _, false => alternatives[tag]?.getD .Error
          | [], .TypeOperator (.TypeList _), true => alternatives[tag]?.getD .Error
          | [.VCon head, .VCon tail], .TypeOperator (.TypeList element), true =>
            selectAlternative tag constructorCount
              [.Lit (head, element), .Lit (tail, annotation)] alternatives
          | [.VCon first, .VCon second], .TypeOperator (.TypePair firstTy secondTy), false =>
            selectAlternative tag constructorCount
              [.Lit (first, firstTy), .Lit (second, secondTy)] alternatives
          | _, _, _ => expression
  | .Case .Error _ => .Error
  | .Case (.Lam _ _) _ => .Error
  | .Case (.Delay _) _ => .Error
  | .Case (.Builtin _) _ => .Error
  | .Case scrutinee alternatives =>
    if isPure scrutinee && (alternatives.isEmpty || alternatives.all (· == .Error)) then
      .Error
    else
      expression
  | .Force (.Delay body) => body
  | .Let [] body => body
  | _ => expression

def constCaseReduce (expression : Expr) : Expr :=
  rewriteBottomUp constCaseRoot (exprSize expression) expression

end Moist.MIR.Advanced
