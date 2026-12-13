import Moist.MIR.Optimize.Purity
import Moist.MIR.Optimize.Advanced.Traversal
import Moist.CEK.Machine

namespace Moist.MIR.Advanced

open Moist.Plutus.Term

/-! # Local Control-Flow & Pass-Through Builtin Cleanup

Rewrites dead `Case` scrutinees and literal pass-through builtins
(`IfThenElse`, `ChooseUnit`, `ChooseList`, `ChooseData`) bottom-up.
-/

private def isDelay : Expr → Bool
  | .Delay _ => true
  | _ => false

def controlRoot (expression : Expr) : Expr :=
  match expression with
  | .Case .Error _ => .Error
  | .Case (.Lam _ _) _ => .Error
  | .Case (.Delay _) _ => .Error
  | .Case (.Builtin _) _ => .Error
  | .Case (.Lit (constant, _)) alternatives =>
    if (Moist.CEK.constToTagAndFields constant).isNone ||
        alternatives.isEmpty || alternatives.all (· == .Error) then
      .Error
    else
      expression
  | .Case scrutinee alternatives =>
    if isPure scrutinee && (alternatives.isEmpty || alternatives.all (· == .Error)) then
      .Error
    else
      expression
  | .Force (.App (.App (.App (.Force (.Builtin .IfThenElse))
      (.Lit (.Bool condition, .AtomicType .TypeBool))) (.Delay whenTrue)) (.Delay whenFalse)) =>
    if condition then whenTrue else whenFalse
  | .App (.App (.App (.Force (.Builtin .IfThenElse))
      (.Lit (.Bool condition, .AtomicType .TypeBool))) whenTrue) whenFalse =>
    if !(isDelay whenTrue && isDelay whenFalse) && isPure whenTrue && isPure whenFalse then
      (if condition then whenTrue else whenFalse)
    else
      expression
  | .App (.App (.Force (.Builtin .ChooseUnit))
      (.Lit (.Unit, .AtomicType .TypeUnit))) body =>
    body
  | .Force (.App (.App (.App (.Force (.Force (.Builtin .ChooseList)))
      (.Lit (.ConstList _ elements, .TypeOperator (.TypeList _)))) (.Delay whenEmpty))
      (.Delay whenNonEmpty)) =>
    if elements.isEmpty then whenEmpty else whenNonEmpty
  | .Force (.App (.App (.App (.App (.App (.App (.Force (.Builtin .ChooseData))
      (.Lit (.Data datum, .AtomicType .TypeData))) (.Delay onConstr)) (.Delay onMap))
      (.Delay onList)) (.Delay onInt)) (.Delay onBytes)) =>
    match datum with
    | .Constr _ _ => onConstr
    | .Map _ => onMap
    | .List _ => onList
    | .I _ => onInt
    | .B _ => onBytes
  | _ => expression

def simplifyControl (expression : Expr) : Expr :=
  rewriteBottomUp controlRoot (exprSize expression) expression

end Moist.MIR.Advanced
