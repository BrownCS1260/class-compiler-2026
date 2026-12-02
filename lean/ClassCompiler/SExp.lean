import Std.Internal.Parsec
import ClassCompiler.Ast

inductive S_exp
| Num (i : Int64)
| Sym (s : String)
| Lst (l : List S_exp)

partial def S_exp.to_String : S_exp → String
| (S_exp.Num i) => toString i
| (S_exp.Sym s) => s
| (S_exp.Lst l) => "(" ++ String.join ((l.map S_exp.to_String).intersperse " ") ++ ")"

instance : Repr S_exp where
  reprPrec := λ s _ => S_exp.to_String s


open Std.Internal.Parsec String

-- Parses an integer literal with an optional leading `-`, failing if it lies
-- outside [`min_int`, `max_int`] (i.e., [-2^61, 2^61 - 1]).
def parse_num : Parser S_exp :=
S_exp.Num <$> do
  -- Only commit to a negative number if a digit follows the `-`, so that
  -- symbols like `-` still parse via `parse_sym`.
  let neg ← (attempt do
      let _ ← pchar '-'
      if (← peek!).isDigit then pure true else fail "expected digit") <|> pure false
  let dgs ← many1 digit
  let n : Int := (String.ofList dgs.toList).toNat!
  let v := if neg then -n else n
  if min_int.toInt ≤ v ∧ v ≤ max_int.toInt then
    pure (Int64.ofInt v)
  else
    fail s!"integer literal {v} is out of range [{min_int.toInt}, {max_int.toInt}]"


def parse_sym : Parser S_exp :=
S_exp.Sym <$> (manyChars $
  satisfy $ λ ch => ch.isAlphanum ∨ ch ∈ ['+', '-', '*', '?'])

mutual
  partial def parse_lst_aux : Parser (List S_exp) := do
    let l ← parse_S_exp
    (do
      let _ ← pchar ')'
      pure [l]) <|>
    (do
      let _ ← pchar ' '
      List.cons l <$> parse_lst_aux)

  partial def parse_lst : Parser S_exp :=
  S_exp.Lst <$> (do
    let _ ← pchar '('
    parse_lst_aux)

  partial def parse_S_exp : Parser S_exp :=
  parse_lst <|> parse_num <|> parse_sym
end

def S_exp_of_String (s : String) : S_exp :=
match parse_S_exp.run s with
| Except.ok s => s
| Except.error _ => S_exp.Sym "ERROR"

def Ast_of_S_exp : S_exp → Option Ast
| S_exp.Num n => Ast.Num n
| S_exp.Sym "true" => Ast.True
| S_exp.Sym "false" => Ast.False
| S_exp.Lst [S_exp.Sym "add1", s] => do Ast.Add1 (← Ast_of_S_exp s)
| S_exp.Lst [S_exp.Sym "sub1", s] => do Ast.Sub1 (← Ast_of_S_exp s)
| _ => none
