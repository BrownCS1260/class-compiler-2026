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

-- Parses a nonnegative integer literal, failing if it does not fit in an `Int64`.
def parse_num : Parser S_exp :=
S_exp.Num <$> do
  let dgs ← many1 digit
  let n := (String.ofList dgs.toList).toNat!
  if n ≤ Int64.maxValue.toInt.toNat then
    pure (Int64.ofNat n)
  else
    fail s!"integer literal {n} is too large for a 64-bit integer"


def parse_sym : Parser S_exp :=
S_exp.Sym <$> (manyChars $
  satisfy $ λ ch => ch.isAlphanum ∨ ch ∈ ['+', '-', '*', '?'])

unsafe def parse_lst_aux (cont : Parser S_exp) : Parser (List S_exp) := do
  let l ← cont
  (do
    let _ ← pchar ')'
    pure [l]) <|>
  (do
    let _ ← pchar ' '
    List.cons l <$> parse_lst_aux cont)

unsafe def parse_lst (cont : Parser S_exp) : Parser S_exp :=
S_exp.Lst <$> (do
  let _ ← pchar '('
  parse_lst_aux cont)

unsafe def parse_S_exp : Parser S_exp :=
parse_lst parse_S_exp <|> parse_num <|> parse_sym

unsafe def S_exp_of_String (s : String) : S_exp :=
match parse_S_exp.run s with
| Except.ok s => s
| Except.error _ => S_exp.Sym "ERROR"

unsafe def Ast_of_S_exp : S_exp → Option Ast
| S_exp.Num n => Ast.Num n
| S_exp.Sym "true" => Ast.True
| S_exp.Sym "false" => Ast.False
| S_exp.Lst [S_exp.Sym "add1", s] => do Ast.Add1 (← Ast_of_S_exp s)
| S_exp.Lst [S_exp.Sym "sub1", s] => do Ast.Sub1 (← Ast_of_S_exp s)
| _ => none
