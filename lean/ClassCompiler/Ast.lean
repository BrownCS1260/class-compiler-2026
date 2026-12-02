inductive Ast
| True
| False
| Num (n : Int64)
| Add1 (a : Ast)
| Sub1 (a : Ast)

/-! Integers in our language are 62-bit two's-complement integers: the compiler
stores them in a 64-bit word shifted left by 2, using the low 2 bits as a tag. -/

/-- The largest integer representable in our language, 2^61 - 1. -/
def max_int : Int64 := Int64.ofInt (2^61 - 1)

/-- The smallest integer representable in our language, -2^61. -/
def min_int : Int64 := Int64.ofInt (-2^61)

/-- Wrap a 64-bit integer into the 62-bit range by sign-extending from bit 61.
This is exactly what tagging (`<<< 2`) and untagging (arithmetic `>>> 2`) do. -/
def wrap_int (i : Int64) : Int64 := (i <<< 2) >>> 2
