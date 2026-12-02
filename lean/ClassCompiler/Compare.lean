import ClassCompiler.Compile
import ClassCompiler.Interpret
import ClassCompiler.Process
import Std.Tactic.BVDecide

open Directive Operand Register Ast Value

/-! ## How the compiler represents values -/

/-- The 64-bit word the compiler uses to represent each value. -/
def encode : Value → Int64
| Integer i => i <<< num_shift
| Boolean true => (1 <<< bool_shift) ||| bool_tag
| Boolean false => (0 <<< bool_shift) ||| bool_tag

/-! ## Bit-level facts about 62-bit integers (all discharged by a SAT solver) -/

theorem wrap_int_idem (x : Int64) : wrap_int (wrap_int x) = wrap_int x := by
  unfold wrap_int; bv_decide

theorem wrap_int_shl (x : Int64) : wrap_int x <<< num_shift = x <<< num_shift := by
  unfold wrap_int num_shift; bv_decide

theorem shl_add_one (x : Int64) :
    x <<< num_shift + 1 <<< num_shift = (x + 1) <<< num_shift := by
  unfold num_shift; bv_decide

theorem shl_sub_one (x : Int64) :
    x <<< num_shift - 1 <<< num_shift = (x - 1) <<< num_shift := by
  unfold num_shift; bv_decide

theorem shl_tag (x : Int64) : x <<< num_shift &&& num_mask = num_tag := by
  unfold num_shift num_mask num_tag; bv_decide

/-! ## Properties of the interpreter -/

/-- The interpreter only ever produces integers in the 62-bit range. -/
theorem interpret_wrapped :
    ∀ p i, interpret_exp p = some (Integer i) → wrap_int i = i := by
  intro p
  induction p with
  | Num n => intro i h; simp [interpret_exp] at h; subst h; exact wrap_int_idem n
  | True | False => intro i h; simp [interpret_exp] at h
  | Add1 a _ | Sub1 a _ =>
    intro i h
    cases ha : interpret_exp a with
    | none => simp [interpret_exp, ha] at h
    | some va =>
      cases va with
      | Boolean _ => simp [interpret_exp, ha] at h
      | Integer j => simp [interpret_exp, ha] at h; subst h; exact wrap_int_idem _

/-! ## Properties of the compiled code -/

/-- Running the code for `p`, from any starting state, leaves the encoding of
`p`'s value in `rax`. -/
theorem compile_exp_rax :
    ∀ p v st, interpret_exp p = some v →
      (List.foldl processDirective st (compile_exp p)).rax = encode v := by
  intro p
  induction p with
  | Num n =>
    intro v st h; simp [interpret_exp] at h; subst h
    simp [compile_exp, processDirective, ProcessorState.setReg, ProcessorState.opVal,
      encode, wrap_int_shl]
  | True | False =>
    intro v st h; simp [interpret_exp] at h; subst h
    simp [compile_exp, processDirective, ProcessorState.setReg, ProcessorState.opVal, encode]
  | Add1 a ih | Sub1 a ih =>
    intro v st h
    cases ha : interpret_exp a with
    | none => simp [interpret_exp, ha] at h
    | some va =>
      cases va with
      | Boolean _ => simp [interpret_exp, ha] at h
      | Integer j =>
        simp [interpret_exp, ha] at h; subst h
        have := ih (Integer j) st ha
        simp only [encode] at this
        simp [compile_exp, List.foldl_append, processDirective, ProcessorState.setReg,
          ProcessorState.regVal, ProcessorState.opVal, encode, wrap_int_shl, this,
          shl_add_one, shl_sub_one]

theorem compiler_correct :
  ∀ p : Ast,
    ∀ v : Value,
      interpret_exp p = some v →
        Processor.eval (compile_exp p) = some v := by
  intro p v h
  have hrax := compile_exp_rax p v { rax := 0, rcx := 0 } h
  simp only [Processor.eval, Processor.evalToState, hrax]
  cases v with
  | Integer i =>
    have hw := interpret_wrapped p i h
    unfold wrap_int at hw
    simp only [encode, shl_tag, ↓reduceIte]
    simp [num_shift, hw]
  | Boolean b =>
    cases b <;> simp [encode, num_mask, num_tag, bool_mask, bool_tag, bool_shift]
