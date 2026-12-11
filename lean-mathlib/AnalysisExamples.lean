import Mathlib

namespace PrefixWordsMathlib

/-- Mathlib evaluates the real floor used by rational prefix outputs. -/
theorem rational_floor_example : ⌊(1234 : ℝ) / 10⌋₊ = 123 := by
  apply (Nat.floor_eq_iff (by norm_num)).2
  constructor <;> norm_num

/-- A basic logarithmic identity for the analytic rotation layer. -/
theorem real_log_one_example : Real.log 1 = 0 := by
  simp

end PrefixWordsMathlib
