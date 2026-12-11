import Mathlib

namespace PrefixWordsMathlib

/-- Mathlib evaluates the real floor used by rational prefix outputs. -/
theorem rational_floor_example : ⌊(1234 : ℝ) / 10⌋₊ = 123 := by
  apply (Nat.floor_eq_iff (by norm_num)).2
  constructor <;> norm_num

/-- A positive real half-open prefix cell becomes a logarithmic interval. -/
theorem real_prefix_cell_iff_log {a b x : ℝ} {k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    a * b ^ k ≤ x ∧ x < (a + 1) * b ^ k ↔
      Real.log a + (k : ℝ) * Real.log b ≤ Real.log x ∧
        Real.log x < Real.log (a + 1) + (k : ℝ) * Real.log b := by
  have hpow : 0 < b ^ k := pow_pos hb k
  have ha1 : 0 < a + 1 := by linarith
  constructor
  · rintro ⟨hlo, hhi⟩
    constructor
    · have hlog := (Real.log_le_log_iff (mul_pos ha hpow) hx).2 hlo
      rw [Real.log_mul ha.ne' hpow.ne', Real.log_pow] at hlog
      exact hlog
    · have hlog := (Real.log_lt_log_iff hx (mul_pos ha1 hpow)).2 hhi
      rw [Real.log_mul ha1.ne' hpow.ne', Real.log_pow] at hlog
      exact hlog
  · rintro ⟨hlo, hhi⟩
    constructor
    · apply (Real.log_le_log_iff (mul_pos ha hpow) hx).1
      rw [Real.log_mul ha.ne' hpow.ne', Real.log_pow]
      exact hlo
    · apply (Real.log_lt_log_iff hx (mul_pos ha1 hpow)).1
      rw [Real.log_mul ha1.ne' hpow.ne', Real.log_pow]
      exact hhi

/-- A basic logarithmic identity for the analytic rotation layer. -/
theorem real_log_one_example : Real.log 1 = 0 := by
  simp

end PrefixWordsMathlib
