import Std

namespace RothPowerSums

/-!
# Elementary power-sum identities

This module isolates the exact arithmetic layer of Paper 3,
`roth-power-sums-recurrence`.  It covers two-root power sums, their
second-order recurrence, the geometric factorization of `a^n - 1`,
the first two binomial expansions, and one strict cross-multiplied
inequality for shifted power ratios.  All statements are over `Nat` or
`Int` and use no analytic or Diophantine-approximation results.
-/

/-- The power sum attached to two integer roots. -/
def powerSum (a b n : Nat) : Nat := a^n + b^n

/-- The one-step expansion of a two-root power sum. -/
theorem powerSum_succ (a b n : Nat) :
    powerSum a b (n + 1) = a * a^n + b * b^n := by
  simp [powerSum, Nat.pow_succ, Nat.mul_comm]

/-- The additive form of the second-order recurrence for two powers. -/
theorem powerSum_recurrence (a b n : Nat) :
    powerSum a b (n + 2) + (a * b) * powerSum a b n =
      (a + b) * powerSum a b (n + 1) := by
  simp [powerSum, Nat.pow_succ, Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- The usual subtractive form of the same recurrence over the integers. -/
def intPowerSum (a b : Int) (n : Nat) : Int := a^n + b^n

theorem intPowerSum_recurrence (a b : Int) (n : Nat) :
    intPowerSum a b (n + 2) =
      (a + b) * intPowerSum a b (n + 1) -
        (a * b) * intPowerSum a b n := by
  symm
  apply Int.sub_eq_iff_eq_add'.mpr
  simp [intPowerSum, Int.pow_succ, Int.add_mul, Int.mul_add]
  ac_rfl

/-- The degree-two binomial expansion, kept in fully commutative form. -/
theorem binomial_square_expansion (a b : Nat) :
    (a + b)^2 = a^2 + a * b + b * a + b^2 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- The degree-three binomial expansion before collecting equal terms. -/
theorem binomial_cube_expansion (a b : Nat) :
    (a + b)^3 =
      a^3 + a^2 * b + a * b * a + b * a^2 +
        a * b^2 + b * a * b + b^2 * a + b^3 := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.add_mul, Nat.mul_add]
  ac_rfl

/-- The finite geometric sum `1 + a + ... + a^(n-1)`. -/
def geometricSum (a : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => geometricSum a n + a^n

theorem geometricSum_succ (a n : Nat) :
    geometricSum a (n + 1) = geometricSum a n + a^n := by
  rfl

/-- The geometric factorization of a power minus one. -/
theorem power_sub_one_eq (a n : Nat) (ha : 1 ≤ a) :
    a^n - 1 = (a - 1) * geometricSum a n := by
  have hpow : a^n = 1 + (a - 1) * geometricSum a n := by
    induction n with
    | zero => simp [geometricSum]
    | succ n ih =>
        have hsub : (a - 1) + 1 = a := Nat.sub_add_cancel ha
        calc
          a^(n + 1) = a^n * a := by rw [Nat.pow_succ]
          _ = (1 + (a - 1) * geometricSum a n) * a := by rw [ih]
          _ = (1 + (a - 1) * geometricSum a n) * ((a - 1) + 1) := by
            rw [hsub]
          _ = 1 + (a - 1) * (geometricSum a n + a^n) := by
            rw [ih]
            simp only [Nat.mul_add, Nat.add_mul]
            simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm,
              Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
          _ = 1 + (a - 1) * geometricSum a (n + 1) := by rfl
  rw [hpow]
  exact Nat.add_sub_cancel_left 1 _

/-- Increasing the base strictly increases a nontrivial geometric sum. -/
theorem geometricSum_strict_mono {a b n : Nat}
    (hab : a < b) (hn : 2 ≤ n) :
    geometricSum a n < geometricSum b n := by
  induction n with
  | zero => omega
  | succ n ih =>
      cases n with
      | zero => omega
      | succ n =>
          cases n with
          | zero =>
              simp [geometricSum]
              omega
          | succ n =>
              simp only [geometricSum]
              exact Nat.add_lt_add_of_lt_of_le (ih (by omega))
                (Nat.pow_le_pow_left (Nat.le_of_lt hab) (n + 2))

/--
The shifted ratios from Paper 3 are strictly ordered after
cross-multiplication.  This is the finite integer form of
`(b^n - 1)/(a^n - 1) > (b - 1)/(a - 1)` for `1 < a < b` and `n ≥ 2`.
-/
theorem shifted_power_cross_lt {a b n : Nat}
    (ha : 1 < a) (hab : a < b) (hn : 2 ≤ n) :
    (a^n - 1) * (b - 1) < (b^n - 1) * (a - 1) := by
  rw [power_sub_one_eq a n (by omega), power_sub_one_eq b n (by omega)]
  have hsum := geometricSum_strict_mono hab hn
  have hpos : 0 < (a - 1) * (b - 1) := by
    exact Nat.mul_pos (by omega) (by omega)
  calc
    ((a - 1) * geometricSum a n) * (b - 1) =
        ((a - 1) * (b - 1)) * geometricSum a n := by ac_rfl
    _ < ((a - 1) * (b - 1)) * geometricSum b n :=
      Nat.mul_lt_mul_of_pos_left hsum hpos
    _ = ((b - 1) * geometricSum b n) * (a - 1) := by ac_rfl

end RothPowerSums
