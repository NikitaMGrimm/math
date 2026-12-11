import BernoulliPrefixes

namespace BernoulliPrefixes

open Paper12

/-! Focused kernel-checked examples for the Bernoulli-prefix cluster. -/

example : phaseCell 10 12 1234 10 1 1 := by
  change 12 * 10^1 * 10 ≤ 1234 * 1 ∧ 1234 * 1 < (12 + 1) * 10^1 * 10
  decide

example : phaseHit 10 12 1234 10 1 := by
  apply (phase_hit_iff_prefix (b := 10) (d := 12) (p := 1234) (q := 10)
    (n := 1) (by decide) (by decide) (by decide)).2
  change digitsBase 10 12 <+: digitsBase 10 123
  simp [digitsBase]

example :
    digitsBase 10 12 <+: digitsBase 10 (floorDiv (1234 * 1) 10) := by
  apply (phase_hit_iff_prefix (b := 10) (d := 12) (p := 1234) (q := 10)
    (n := 1) (by decide) (by decide) (by decide)).1
  refine ⟨1, ?_⟩
  change 12 * 10^1 * 10 ≤ 1234 * 1 ∧ 1234 * 1 < (12 + 1) * 10^1 * 10
  decide

example : phaseCell 10 12 120 1 1 1 := by
  exact phase_cell_lower_boundary (b := 10) (d := 12) (p := 120) (q := 1)
    (n := 1) (j := 1) (by decide) (by decide) rfl

example : ¬ phaseCell 10 12 130 1 1 1 := by
  exact phase_cell_upper_boundary (b := 10) (d := 12) (p := 130) (q := 1)
    (n := 1) (j := 1) rfl

example {j k : Nat} (hj : phaseCell 10 12 1234 10 1 j)
    (hk : phaseCell 10 12 1234 10 1 k) : j = k := by
  exact phase_cell_exponent_unique (b := 10) (d := 12) (p := 1234)
    (q := 10) (n := 1) (by decide) (by decide) (by decide) hj hk

example : vonStaudtDenominator 1 = 6 := vonStaudtDenominator_one
example : vonStaudtDenominator 2 = 30 := vonStaudtDenominator_two
example : vonStaudtDenominator 3 = 42 := vonStaudtDenominator_three
example : vonStaudtDenominator 4 = 30 := vonStaudtDenominator_four
example : vonStaudtDenominator 5 = 66 := vonStaudtDenominator_five
example : vonStaudtDenominator 6 = 2730 := vonStaudtDenominator_six

example : 6 ∣ vonStaudtDenominator 180 := by
  exact six_dvd_vonStaudtDenominator (by decide)

example : 5 ∈ vonStaudtSupport 2 := by decide
example : ¬ (7 ∈ vonStaudtSupport 2) := by decide

example : truncationPeriod [2, 3, 5] = 4 := by decide

example :
    truncatedDenominator [2, 3, 5] (7 + truncationPeriod [2, 3, 5]) =
      truncatedDenominator [2, 3, 5] 7 := by
  exact truncatedDenominator_period [2, 3, 5] 7

example :
    truncatedVonStaudtDenominator 5
        (7 + truncationPeriod (primesUpTo 5)) =
      truncatedVonStaudtDenominator 5 7 := by
  exact truncatedVonStaudt_period 5 7

#print axioms phase_hit_iff_prefix
#print axioms phase_cell_exponent_unique
#print axioms mem_vonStaudtSupport_iff_of_pos
#print axioms six_dvd_vonStaudtDenominator
#print axioms truncatedDenominator_period
#print axioms truncatedVonStaudt_period

end BernoulliPrefixes
