import RothPowerSums

namespace RothPowerSums

/-! Kernel-checked examples for the exact Paper 3 arithmetic layer. -/

example : powerSum 2 3 4 = 97 := by decide

example :
    powerSum 2 3 (4 + 2) + (2 * 3) * powerSum 2 3 4 =
      (2 + 3) * powerSum 2 3 (4 + 1) := by
  exact powerSum_recurrence 2 3 4

example :
    intPowerSum (2 : Int) 3 (4 + 2) =
      (2 + 3) * intPowerSum (2 : Int) 3 (4 + 1) -
        (2 * 3) * intPowerSum (2 : Int) 3 4 := by
  exact intPowerSum_recurrence 2 3 4

example : (2 + 3)^2 = 2^2 + 2 * 3 + 3 * 2 + 3^2 := by
  exact binomial_square_expansion 2 3

example :
    (2 + 3)^3 =
      2^3 + 2^2 * 3 + 2 * 3 * 2 + 3 * 2^2 +
        2 * 3^2 + 3 * 2 * 3 + 3^2 * 2 + 3^3 := by
  exact binomial_cube_expansion 2 3

example : geometricSum 3 4 = 40 := by decide

example : 3^4 - 1 = (3 - 1) * geometricSum 3 4 := by
  exact power_sub_one_eq 3 4 (by decide)

example : geometricSum 2 3 < geometricSum 3 3 := by
  exact geometricSum_strict_mono (by decide) (by decide)

example : (2^3 - 1) * (3 - 1) < (3^3 - 1) * (2 - 1) := by
  exact shifted_power_cross_lt (by decide) (by decide) (by decide)

end RothPowerSums
