import ReciprocalDefects

namespace ReciprocalDefects

example : defectAt 6 2 1 := defectAt_pronic_base 2
example : defectAt 12 3 1 := defectAt_pronic_base 3
example : (defectAt 6 2 1 ↔ 6^1 = 2 * (2 + 1)) :=
  defectAt_iff_pronic_power

example : defectAt 12 3 1 ↔ 12 = 3 * (3 + 1) :=
  defectAt_one_iff_pronic

example : ¬ defectAt 10 0 0 :=
  not_defectAt_zero

end ReciprocalDefects
