import ReciprocalDefects

namespace ReciprocalDefects

example : defectAt 6 2 1 := defectAt_pronic_base 2
example : defectAt 12 3 1 := defectAt_pronic_base 3
example : (defectAt 6 2 1 ↔ 6^1 = 2 * (2 + 1)) :=
  defectAt_iff_pronic_power

end ReciprocalDefects
