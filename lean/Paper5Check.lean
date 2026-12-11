import Paper5

namespace Paper5

open Matrix2

example : cat ^ 0 = 1 := by decide

example : cat ^ 1 = cat := by decide

example : cat ^ 2 =
    ⟨5, 3, 3, 2⟩ := by decide

example : cat ^ 3 =
    ⟨13, 8, 8, 5⟩ := by decide

example : det (cat ^ 5) = 1 := by
  rw [det_pow, cat_det]
  decide

example : catEntry 0 = 1 := by decide

example : catEntry 1 = 2 := by decide

example : catEntry 2 = 5 := by decide

example : catEntry 3 = 13 := by decide

example : catEntry 4 = 34 := by decide

example : catEntry 5 = 89 := by decide

example : catEntry 6 = 233 := by decide

example : catEntry 6 = 3 * catEntry 5 - catEntry 4 := by
  exact cat_entry_recurrence 4

example : catOrbit ⟨1, 0⟩ 0 = ⟨1, 0⟩ := by decide

example : catOrbit ⟨1, 0⟩ 1 = ⟨2, 1⟩ := by decide

example : catOrbit ⟨1, 0⟩ 2 = ⟨5, 3⟩ := by decide

example : catOrbit ⟨1, 0⟩ 3 = ⟨13, 8⟩ := by decide

example : (catOrbit ⟨1, 0⟩ 6).x =
    3 * (catOrbit ⟨1, 0⟩ 5).x - (catOrbit ⟨1, 0⟩ 4).x := by
  exact catOrbit_x_recurrence ⟨1, 0⟩ 4

example : (catOrbit ⟨1, 0⟩ 6).y =
    3 * (catOrbit ⟨1, 0⟩ 5).y - (catOrbit ⟨1, 0⟩ 4).y := by
  exact catOrbit_y_recurrence ⟨1, 0⟩ 4

example (M N : Matrix2) : det (M * N) = det M * det N := by
  exact det_mul M N

example (M : Matrix2) :
    M * M = smul (trace M) M - smul (det M) (1 : Matrix2) := by
  exact cayley_hamilton M

end Paper5
