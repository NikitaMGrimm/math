import CrossBase.IntegerCells

namespace CrossBase

open Paper12

example : digitsBase 2 3 <+: digitsBase 2 13 := by simp [digitsBase]

example : baseCell 2 3 2 13 := by simp [baseCell]

example :
    digitsBase 2 3 <+: digitsBase 2 13 ↔ baseCell 2 3 (3 - 1) 13 := by
  exact full_prefix_cell_iff (by decide) (by decide) (by simp [prefixWord])
    (by decide) (by simp [inputBlock])

example {k l : Nat} (hk : baseCell 2 3 k 13) (hl : baseCell 2 3 l 13) :
    k = l := by
  exact prefix_cell_disjoint (by decide) (by decide) hk hl

example : ∀ n, ¬(baseCell 2 3 1 n ∧ baseCell 2 3 2 n) := by
  exact positive_prefix_cells_disjoint (by decide) (by decide) (by decide)

example : prefixValue 2 10 2 13 = value 10 (digitsBase 2 3) := by
  exact prefix_value_eq_of_cell (by simp [baseCell])

example :
    value 3 ([1, 0, 1] ++ [0]) = 3^1 * 10 := by
  apply (value_append_power_iff (B := 3) (j := 1) (n := 10)
    (xs := [1, 0, 1]) (ys := [0]) (by decide) (by simp [Valid]) (by decide)).mpr
  decide

example :
    prefixValueAt 2 3 (3 + 1) 10 = 3^1 * 10 ↔
      prefixValueAt 2 3 3 10 = 10 ∧
        ((digitsBase 2 10).drop 3).take 1 = List.replicate 1 0 := by
  exact prefix_value_power_iff (a := 2) (B := 3) (r := 3) (j := 1) (n := 10)
    (by decide) (by decide) (by simp [digitsBase])

example : ¬ prefixValueAt 2 3 (3 + 1) 11 = 3^1 * 11 := by
  intro h
  have hzero := (prefix_value_power_iff (a := 2) (B := 3) (r := 3) (j := 1)
    (n := 11) (by decide) (by decide) (by simp [digitsBase])).mp h
  have hne : ¬(((digitsBase 2 11).drop 3).take 1 = List.replicate 1 0) := by
    simp [digitsBase]
  exact hne hzero.2

example : rationalFloorHit 1 2 1 3 := by simp [rationalFloorHit]

example : rationalHit 1 2 1 3 := by
  exact (rational_hit_iff_floor (by decide)).mpr (by simp [rationalFloorHit])

example :
    (∃ n, 4 ≤ n ∧ n < 8 ∧ rationalFloorHit 1 4 1 n) ↔
      1 * 4 < 4 * (1 + 1) ∧ 4 * 1 ≤ 1 * (8 - 1) := by
  exact floor_hit_in_interval_iff_endpoints (by decide) (by decide) (by decide)
    (by decide) (by decide)

example :
    (∃ n, inputBlock 2 2 n ∧ baseCell 2 1 (2 - 0) n ∧
      rationalFloorHit 1 4 (value 10 (digitsBase 2 1)) n) ↔
      1 * (1 * 2^(2 - 0)) < 4 * (value 10 (digitsBase 2 1) + 1) ∧
        4 * value 10 (digitsBase 2 1) ≤
          1 * ((1 + 1) * 2^(2 - 0) - 1) := by
  exact finite_input_cell_floor_hit_iff_endpoints
    (by decide) (by decide) (by simp [prefixWord]) (by decide) (by decide) (by decide)
    (by decide)

example : ¬ (∃ n, 4 ≤ n ∧ n < 8 ∧ rationalFloorHit 1 1 1 n) := by
  intro h
  have hend := (floor_hit_in_interval_iff_endpoints
    (p := 1) (q := 1) (t := 1) (L := 4) (U := 8)
    (by decide) (by decide) (by decide) (by decide) (by decide)).mp h
  omega

example : dependentHit 2 2 1 3 2 8 := by
  exact dependent_monomial_hit (ell := 2) (s := 1) (m := 3) (h := 2) (d := 1)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example {n : Nat} (hhit : dependentHit 2 2 1 3 2 n) : n = 8 := by
  obtain ⟨d, hdpos, hdlt, hdn⟩ := dependent_hit_classification
    (a := 2) (ell := 2) (s := 1) (m := 3) (h := 2) (n := n)
    (by decide) (by decide) hhit
  have hd : d = 1 := by omega
  simpa [hd] using hdn

example {n : Nat} (hhit : dependentHit 2 2 1 3 2 n) : 2 = (3 + 1) / 2 := by
  exact dependent_hit_prefix_length (a := 2) (ell := 2) (s := 1)
    (m := 3) (h := 2) (n := n) (by decide) (by decide) hhit

example : ∃ h n, dependentHit 2 2 1 3 h n := by
  apply (dependent_radix_block_hit_iff (a := 2) (ell := 2) (s := 1) (m := 3)
    (by decide) (by decide)).mpr
  decide

example : ¬(∃ h n, dependentHit 2 2 1 2 h n) := by
  intro h
  have hcrit := (dependent_radix_block_hit_iff
    (a := 2) (ell := 2) (s := 1) (m := 2) (by decide) (by decide)).mp h
  exact (by decide : ¬((2 + 1) % 2 = 0 ∧ 2 + 1 ≤ 2 * 2)) hcrit

example : dependentHit 3 2 1 3 2 (2 * 3^3) := by
  exact dependent_monomial_hit (ell := 2) (s := 1) (m := 3) (h := 2) (d := 2)
    (by decide) (by decide) (by decide) (by decide) (by decide)

example : ∃ h n, dependentHit 3 2 0 2 h n := by
  apply (dependent_radix_block_hit_iff (a := 3) (ell := 2) (s := 0) (m := 2)
    (by decide) (by decide)).mpr
  decide

example : ¬(∃ h n, dependentHit 3 2 0 1 h n) := by
  intro h
  have hcrit := (dependent_radix_block_hit_iff
    (a := 3) (ell := 2) (s := 0) (m := 1) (by decide) (by decide)).mp h
  exact (by decide : ¬((1 + 0) % 2 = 0 ∧ 1 + 0 ≤ 2 * 1)) hcrit

example {n : Nat} (hhit : dependentHit 3 2 0 2 1 n) :
    n = 9 ∨ n = 18 := by
  obtain ⟨d, hdpos, hdlt, hdn⟩ := dependent_hit_classification
    (a := 3) (ell := 2) (s := 0) (m := 2) (h := 1) (n := n)
    (by decide) (by decide) hhit
  have hd : d = 1 ∨ d = 2 := by omega
  rcases hd with h1 | h2
  · left
    simpa [h1, Nat.pow_succ] using hdn
  · right
    simpa [h2, Nat.pow_succ] using hdn

end CrossBase
