import PrimeRadical

namespace PrimeRadical

open PrimePrefix

/-! Focused kernel-checked certificates for the Paper 17 elementary core. -/

example : primeFactors 60 = [2, 3, 5] := by decide
example : primeFactors 1 = [] := by decide
example : (primeFactors 60).Nodup := primeFactors_nodup 60

example : radical 60 = 30 := by decide
example : radical 100 = 10 := by decide
example : Squarefree 30 := by decide
example : ¬ Squarefree 12 := by decide

example : Prime 5 ∧ 5 ∣ 60 ↔ 5 ∈ primeFactors 60 := by
  exact (mem_primeFactors_iff_of_pos (n := 60) (p := 5) (by decide)).symm

example : Squarefree 30 ↔ ∀ p, Prime p → ¬ p^2 ∣ 30 := by
  exact squarefree_iff_prime_square_not_dvd_of_pos (by decide)

example : RadicalStrictPrefix 10 100 := by
  apply (radicalStrictPrefix_iff_cell (b := 10) (n := 100) (by decide)).mpr
  refine ⟨1, by decide, ?_⟩
  change 10^1 * 10 ≤ 100 ∧ 100 < (10 + 1) * 10^1
  decide

example : RadicalStrictPrefix 10 100 ↔
    ∃ k r, 0 < k ∧ r < 10^k ∧ 100 = 10^k * radical 100 + r := by
  exact radicalStrictPrefix_iff_append (b := 10) (n := 100) (by decide)

example : ¬ RadicalStrictPrefix 10 12 := by
  intro h
  obtain ⟨k, hk, hcell⟩ :=
    (radicalStrictPrefix_iff_cell (b := 10) (n := 12) (by decide)).mp h
  have hrad : radical 12 = 6 := by decide
  rw [hrad] at hcell
  change 6 * 10^k ≤ 12 ∧ 12 < (6 + 1) * 10^k at hcell
  have hpow : 10 ≤ 10^k := by
    simpa using Nat.pow_le_pow_right (n := 10) (by decide : 0 < 10)
      (show 1 ≤ k by omega)
  have hmul : 6 * 10 ≤ 6 * 10^k := Nat.mul_le_mul_left 6 hpow
  omega

#print axioms mem_primeFactors_iff_of_pos
#print axioms squarefree_iff_prime_square_not_dvd_of_pos
#print axioms radicalStrictPrefix_iff_cell
#print axioms radicalStrictPrefix_iff_append

end PrimeRadical
