import Std

namespace ReciprocalDefects

/-!
The reciprocal-prefix defect at multiplier one has a particularly simple
integer form.  If `n` is the candidate integer at level `k`, the defect
window is represented by the two inequalities around `(2*n+1)^2`.
This file formalizes the exact pronic-power equivalence used in the
OEIS A002378 discussion.
-/

/-- The strict lower and upper tests for a reciprocal defect. -/
def defectAt (b n k : Nat) : Prop :=
  4 * b^k < (2 * n + 1)^2 ∧
    (2 * n + 1)^2 ≤ 4 * b^k + 1

private theorem square_identity (n : Nat) :
    (2 * n + 1)^2 = 4 * (n * (n + 1)) + 1 := by
  have hprod : (2 * n) * (2 * n) = 4 * (n * n) := by
    rw [show (4 : Nat) = 2 * 2 by decide]
    ac_rfl
  simp only [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
  rw [hprod]
  omega

/-- A defect occurs exactly when the base power is the pronic number `n(n+1)`. -/
theorem defectAt_iff_pronic_power {b n k : Nat} :
    defectAt b n k ↔ b^k = n * (n + 1) := by
  have hs := square_identity n
  constructor
  · intro h
    unfold defectAt at h
    have hge : 4 * b^k ≤ (2 * n + 1)^2 := Nat.le_of_lt h.1
    have hEq : (2 * n + 1)^2 = 4 * b^k + 1 := by omega
    have hd : (2 * n + 1)^2 - 4 * b^k = 1 :=
      (Nat.sub_eq_iff_eq_add hge).2 (by simpa [Nat.add_comm] using hEq)
    have hN : (2 * n + 1)^2 = 4 * b^k + 1 := by
      simpa [Nat.add_comm] using (Nat.sub_eq_iff_eq_add hge).1 hd
    have hmul : 4 * b^k = 4 * (n * (n + 1)) := by omega
    exact Nat.mul_left_cancel (by decide : 0 < 4) hmul
  · intro h
    unfold defectAt
    rw [h, hs]
    omega

/-- Every pronic base gives its corresponding first-level defect. -/
theorem defectAt_pronic_base (n : Nat) :
    defectAt (n * (n + 1)) n 1 := by
  apply defectAt_iff_pronic_power.mpr
  simp [Nat.mul_comm]

/-- At the first positive level, the defect bases are exactly the pronics. -/
theorem defectAt_one_iff_pronic {b n : Nat} :
    defectAt b n 1 ↔ b = n * (n + 1) := by
  rw [defectAt_iff_pronic_power]
  simp

/-- The zeroth power cannot lie in a reciprocal defect window. -/
theorem not_defectAt_zero {b n : Nat} :
    ¬ defectAt b n 0 := by
  intro h
  have hpow := (defectAt_iff_pronic_power.mp h)
  simp at hpow
  cases n with
  | zero => omega
  | succ n =>
      have hprod : 2 ≤ (n + 1) * (n + 2) := by
        have hmul := Nat.mul_le_mul (show 1 ≤ n + 1 by omega)
          (show 2 ≤ n + 2 by omega)
        simpa using hmul
      have hpow' : 1 = (n + 1) * (n + 2) := by simpa using hpow
      omega

end ReciprocalDefects
