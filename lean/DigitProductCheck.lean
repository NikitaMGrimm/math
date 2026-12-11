import DigitProduct

/-!
# Focused executable checks

The search below is executable code.  The theorem immediately following it
rechecks the same finite result inside Lean's proof environment.
-/

namespace DigitProduct

open Paper12

def powerData (s : Nat) : Nat × Nat :=
  (ternaryPowerLength s, s - ternaryPowerTwos s)

def knownZerolessExponents : List Nat := [0, 1, 2, 3, 4, 15]

def knownPowerData : List (Nat × Nat) :=
  knownZerolessExponents.map powerData

noncomputable def knownOrdinaryContribution (L : Nat) : Nat :=
  (knownZerolessExponents.map (fun s => ordinaryFormulaTerm L s)).sum

theorem zeroless_exponents_up_to_5000 :
    zerolessExponentsUpTo 5000 = knownZerolessExponents := by
  native_decide

theorem known_power_data :
    knownPowerData = [(1, 0), (1, 0), (2, 2), (2, 1), (3, 3), (10, 9)] := by
  native_decide

theorem known_ordinary_contribution_formula (L : Nat) (hL : 1 ≤ L) :
    knownOrdinaryContribution L =
      2 + binomial (L - 2) 1 + binomial (L - 2) 2 +
        binomial (L - 3) 3 + binomial (L - 10) 9 := by
  have h0b : zerolessPowerB 0 = true := by native_decide
  have h1b : zerolessPowerB 1 = true := by native_decide
  have h2b : zerolessPowerB 2 = true := by native_decide
  have h3b : zerolessPowerB 3 = true := by native_decide
  have h4b : zerolessPowerB 4 = true := by native_decide
  have h15b : zerolessPowerB 15 = true := by native_decide
  have h0 : zerolessPower 0 := (zerolessPowerB_iff 0).mp h0b
  have h1 : zerolessPower 1 := (zerolessPowerB_iff 1).mp h1b
  have h2 : zerolessPower 2 := (zerolessPowerB_iff 2).mp h2b
  have h3 : zerolessPower 3 := (zerolessPowerB_iff 3).mp h3b
  have h4 : zerolessPower 4 := (zerolessPowerB_iff 4).mp h4b
  have h15 : zerolessPower 15 := (zerolessPowerB_iff 15).mp h15b
  have ht0 : ternaryPowerLength 0 = 1 := by native_decide
  have ht1 : ternaryPowerLength 1 = 1 := by native_decide
  have ht2 : ternaryPowerLength 2 = 2 := by native_decide
  have ht3 : ternaryPowerLength 3 = 2 := by native_decide
  have ht4 : ternaryPowerLength 4 = 3 := by native_decide
  have ht15 : ternaryPowerLength 15 = 10 := by native_decide
  have hw0 : ternaryPowerTwos 0 = 0 := by native_decide
  have hw1 : ternaryPowerTwos 1 = 1 := by native_decide
  have hw2 : ternaryPowerTwos 2 = 0 := by native_decide
  have hw3 : ternaryPowerTwos 3 = 2 := by native_decide
  have hw4 : ternaryPowerTwos 4 = 1 := by native_decide
  have hw15 : ternaryPowerTwos 15 = 6 := by native_decide
  have h2a : (if 2 ≤ L then binomial (L - 2) 1 else 0) = binomial (L - 2) 1 := by
    by_cases h : 2 ≤ L
    · simp [h]
    · have hzero : L - 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h, hzero, binomial]
  have h2b' : (if 2 ≤ L then binomial (L - 2) 2 else 0) = binomial (L - 2) 2 := by
    by_cases h : 2 ≤ L
    · simp [h]
    · have hzero : L - 2 = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h, hzero, binomial]
  have h3' : (if 3 ≤ L then binomial (L - 3) 3 else 0) = binomial (L - 3) 3 := by
    by_cases h : 3 ≤ L
    · simp [h]
    · have hzero : L - 3 = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h, hzero, binomial]
  have h10' : (if 10 ≤ L then binomial (L - 10) 9 else 0) = binomial (L - 10) 9 := by
    by_cases h : 10 ≤ L
    · simp [h]
    · have hzero : L - 10 = 0 := Nat.sub_eq_zero_of_le (by omega)
      simp [h, hzero, binomial]
  simp [knownOrdinaryContribution, knownZerolessExponents, ordinaryFormulaTerm,
    h0, h1, h2, h3, h4,
    h15, ht0, ht1, ht2, ht3, ht4, ht15, hw0, hw1, hw2, hw3, hw4, hw15,
    hL, h2a, h2b', h3', h10']
  simp only [binomial_zero_right]
  omega

example : digitsBase 10 126 = [1, 2, 6] := by native_decide

example : ordinaryProduct [1, 2, 6] = 12 := by decide

example : digitsBase 10 12 <+: digitsBase 10 126 := by native_decide

example : nonzeroProduct [1, 0, 1, 0] = 1 := by decide

example : ∃ k, (ordinaryProduct (digitsBase 10 126) * 10^k ≤ 126 ∧
    126 < (ordinaryProduct (digitsBase 10 126) + 1) * 10^k) ∧
    ∀ l, (ordinaryProduct (digitsBase 10 126) * 10^l ≤ 126 ∧
      126 < (ordinaryProduct (digitsBase 10 126) + 1) * 10^l) → l = k := by
  have hzero : ZeroFree 10 (digitsBase 10 126) := by
    rw [show digitsBase 10 126 = [1, 2, 6] by native_decide]
    constructor
    · intro d hd
      simp at hd
      omega
    · intro d hd
      simp at hd
      omega
  apply decimal_product_cell_unique (n := 126) hzero
  native_decide

example : ∃ k, (2^k ≤ 10 ∧ 10 < 2^(k + 1)) ∧
    ∀ l, (2^l ≤ 10 ∧ 10 < 2^(l + 1)) → l = k := by
  exact binary_nonzero_product_cell (by decide)

end DigitProduct

#eval DigitProduct.zerolessExponentsUpTo 5000
#eval DigitProduct.knownPowerData
#eval DigitProduct.knownZerolessExponents.map DigitProduct.ternaryPowerWord
