import Mathlib.NumberTheory.Bernoulli

namespace PrefixWordsMathlib

open Nat Finset

/-!
# Bernoulli denominator checks

Mathlib supplies the recursively defined rational Bernoulli numbers.  The
finite product below is the von Staudt--Clausen denominator candidate.  The
theorems check the identity against the actual rational denominator for the
first six positive even ranks.  A general von Staudt--Clausen theorem is not
claimed here.
-/

/-- The reduced denominator of the even Bernoulli number `B_(2n)`. -/
def bernoulliEvenDenominator (n : Nat) : Nat :=
  Rat.den (bernoulli (2 * n))

/-- The finite prime product over `p - 1 ∣ 2n`. -/
def finiteVonStaudtProduct (n : Nat) : Nat :=
  Finset.prod
    ((Finset.range (2 * n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ 2 * n))
    (fun p => p)

theorem bernoulli_even_denominator_one :
    bernoulliEvenDenominator 1 = finiteVonStaudtProduct 1 := by
  native_decide

theorem bernoulli_even_denominator_two :
    bernoulliEvenDenominator 2 = finiteVonStaudtProduct 2 := by
  native_decide

theorem bernoulli_even_denominator_three :
    bernoulliEvenDenominator 3 = finiteVonStaudtProduct 3 := by
  native_decide

theorem bernoulli_even_denominator_four :
    bernoulliEvenDenominator 4 = finiteVonStaudtProduct 4 := by
  native_decide

theorem bernoulli_even_denominator_five :
    bernoulliEvenDenominator 5 = finiteVonStaudtProduct 5 := by
  native_decide

theorem bernoulli_even_denominator_six :
    bernoulliEvenDenominator 6 = finiteVonStaudtProduct 6 := by
  native_decide

theorem finiteVonStaudtProduct_one : finiteVonStaudtProduct 1 = 6 := by
  native_decide

theorem finiteVonStaudtProduct_two : finiteVonStaudtProduct 2 = 30 := by
  native_decide

theorem finiteVonStaudtProduct_three : finiteVonStaudtProduct 3 = 42 := by
  native_decide

theorem finiteVonStaudtProduct_four : finiteVonStaudtProduct 4 = 30 := by
  native_decide

theorem finiteVonStaudtProduct_five : finiteVonStaudtProduct 5 = 66 := by
  native_decide

theorem finiteVonStaudtProduct_six : finiteVonStaudtProduct 6 = 2730 := by
  native_decide

end PrefixWordsMathlib
