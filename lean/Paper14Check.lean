import Paper14

namespace Paper14

/-! Focused finite checks for the Paper 14 elementary core. -/

example : factorial 5 = 120 := by decide
example : factorialTail 3 2 = 20 := by decide

example : factorial (3 + 2) = factorial 3 * factorialTail 3 2 := by
  exact factorial_add_eq_mul_tail 3 2

example : binomial 8 0 = 1 ∧
    binomial 8 1 = 8 ∧
    binomial 8 2 = 28 ∧
    binomial 8 3 = 56 ∧
    binomial 8 4 = 70 ∧
    binomial 8 5 = 56 := by
  decide

example : binomial 10 1 = 10 := by
  exact binomial_one 10

example : binomial 9 4 = binomial 8 3 + binomial 8 4 := by
  exact pascal_recurrence 8 3

example : binomial 8 3 = binomial 8 5 := by
  exact binomial_symm (by decide)

example : binomialPrefixCell 10 8 3 5 1 := by
  decide

example : binomialPrefixCell 10 8 5 5 1 := by
  exact binomialPrefixCell_symm (base := 10) (n := 8) (k := 3)
    (head := 5) (suffix := 1) (by decide) (by decide)

example : binomialPrefixCell 2 8 4 1 6 := by
  decide

example : prefixCell 10 2 (2 * 10^1) 1 := by
  exact prefixCell_lower_endpoint 10 2 1 (by decide)

example : ¬ prefixCell 10 2 ((2 + 1) * 10^1) 1 := by
  exact not_prefixCell_upper_endpoint 10 2 1

#print axioms factorial_add_eq_mul_tail
#print axioms pascal_recurrence
#print axioms binomial_symm
#print axioms binomialPrefixCell_symm

end Paper14
