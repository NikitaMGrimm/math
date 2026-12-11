import SelfPrefixSevenBases

namespace SelfPrefixSevenBases

open Paper12
open CrossBase

example : binomial 5 2 = 10 := by decide

example : binomial 7 0 = 1 := by simp [binomial]

example : binomial 3 4 = 0 := by
  exact binomial_eq_zero_of_lt (by decide)

example : binomial 8 4 = 70 := by decide

example : centralBinomial 4 = 70 := by
  exact central_binomial_four

example : shiftedBinomial 1 1 4 = 126 := by decide

example : centralPrefix 2 4 := by
  exact central_binary_certificate.1

example : baseCell 2 4 4 (centralBinomial 4) := by
  exact central_binary_certificate.2

example : centralBinomial 4 / 2^4 = 4 := by
  exact Nat.div_eq_of_lt_le (by decide) (by decide)

example : shiftedPrefix 2 1 1 4 ↔
    ∃ k, shiftedBinomial 1 1 4 / 2^k = 4 := by
  exact shifted_prefix_iff_quotient (b := 2) (s := 1) (t := 1) (n := 4)
    (by decide) (by decide)

example : paperRadices = [2, 3, 4, 8, 9, 16, 32] := by
  rfl

example : 16 ∈ paperRadices := by
  exact (paper_radices_mem 16).mpr (by omega)

example : baseCell 2 17 27 (centralBinomial 17) := by
  exact central_binary_seventeen_certificate

end SelfPrefixSevenBases
