import ReversalMidpointSquares

namespace ReversalMidpointSquares

example : reverseFixed 10 2 27 = 72 := by decide
example : reverseFixed 10 3 230 = 32 := by decide
example : reverseFixed 10 4 5723 = 3275 := by decide

example :
    reverseFixed 10 (2 + 2) (12 * 10^2 + 34) =
      reverseFixed 10 2 34 * 10^2 + reverseFixed 10 2 12 := by
  exact reverseFixed_block (b := 10) (low := 2) (high := 2) (a := 12) (c := 34)
    (by decide) (by decide)

example :
    reverseFixed 10 4 (10^4 - 1 - 5723) =
      10^4 - 1 - reverseFixed 10 4 5723 := by
  exact reverseFixed_complement (b := 10) (width := 4) (n := 5723) (by decide) (by decide)

example : reverseFixed 10 4 5723 < 10^4 := by
  exact reverseFixed_lt_pow (b := 10) (width := 4) (n := 5723) (by decide) (by decide)

example : prefixValue 10 2 529 = 5 := by decide
example : prefixCell 10 2 5 529 := by
  change 5 * 10^2 ≤ 529 ∧ 529 < (5 + 1) * 10^2
  decide
example : (prefixValue 10 2 (23^2) = 5) ↔ prefixCell 10 2 5 (23^2) := by
  exact square_prefix_cell_iff (b := 10) (width := 2) (a := 5) (n := 23) (by decide)

example : prefixValue 10 4 (5723^2) = 3275 := by decide
example : prefixCell 10 4 3275 (5723^2) := by
  change 3275 * 10^4 ≤ 5723^2 ∧ 5723^2 < (3275 + 1) * 10^4
  decide
example : squareReversalPrefix 10 4 5723 := by
  change prefixValue 10 4 (5723^2) = reverseFixed 10 4 5723
  decide
example :
    reverseFixed 10 15 756028308875175 = 571578803820657 := by
  decide
example :
    prefixValue 10 15 (756028308875175^2) = 571578803820657 := by
  decide
example : squareReversalPrefix 10 15 756028308875175 := by
  change prefixValue 10 15 (756028308875175^2) =
    reverseFixed 10 15 756028308875175
  decide
example : prefixValue 10 16 (22020444169998484^2) =
    reverseFixed 10 17 22020444169998484 := by
  change prefixValue 10 16 (22020444169998484^2) =
    reverseFixed 10 17 22020444169998484
  decide
example : prefixValue 10 17 (99179549703856389^2) =
    reverseFixed 10 17 99179549703856389 := by
  change prefixValue 10 17 (99179549703856389^2) =
    reverseFixed 10 17 99179549703856389
  decide
example : prefixCell 10 4 (reverseFixed 10 4 5723) (5723^2) := by
  exact (square_reversal_prefix_cell_iff (b := 10) (width := 4) (n := 5723) (by decide)).mp
    (by
      change prefixValue 10 4 (5723^2) = reverseFixed 10 4 5723
      decide)

example : fourMultipleInput 5 1 = 4205 := by decide
example : fourMultipleReversal 5 1 = 2210 := by decide
example : fourMultipleInput 5 1 % 20 = 5 := by decide
example : prefixValue 20 3 ((fourMultipleInput 5 1)^2) = 2210 := by decide
example : squareReversalPrefix 20 3 (fourMultipleInput 5 1) := by
  change prefixValue 20 3 ((fourMultipleInput 5 1)^2) =
    reverseFixed 20 3 (fourMultipleInput 5 1)
  decide
example :
    (20^2 ≤ fourMultipleInput 5 1 ∧
      fourMultipleInput 5 1 < 20^3 ∧
      reverseFixed 20 3 (fourMultipleInput 5 1) = fourMultipleReversal 5 1 ∧
      prefixValue 20 3 ((fourMultipleInput 5 1)^2) = fourMultipleReversal 5 1 ∧
      fourMultipleInput 5 1 % 20 = 5 ∧
      fourMultipleReversal 5 1 ≠ fourMultipleInput 5 1) := by
  exact fourMultiple_square_hit (c := 5) (t := 1) (by decide) (by decide)

example : prefixCell 10 2 5 (5 * 10^2) :=
  prefixCell_lower_endpoint (b := 10) (width := 2) (a := 5) (by decide)

example : ¬ prefixCell 10 2 5 ((5 + 1) * 10^2) :=
  prefixCell_upper_endpoint

example : ¬ (5200 ≤ 72^2 ∧ 72^2 < 5300) := by decide
example : 52000 ≤ 229^2 ∧ 229^2 < 53000 := by decide
example : 52000 ≤ 230^2 ∧ 230^2 < 53000 := by decide
example : ¬ PaddedPalindrome 10 3 229 := by
  change ¬ reverseFixed 10 3 229 = 229
  decide
example : ¬ PaddedPalindrome 10 3 230 := by
  change ¬ reverseFixed 10 3 230 = 230
  decide

example :
    ¬ ((PaddedPalindrome 10 2 72 ∧ 5200 ≤ 72^2 ∧ 72^2 < 5300) ∨
      (PaddedPalindrome 10 3 229 ∧ 52000 ≤ 229^2 ∧ 229^2 < 53000)) := by
  intro h
  rcases h with h | h
  · exact decimal_midpoint_palindrome_exclusion (a := 72) (Or.inl h)
  · exact decimal_midpoint_palindrome_exclusion (a := 229) (Or.inr h)

end ReversalMidpointSquares
